import G3.SeamsScan

/-! The extra-cell passage of Rails §6. The first long negative run can
only be the one on the D path, paid for by the Q continuation. -/
namespace G3.Seams
open Reading
open Certificate (lock lock_spec)
variable {k m : Nat} {a b c d x y z w : Word}

private theorem build_last (n seed : Nat) :
    ∃ t, Certificate.build n seed = t ++ [P] := by
  induction n generalizing seed with
  | zero => exact ⟨[N],rfl⟩
  | succ n ih =>
    rw [Certificate.build]
    obtain ⟨t,ht⟩ := ih ((1664525*seed + 1013904223) % (2^32))
    simp only [ht]
    exact ⟨_ :: _ :: t,rfl⟩

theorem bar_last (i : Nat) : ∃ t, bar (lock i) = t ++ [N] := by
  obtain ⟨t,e⟩ := build_last 2998 i
  rw [lock,e]
  exact ⟨N :: P :: bar t,by simp [N,P]⟩

structure Body (k : Nat) (z : Word) : Prop where
  starts : ∃ w, z = bar (lock 1) ++ w
  ends : ∃ w, z = w ++ [N]
  small : z.length ≤ k

theorem Body.of_slots {ss : Word} (n : (bar (lock 1) ++ slots (bar (lock 2)) ss).length ≤ k) :
    Body k (bar (lock 1) ++ slots (bar (lock 2)) ss) := by
  refine ⟨⟨_,rfl⟩,?_,n⟩
  clear n
  suffices ∀ i, ∃ w, bar (lock i) ++ slots (bar (lock 2)) ss = w ++ [N] from this 1
  induction ss with
  | nil => simpa [slots] using bar_last
  | cons s ss ih =>
    intro i
    obtain ⟨w,e⟩ := ih 2
    exact ⟨bar (lock i) ++ s :: w,by simp [slots,e]⟩

/-- U after the initial r pairs, up to and including its last negative. -/
def uCore (k : Nat) : Word :=
  run 20 N ++ preA (k-1) false ++ lock 3 ++ run (k-2) P ++
    run 20 N ++ run (k-1) P ++ [N]

def middle (k : Nat) : Word :=
  preB (k-1) ++ bar (lock 3) ++ run (k-2) N

def extra (k : Nat) (z : Word) : Word :=
  run (3*k) P ++ (middle k ++ (run (3*k) P ++
    (preB (k-1) ++ z ++ run (k-2) P ++ uCore k)))

def stem (k : Nat) (z : Word) (long : Bool) : Word :=
  if long then extra k z else uCore k

def fenced (k : Nat) (w : Word) : Prop :=
  ∃ t, w = (t ++ [N]) ++ run (k-2) P

theorem fenced.not_empty (e : fenced k w) : ¬Reads w [] := by
  rintro h
  obtain ⟨t,rfl⟩ := e
  have := enough h
  simp at this

private theorem middle_ends (k : Nat) :
    ∃ t, run (3*k) P ++ middle k = t ++ run ((k-2)+1) N := by
  obtain ⟨t,e⟩ := bar_last 3
  refine ⟨run (3*k) P ++ preB (k-1) ++ t,?_⟩
  simp only [middle,e,List.append_assoc,List.cons_append,List.nil_append,
    run,List.replicate_succ]

private theorem fenced.not_second (e : fenced k w) :
    ¬ Reads w (run (3*k) P ++ middle k) := by
  obtain ⟨t,rfl⟩ := e
  obtain ⟨u,hu⟩ := middle_ends k
  rw [hu]
  exact overdrawn t u (k-2)

private theorem u_barrier (hk : 6010 ≤ k) (hw : w.length < 2*k) :
    Barrier k (w ++ uCore k) := by
  have left := Barrier.before_neg hw (show 0 < 20 by decide)
  have mid : Barrier k (run (k-1) P ++ [N]) :=
    Barrier.short (by simp [run]; omega)
  have right : Barrier k (([P] ++ lock 3 ++ run (k-2) P) ++ run 20 N) :=
    Barrier.before_neg (by simp only [List.length_append,List.length_cons,
      List.length_nil,(lock_spec 3).size,run,List.length_replicate]; omega) (by decide)
  simpa only [uCore,preA,lead, Bool.false_eq_true, ite_false, List.append_assoc,
    List.cons_append,List.nil_append] using left.append (mid.append (right.append mid))

private theorem mid_barrier (hk : 6010 ≤ k) : Barrier k (middle k) := by
  have left := Barrier.neg (k := k) (by omega) (k-1)
  have right : Barrier k (([P,N] ++ bar (lock 3)) ++ run (k-2) N) :=
    Barrier.before_neg (by simp only [List.length_append,List.length_cons,
      List.length_nil,bar_length,(lock_spec 3).size]; omega) (by omega)
  simpa only [middle,preB,List.append_assoc] using left.append right

private theorem body_barrier (hk : 6010 ≤ k) (hz : Body k z) :
    Barrier k (preB (k-1) ++ z) := by
  obtain ⟨t,rfl⟩ := hz.ends
  have sz := hz.small
  simp only [List.length_append,List.length_cons,List.length_nil] at sz
  have left := Barrier.neg (k := k) (by omega) (k-1)
  have right : Barrier k (([P,N] ++ t) ++ [N]) :=
    Barrier.short (by simp; omega)
  simpa only [preB,List.append_assoc] using left.append right

/-- The first extra grant is preceded by nothing, and the second by r+1
negatives. Neither can be untouched at a cut after a fenced prefix. -/
theorem scan_stem (hk : 6010 ≤ k) (hz : Body k z) (hw : fenced k w)
    (long : Bool) {C : Word → Prop}
    (s : Scan k y b (fun p q => Reads w (stem k z long ++ p) → C q)) :
    Scan k (stem k z long ++ y) b (fun p q => Reads w p → C q) := by
  cases long with
  | false =>
    have h : Barrier k (uCore k) := by simpa using u_barrier hk (w := []) (by simp; omega)
    exact Scan.free h s
  | true =>
    simp only [stem,ite_true,extra,List.append_assoc (run (3*k) P),List.append_assoc (middle k)] at s ⊢
    refine Scan.grant (y := bar (lock 3) ++ (run (k-2) N ++
      (run (3*k) P ++ ((preB (k-1) ++ z ++ run (k-2) P ++ uCore k) ++ (y ++ b))))) ?_ ?_ ?_ ?_
    · simp only [middle,List.append_assoc]
    · exact .real (lock_spec 3).complement
    · exact fun h => (hw.not_empty h).elim
    refine Scan.free (mid_barrier hk) ?_
    refine Scan.grant (y := z ++ (run (k-2) P ++ (uCore k ++ (y ++ b)))) ?_ ?_ ?_ ?_
    · simp only [List.append_assoc]
    · obtain ⟨t,ht⟩ := hz.starts
      rw [ht,List.append_assoc]
      exact .real (lock_spec 1).complement
    · intro h
      exact (hw.not_second (by simpa using h)).elim
    have h : Barrier k (preB (k-1) ++ z ++ run (k-2) P ++ uCore k) := by
      rw [List.append_assoc (preB (k-1) ++ z)]
      exact (body_barrier hk hz).append (u_barrier hk (by simp [run]; omega))
    exact Scan.free h s

def dFront (k m : Nat) : Word := (run m P ++ [N]) ++ run (k-2) P
def qFront (k m : Nat) : Word := (run m P ++ [P]) ++ run (k-2) N

inductive QEnd (k : Nat) : Word → Prop where
  | stop : QEnd k []
  | dummy : QEnd k [N]
  | header {z a x : Word} : Body k z → Choice k a x → (first : Bool) →
      QEnd k (z ++ (run (k-2) P ++ tail k first x))

theorem QEnd.real (h : QEnd k y) : RealB y := by
  cases h with
  | stop => exact .stop
  | dummy => exact .dummy
  | header hz _ _ =>
    obtain ⟨w,e⟩ := hz.starts
    rw [e,List.append_assoc]
    exact .body _

private theorem prelude_barrier (hk : 6010 ≤ k) : Barrier k (preB (k-1)) := by
  have h : Barrier k ((run (k-1) N ++ [P]) ++ [N]) := Barrier.short (by simp [run]; omega)
  simpa [preB] using h

private theorem QEnd.cut (hk : 6010 ≤ k) (h : QEnd k y) :
    ∃ p q, preB (k-1) ++ y = p ++ q ∧ (∀ C, Scan k p q C) ∧
      (q = [] ∨ (Demand k q ∧ ∀ t, fenced k (t ++ p))) := by
  cases h with
  | stop =>
    exact ⟨preB (k-1),[],rfl,fun _ => Scan.last (by omega) (prelude_barrier hk)
      (.inl rfl),.inl rfl⟩
  | dummy =>
    refine ⟨preB (k-1) ++ [N],[],by simp,fun _ => Scan.last (by omega) ?_ (.inl rfl),.inl rfl⟩
    exact (prelude_barrier hk).append (Barrier.short (x := []) (by simp; omega))
  | @header z a x hz ch first =>
    have need := tail_demand (by omega) ch first
    refine ⟨(preB (k-1) ++ z) ++ run (k-2) P,tail k first x,by simp,
      fun _ => Scan.free (body_barrier hk hz) (Scan.fence (by omega) (by simp [run]; omega) need),
      .inr ⟨need,?_⟩⟩
    obtain ⟨u,e⟩ := hz.ends
    intro t
    exact ⟨t ++ preB (k-1) ++ u,by simp [e]⟩

/-- At the first demand, an arbitrary interleaved reading synchronizes
at the grant in the Q continuation. This covers the dummy as well. -/
theorem extension_force (hk : 6010 ≤ k) (hm : m < k) (hz : Body k z)
    (ch : Choice k a x) (hy : QEnd k y) (left right : Bool)
    (h : Reads ((stem k z left ++ dFront k m) ++ (run (2*k) N ++ x))
      (stem k z right ++ (qFront k m ++ grant k y))) :
    x = run k N ++ a ∧ Reads a (preB (k-1) ++ y) := by
  have dh := ch.demand (by omega)
  have py := hy.real.payload
  obtain ⟨u,v,e,s,f⟩ := hy.cut hk
  have h' : Reads ((stem k z left ++ dFront k m) ++ (run (2*k) N ++ x))
      ((stem k z right ++ (qFront k m ++ (run (3*k) P ++ u))) ++ v) := by
    simpa only [grant,e,List.append_assoc] using h
  rcases h'.cut with ⟨p,q,pq,r,t⟩ | ⟨p,q,pq,r,t⟩
  · have wf : fenced k (stem k z left ++ dFront k m) :=
      ⟨stem k z left ++ run m P,by simp [dFront]⟩
    have free : Barrier k (qFront k m) :=
      Barrier.before_neg (by simp [run]; omega) (by omega)
    have scan : Scan k (stem k z right ++ (qFront k m ++ (run (3*k) P ++ u))) v
        (fun p q => Reads (stem k z left ++ dFront k m) p → q = grant k y) :=
      scan_stem hk hz wf right (Scan.free free
        (Scan.grant e.symm py (fun _ => rfl) (s _)))
    have eq := scan pq dh t r
    rw [eq] at t
    exact (ch.pay_iff (by omega) py).mp t
  · rcases f with rfl | ⟨need,ending⟩
    · have bad := enough t
      simp [run] at bad
      omega
    · have wf : fenced k (stem k z right ++ (qFront k m ++ (run (3*k) P ++ u))) := by
        simpa only [List.append_assoc] using ending (stem k z right ++ qFront k m ++ run (3*k) P)
      have front : Barrier k (run m P ++ [N]) := Barrier.short (by simp [run]; omega)
      have scan : Scan k (stem k z left ++ dFront k m) (run (2*k) N ++ x)
          (fun p _ => Reads (stem k z right ++ (qFront k m ++ (run (3*k) P ++ u))) p → False) :=
        scan_stem hk hz wf left (Scan.free front
          (Scan.fence (by omega) (by simp [run]; omega) dh))
      exact (scan pq need t.swap r.swap).elim

/-- Delete surplus positives, and pair each negative in order. -/
theorem fund (h : x.count N ≤ m) : Reads (run m P) x := by
  induction x generalizing m with
  | nil =>
    clear h
    induction m with
    | zero => exact .nil
    | succ m ih => exact .left ih
  | cons s t ih =>
    cases s with
    | false =>
      cases m with
      | zero => simp [N] at h
      | succ m => exact .pair true (ih (by simpa [N] using h))
    | true => exact .right (ih (by simpa [N] using h))

theorem core_count (k : Nat) : (uCore k).count N = 3042 := by
  have h := (lock_spec 3).paired.count_N
  rw [(lock_spec 3).size] at h
  simp only [uCore,preA,lead,Bool.false_eq_true,ite_false,List.count_append]
  have e : (lock 3).count N = 3000 := by omega
  rw [e]
  simp [P,N,run,List.count_replicate]

theorem core_passage (hk : 6010 ≤ k) (enough : z.count N + 3043 ≤ m) :
    Reads (uCore k ++ run m P) (extra k z ++ run m P) := by
  have paid : Reads (run 20 N) (run (3*k) P) :=
    (fund (by simp [run]; omega)).swap
  have saved : Reads (run m P)
      (N :: (z ++ run (k-2) P ++ uCore k ++ run m P)) := by
    apply fund
    simp only [List.count_cons_self,List.count_append,core_count]
    simp [run,List.count_replicate,P,N] at enough ⊢
    omega
  have h₁ := paid.append ((Reads.runs (k-1)).swap.append
    ((Reads.leading false).append ((Reads.opposite (lock 3)).append
      (Reads.runs (k-2)).swap)))
  have h₂ := paid.append ((Reads.runs (k-1)).swap.append (Reads.pair false saved))
  simpa only [uCore,extra,middle,preA,preB,List.append_assoc,List.cons_append,List.nil_append,
    Bool.not_false,P] using h₁.append h₂

theorem front_passage (hk : 6010 ≤ k) (enough : z.count N + 3043 ≤ m)
    (left : Bool) :
    Reads (stem k z left ++ dFront k m) (stem k z (!left) ++ qFront k m) := by
  have h : Reads (stem k z left ++ run m P) (stem k z (!left) ++ run m P) := by
    cases left
    · exact core_passage hk enough
    · exact (core_passage hk enough).swap
  simpa only [dFront,qFront,List.append_assoc,List.cons_append,List.nil_append,
    P,N,Bool.not_false] using h.append (Reads.pair false (Reads.runs (k-2)).swap)

/-- The complete row crossing, in either physical orientation. The input
cut is just after the r forced pairs. The output is the next aligned
prelude, at the real header or at the terminal dummy. -/
theorem extension_iff (hk : 6010 ≤ k) (hm : m < k) (hz : Body k z)
    (enough : z.count N + 3043 ≤ m) (ch : Choice k a x) (hy : QEnd k y)
    (left : Bool) :
    Reads ((stem k z left ++ dFront k m) ++ (run (2*k) N ++ x))
      (stem k z (!left) ++ (qFront k m ++ grant k y)) ↔
    x = run k N ++ a ∧ Reads a (preB (k-1) ++ y) := by
  refine ⟨extension_force hk hm hz ch hy left (!left),fun h => ?_⟩
  rw [← List.append_assoc (stem k z (!left))]
  exact (front_passage hk enough left).append ((ch.pay_iff (by omega) hy.real.payload).mpr h)

end G3.Seams

