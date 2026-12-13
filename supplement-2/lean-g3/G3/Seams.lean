import G3.Connect

/-! Synchronization at ordinary packet boundaries (Rails §§5–7).
The input is a spelling of one branch of a menu, with arbitrary further
spelling after the intended packet. The proof does not assume the readers
choose the same menu alternative. -/
namespace G3.Seams
open Reading

variable {a b c d x y u v : Word} {k i j l m : Nat}

theorem ncons {j : Nat} (hj : 0 < j) (a : Word) :
    run j N ++ a = N :: (run (j-1) N ++ a) := by
  cases j with
  | zero => omega
  | succ j => rfl

theorem negative_head {j i : Nat} (hj : 0 < j)
    (h : Reads (run i N ++ a) (run l P ++ (run j N ++ b))) :
    ∃ n, i + n ≤ l ∧ Reads a (run n P ++ (run j N ++ b)) := by
  rw [ncons hj] at h ⊢
  exact h.grant

theorem exact_payment {j : Nat} (hj : 0 < j) (i : Nat) :
    Reads (run i N ++ a) (run i P ++ (run j N ++ b)) ↔
    Reads a (run j N ++ b) := by
  rw [ncons hj b]
  exact Reads.runs_iff i

private theorem split_run {s : Bool} (e : run i s = a ++ b) :
    a = run a.length s ∧ b = run b.length s ∧ a.length + b.length = i := by
  obtain ⟨l,ha,hb⟩ := List.replicate_eq_append_iff.mp e
  exact ⟨ha,hb,l⟩

/-- The first reader that runs out of positives must have its following
negative block paid for by the other reader's remaining positives. -/
theorem race (hj : 0 < j) (hm : 0 < m)
    (h : Reads (run i P ++ (run j N ++ a)) (run l P ++ (run m N ++ b))) :
    (∃ n, j + n ≤ l ∧ Reads a (run n P ++ (run m N ++ b))) ∨
    (∃ n, m + n ≤ i ∧ Reads b (run n P ++ (run j N ++ a))) := by
  rcases h.cut with ⟨p,q,e,_,r⟩ | ⟨p,q,e,_,r⟩
  · obtain ⟨_,eq,len⟩ := split_run e
    rw [eq] at r
    obtain ⟨n,hn,t⟩ := negative_head hm r
    exact .inl ⟨n,by omega,t⟩
  · obtain ⟨_,eq,len⟩ := split_run e
    rw [eq] at r
    obtain ⟨n,hn,t⟩ := negative_head hj r.swap
    exact .inr ⟨n,by omega,t⟩

theorem debit (hj : 0 < j) (hi : i < m)
    (h : Reads (run i P ++ (run j N ++ a)) (run l P ++ (run m N ++ b))) :
    ∃ n, j + n ≤ l ∧ Reads a (run n P ++ (run m N ++ b)) := by
  rcases race hj (by omega) h with ok | ⟨n,hn,_⟩
  · exact ok
  · omega

/-- The continuation of the B prelude is a real lock, a separator, or
the terminal dummy. The empty case stops just before the observed final
negative, as in Supply.Accepts. -/
inductive Payload : Word → Prop
  | stop : Payload []
  | dummy : Payload [N]
  | real {w z} : Lock w → Payload (w ++ z)

def after (j : Nat) (x : Word) : Word := run j N ++ (P :: N :: x)

theorem preB_eq (j : Nat) (x : Word) : preB j ++ x = after j x := by
  simp [preB,after]



theorem run_weight (n : Nat) :
    wt (run n P) = n ∧ wt (run n N) = -(n : Int) := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    simp only [run,P,N,List.replicate_succ,wt_P,wt_N] at *
    omega

theorem enough (h : Reads a b) : a.count N ≤ b.count P := by
  induction h with
  | nil => simp
  | left _ ih | right _ ih => simp [P,N] at ih ⊢ <;> omega
  | pair s _ ih => cases s <;> simp [P,N] at ih ⊢ <;> omega

private theorem blocked (small : a.length ≤ 3) (neg : 4 ≤ j)
    (h : Reads a (run i P ++ (run j N ++ b))) : False := by
  rw [← List.append_assoc] at h
  obtain ⟨p,q,rfl,r,_⟩ := h.swap.cut_left
  have x := enough r
  have := List.count_le_length (a := P) (l := p)
  simp [run,P,N,List.count_replicate] at x this
  rw [List.length_append] at small
  omega

private theorem cannot_escape (px : Payload x) (hi : i ≤ 2) (hj : 8 ≤ j)
    (h : Reads (P :: N :: x) (run i P ++ (run j N ++ b))) : False := by
  cases px with
  | stop => exact blocked (by decide) (by omega) h
  | dummy => exact blocked (by decide) (by omega) h
  | @real w z lw =>
    have h' : Reads (([P,N] ++ w) ++ z) ((run i P ++ run j N) ++ b) := by
      simpa using h
    rcases h'.cut with ⟨p,q,e,r,_⟩ | ⟨p,q,e,r,_⟩
    · have pos := congrArg (List.count P) e
      have used := enough r
      have neg := lw.paired.count_N
      have := lw.size
      simp [run,P,N,List.count_replicate] at pos used neg
      omega
    · have ne := r.nonneg
      have bd := Preface.through_lock (Preface.short (u := [P,N]) (by decide))
        lw.paired e
      rw [wt_append,(run_weight i).1,(run_weight j).2] at ne
      omega

theorem no_suffix (hk : 10 ≤ k) (hi : i ≤ k) (hl : l ≤ k)
    (hj : k - 2 ≤ j) (hm : k - 2 ≤ m) (px : Payload x) (py : Payload y) :
    ¬Reads (run i P ++ after j x) (run l P ++ after m y) := by
  intro h
  unfold after at h
  rcases race (by omega) (by omega) h with ⟨n,hn,t⟩ | ⟨n,hn,t⟩
  · exact cannot_escape px (by omega) (by omega) t
  · exact cannot_escape py (by omega) (by omega) t

/-- One finite choice tree branch at an entry. The recursive cases may
return to other entries, with no assumption about their intended words. -/
inductive Choice (k : Nat) : Word → Word → Prop where
  | intended (a : Word) : Choice k a (run k N ++ a)
  | suffix {a x : Word} {i j : Nat} : i ≤ k → k-2 ≤ j → Payload x →
      Choice k a (run i P ++ after j x)
  | over {a x : Word} {i : Nat} : i < k-1 → Choice k a (run i P ++ (run (k+1) N ++ x))
  | retry {a b x : Word} {i : Nat} : i < k-1 → Choice k b x →
      Choice k a (run i P ++ (N :: P :: (run (k-5) N ++ x)))
  | short {a b x : Word} : Choice k b x → Choice k a (P :: (run (k-5) N ++ x))
  | again {a b x : Word} {j : Nat} : k-6 ≤ j → Choice k b x → Choice k a (run j N ++ x)

/-- All k positives must still be available. No finite chain of returns
through a guard can improve the available budget. -/
theorem Choice.force (hk : 10 ≤ k) (ch : Choice k a x) (py : Payload y)
    (hl : l ≤ k) (h : Reads x (run l P ++ after (k-1) y)) :
    l = k ∧ x = run k N ++ a ∧ Reads a (after (k-1) y) := by
  unfold after at h
  induction ch generalizing l with
  | intended a =>
    obtain ⟨n,hn,r⟩ := negative_head (by omega) h
    have : n = 0 := by omega
    subst n
    exact ⟨by omega,rfl,r⟩
  | suffix hi hj px => exact (no_suffix hk hi hl hj (by omega) px py h).elim
  | over hi =>
    obtain ⟨n,hn,_⟩ := debit (by omega) hi h
    omega
  | retry hi _ ih =>
    obtain ⟨n,hn,r⟩ := debit (j := 1) (a := P :: _) (by decide) hi h
    obtain ⟨m,hm,t⟩ := debit (i := 1) (by omega) (by omega) r
    have := (ih (by omega) t).1
    omega
  | short _ ih =>
    obtain ⟨m,hm,t⟩ := debit (i := 1) (by omega) (by omega) h
    have := (ih (by omega) t).1
    omega
  | again hj _ ih =>
    obtain ⟨m,hm,t⟩ := negative_head (by omega) h
    have := (ih (by omega) t).1
    omega

theorem Choice.pay (hk : 10 ≤ k) (ch : Choice k a x) (py : Payload y) (hi : i ≤ 3*k)
    (h : Reads (run (2*k) N ++ x) (run i P ++ (preB (k-1) ++ y))) :
    i = 3*k ∧ x = run k N ++ a ∧ Reads a (preB (k-1) ++ y) := by
  rw [preB_eq] at h ⊢
  obtain ⟨l,hl,t⟩ := negative_head (by omega) h
  obtain ⟨eq,r⟩ := ch.force hk py (by omega) t
  exact ⟨by omega,r⟩

theorem Choice.pay_iff (hk : 10 ≤ k) (ch : Choice k a x) (py : Payload y) :
    Reads (run (2*k) N ++ x) (run (3*k) P ++ (preB (k-1) ++ y)) ↔
    x = run k N ++ a ∧ Reads a (preB (k-1) ++ y) := by
  refine ⟨fun h => (ch.pay hk py (Nat.le_refl _) h).2, ?_⟩
  rintro ⟨rfl,r⟩
  rw [← List.append_assoc,Reads.run_add,show 2*k+k=3*k by omega]
  exact (Reads.runs _).append r



open Certificate (lock lock_spec checked plain_separated first_lock_distinct)

/-- For a separator comparison it suffices that both lock prefixes be
present. In particular a mismatch cannot be repaired by the continuation. -/
private theorem identifies {J K : Word} {L : Nat} {mark : Bool}
    (lJ : Lock J) (lK : Lock K) (sep : Separated J (bar K))
    (h : Reads (preA L mark ++ (J ++ a)) (preB L ++ (bar K ++ b))) : K = J := by
  rw [Reads.prelude_iff, ← List.append_assoc, ← List.append_assoc [P,N]] at h
  have sf := lead_short mark
  have sg : ([P,N] : Word).length ≤ 3 := by decide
  have e := (Reads.align (Preface.short sf) (Preface.short sg)
    (by omega) (by omega) lJ lK.complement sep h).1
  simpa only [bar_bar] using congrArg bar e

theorem first_sep (ok : checked) :
    Separated (lock 1) (bar (lock 3)) :=
  plain_separated ok (.head _) (.tail _ (.tail _ (.head _)))

theorem third_sep (ok : checked) :
    Separated (lock 3) (bar (lock 1)) :=
  plain_separated ok (.tail _ (.tail _ (.head _))) (.head _)

theorem sep_sep (ok : checked) :
    Separated (lock 3) (bar (lock 3)) :=
  plain_separated ok (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.head _)))

/-- The prelude, separator and outgoing r runs. -/
theorem separator (ok : checked) (hk : 10 ≤ k) {j : Nat} (hj : 0 < j) :
    Reads (preA (k-1) false ++ (lock 3 ++ (run (k-2) P ++ (run j N ++ a))))
      (preB (k-1) ++ (bar (lock 3) ++ (run (k-2) N ++ b))) ↔ Reads (run j N ++ a) b := by
  rw [ncons hj a]
  have h := Reading.Reads.token_iff (k-1) false
    (ss := []) (ts := []) (lock_spec 3) (lock_spec 3).complement
    (sep_sep ok) (lock_spec 3) (sep_sep ok) rfl
    (protected_runs (k-2) (by omega) b (run (j-1) N ++ a)).swap
  simp only [slots,List.nil_append,true_and,
    and_iff_right (show Compatible [] [] from .nil)] at h
  rw [h]
  constructor
  · intro t
    exact ((Reads.runs_iff _).mp t.swap).swap
  · intro t
    exact (Reads.runs _).swap.append t

/-- The two sides of the separator, one ending just before a new
negative run and one just before a new positive grant. -/
def sepA (k : Nat) (a : Word) : Word :=
  preA (k-1) false ++ (lock 3 ++ (run (k-2) P ++ a))

def sepB (k : Nat) (b : Word) : Word :=
  preB (k-1) ++ (bar (lock 3) ++ (run (k-2) N ++ b))

def grant (k : Nat) (y : Word) : Word := run (3*k) P ++ (preB (k-1) ++ y)

def decorated (k : Nat) (first : Bool) (a : Word) : Word :=
  if first then sepA k (run (3*k) N ++ a) else a

def tail (k : Nat) (first : Bool) (x : Word) : Word :=
  if first then run (2*k) N ++ x else
    run (3*k) N ++ sepA k (run (2*k) N ++ x)

def grants (k : Nat) (y : Word) : Word :=
  run (3*k) P ++ sepB k (grant k y)

/-- A real A body may also stop at its optional mark. -/
inductive RealA (k : Nat) : Word → Prop where
  | body (mark : Bool) (a : Word) : RealA k (preA (k-1) mark ++ (lock 1 ++ a))
  | stop (mark : Bool) : RealA k (preA (k-1) mark)

/-- The remainder just after a real B prelude, or its terminal dummy. -/
inductive RealB : Word → Prop where
  | body (b : Word) : RealB (bar (lock 1) ++ b)
  | dummy : RealB [N]
  | stop : RealB []

theorem RealB.payload (rb : RealB y) : Payload y := by
  cases rb with
  | body b => exact .real (lock_spec 1).complement
  | dummy => exact .dummy
  | stop => exact .stop

theorem RealA.no_separator (ok : checked) (ra : RealA k a) :
    ¬Reads a (sepB k b) := by
  cases ra with
  | body mark a =>
    intro h
    exact first_lock_distinct (identifies (lock_spec 1) (lock_spec 3) (first_sep ok) h).symm
  | stop mark =>
    exact Reads.mark_excludes_lock _ _ (lock_spec 3).complement

theorem RealB.no_separator (ok : checked) (rb : RealB y) :
    ¬Reads (sepA k a) (preB (k-1) ++ y) := by
  cases rb with
  | body b =>
    intro h
    exact first_lock_distinct (identifies (lock_spec 3) (lock_spec 1) (third_sep ok) h)
  | dummy =>
    exact Reads.dummy_excludes_lock _ _ (lock_spec 3)
  | stop =>
    intro h
    unfold sepA at h
    rw [Reads.prelude_iff, ← List.append_assoc] at h
    exact Reads.no_short (lead_short _) (lock_spec 3) (by decide) h

theorem pay_full (hk : 10 ≤ k) :
    Reads (run (3*k) N ++ a) (grant k y) ↔ Reads a (preB (k-1) ++ y) := by
  rw [grant,preB_eq]
  exact exact_payment (by omega) _

theorem first_grant (ok : checked) (hk : 10 ≤ k) (ra : RealA k a) (first : Bool) :
    Reads (decorated k first a) (sepB k (grant k y)) ↔
    first = true ∧ Reads a (preB (k-1) ++ y) := by
  cases first with
  | false => exact iff_of_false (ra.no_separator ok) (fun h => Bool.false_ne_true h.1)
  | true =>
    change Reads (sepA k _) (sepB k _) ↔ _
    rw [sepA,sepB,separator ok hk (by omega),pay_full hk]
    simp

theorem second_grant (ok : checked) (rb : RealB y) (first : Bool) :
    Reads (decorated k first a) (preB (k-1) ++ y) ↔
    first = false ∧ Reads a (preB (k-1) ++ y) := by
  cases first with
  | false => simp [decorated]
  | true => exact iff_of_false (rb.no_separator ok) (fun h => Bool.false_ne_true h.1.symm)

theorem pay_separator (hk : 10 ≤ k) :
    Reads (run (3*k) N ++ a) (grants k y) ↔ Reads a (sepB k (grant k y)) := by
  unfold grants sepB
  rw [preB_eq]
  exact exact_payment (by omega) _

/-- Both directions of the color lemma. The color and the choice are
forced before any vertical test of the next pair is used. -/
theorem ordinary (ok : checked) (hk : 10 ≤ k) (ra : RealA k a) (rb : RealB y)
    {next : Bool} (ch : Choice k (decorated k next a) x) (prev : Bool) :
    Reads (tail k prev x) (grants k y) ↔
      x = run k N ++ decorated k next a ∧ next = prev ∧ Reads a (preB (k-1) ++ y) := by
  cases prev with
  | true =>
    have p : Payload (bar (lock 3) ++ (run (k-2) N ++ grant k y)) :=
      .real (lock_spec 3).complement
    exact (ch.pay_iff hk p).trans (and_congr_right fun _ => first_grant ok hk ra next)
  | false =>
    change Reads (run (3*k) N ++ sepA k (run (2*k) N ++ x)) (grants k y) ↔ _
    rw [pay_separator hk,sepA,sepB,separator ok hk (by omega)]
    exact (ch.pay_iff hk rb.payload).trans (and_congr_right fun _ => second_grant ok rb next)

/-- A suffix in either grant, including a sole header grant. -/
def suffix (k : Nat) (first : Bool) (y : Word) : Word :=
  if first then sepB k (grant k y) else preB (k-1) ++ y

theorem suffix_iff (ok : checked) (hk : 10 ≤ k) (hi : i ≤ k)
    (ra : RealA k a) (rb : RealB y)
    {next : Bool} (ch : Choice k (decorated k next a) x) (first : Bool) :
    Reads x (run i P ++ suffix k first y) ↔
    i = k ∧ x = run k N ++ decorated k next a ∧ next = first ∧
      Reads a (preB (k-1) ++ y) := by
  have step : Reads (decorated k next a) (suffix k first y) ↔
      next = first ∧ Reads a (preB (k-1) ++ y) := by
    cases first
    · exact second_grant ok rb next
    · exact first_grant ok hk ra next
  constructor
  · intro h
    apply (and_congr_right fun _ => and_congr_right fun _ => step).mp
    cases first with
    | false =>
      unfold suffix at h ⊢
      simp only [Bool.false_eq_true, ite_false, preB_eq] at h ⊢
      exact ch.force hk rb.payload hi h
    | true =>
      have p : Payload (bar (lock 3) ++ (run (k-2) N ++ grant k y)) :=
        .real (lock_spec 3).complement
      simp only [suffix,ite_true,sepB,preB_eq] at h ⊢
      exact ch.force hk p hi h
  · rintro ⟨rfl,rfl,r⟩
    exact (Reads.runs _).append (step.mpr r)

/-- A real body cannot stop opposite the dummy, even if both observed
signs are left outside the reading relation. -/
theorem no_truncated_dummy (L : Nat) (mark : Bool) {w : Word} (lock : Lock w) :
    ¬Reads (preA L mark ++ (w ++ x)) (preB L) := by
  intro h
  have t := (Reads.prelude_iff (c := w ++ x) (d := []) L mark).mp (by simpa using h)
  rw [← List.append_assoc] at t
  exact Reads.no_short (lead_short _) lock (by decide) t

/-- Before a terminal observation, the decorated word must be plain,
and the real A body must have stopped before the first lock. -/
theorem terminal_iff (ok : checked) {next : Bool} (ra : RealA k a) :
    Reads (decorated k next a) (preB (k-1)) ↔
      next = false ∧ ∃ mark, a = preA (k-1) mark := by
  have s := second_grant (k := k) (a := a) ok RealB.stop next
  rw [List.append_nil] at s
  rw [s]
  apply and_congr_right
  intro _
  constructor
  · intro h
    cases ra with
    | body mark a => exact (no_truncated_dummy _ _ (lock_spec 1) h).elim
    | stop mark => exact ⟨mark,rfl⟩
  · rintro ⟨mark,rfl⟩
    exact (Reads.runs _).swap.append (Reads.leading mark)

/-- A whole real header and its vertical check, after a row crossing. -/
theorem header_iff (ok : checked) {α β : Type} [DecidableEq α]
    {labels : List α} {v : α} (hv : v ∈ labels) (allowed : α → β → Bool) (w : β)
    (mark flag : Bool) (pad : Word) (r : Nat) (hr : 0 < r)
    (next : Bool) (c d : Word) :
    Reads (decorated k next (preA (k-1) mark ++
      (lock 1 ++ (slots (lock 2) (Coding.rowA labels v flag pad.length) ++ (run r N ++ c)))))
      (preB (k-1) ++ (bar (lock 1) ++
        (slots (bar (lock 2)) (Coding.rowB labels allowed w pad) ++ (run r P ++ N :: d)))) ↔
    next = false ∧ allowed v w = true ∧ Reads c (N :: d) := by
  rw [second_grant ok (.body _) next,
    Certificate.checked_vertical_iff ok hv allowed w (k-1) mark flag pad r hr c d]

end G3.Seams

