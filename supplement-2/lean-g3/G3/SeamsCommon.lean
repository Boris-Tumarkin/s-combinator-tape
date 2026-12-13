import G3.SeamsJoins

/-! Common starts inside one nonterminal packet, Rails §§7–8.
The two continuations may be spelled independently. At a repeated
entry it is the finite token data that must agree. -/
namespace G3.Seams
open Reading
open Certificate (checked_true lock_spec lock)

variable {k m : Nat} {a b x y z ss ts us w p q : Word}
  {prev next first mark : Bool}

/-- The second visit to an entry with a prescribed A label. The suffix
after its body is unrestricted. The visit may stop at the observed mark. -/
inductive Visit (k : Nat) (ss : Word) : Word → Prop where
  | body {y a : Word} {next mark : Bool} :
      Choice k (decorated k next (outA k mark ss a)) y → Visit k ss y
  | stop {y : Word} : Choice k (decorated k false (preA (k-1) false)) y → Visit k ss y

theorem Visit.reject (hk : 10 ≤ k) (v : Visit k ss y) (hb : startsN b)
    (len : ss.length = us.length) (forbidden : ¬Compatible ss us) :
    ¬Reads (tail k prev y) (grants k (outB k us b)) := by
  intro h
  cases v with
  | body ch =>
    have hit := (ordinary checked_true hk outA_real outB_real ch prev).mp h
    exact forbidden ((out_iff checked_true hk hb len).mp hit.2.2).1
  | stop ch =>
    have hit := (ordinary checked_true hk (.stop _) outB_real ch prev).mp h
    exact Reads.mark_excludes_lock _ _ (lock_spec 1).complement hit.2.2

inductive ForbiddenEnd (k : Nat) (ss : Word) : Word → Prop where
  | stop : ForbiddenEnd k ss []
  | dummy : ForbiddenEnd k ss [N]
  | header {us b : Word} : startsN b → ss.length = us.length → ¬Compatible ss us →
      ForbiddenEnd k ss (outB k us b)

theorem ForbiddenEnd.reject (hk : 10 ≤ k) (f : ForbiddenEnd k ss y) :
    ¬ Reads (outA k mark ss a) (preB (k-1) ++ y) := by
  intro h
  cases f with
  | stop =>
    rw [List.append_nil] at h
    exact no_truncated_dummy _ _ (lock_spec 1) h
  | dummy => exact Reads.dummy_excludes_lock _ _ (lock_spec 1) h
  | header hb len bad => exact bad ((out_iff checked_true hk hb len).mp h).1

/-- Physical descriptions of a grant opposite its packet's own menu.
In the three nontruncated cases x is one visit to that menu and y is
another. The choices at other entries are completely independent. -/
inductive Own (k : Nat) (x : Word) : Word → Prop where
  | marked {b ts : Word} {first : Bool} :
      Choice k (decorated k false (preA (k-1) false)) x →
      Own k x (suffix k first (outB k ts b))
  | nonlast {ss ts us b y : Word} {first prev next mark : Bool} :
      ss.length = ts.length → ss.length = us.length → ¬Compatible ss us → startsN b →
      Choice k (decorated k next (outA k mark ss (grants k (outB k us b)))) x →
      Visit k ss y → Own k x (suffix k first (outB k ts (tail k prev y)))
  | d_last {m : Nat} {ss ts z v y a : Word} {first next mark next' mark' : Bool} :
      m < k → ss.length = ts.length → Body k z →
      Choice k (decorated k next (outA k mark ss
        (extra k z ++ (qFront k m ++ grant k v)))) x →
      Choice k (decorated k next' (outA k mark' ss a)) y →
      QEnd k v → ForbiddenEnd k ss v →
      Own k x (suffix k first (outB k ts ((uCore k ++ dFront k m) ++ (run (2*k) N ++ y))))
  | q_last {m : Nat} {ss ts z v y b ss' ts' us' : Word}
      {first next mark prev next' mark' : Bool} :
      m < k → ss.length = ts.length → Body k z →
      Choice k (decorated k next (outA k mark ss
        ((extra k z ++ dFront k m) ++ (run (2*k) N ++ v)))) x →
      Visit k ss y → Body k (body ts') → ss'.length = ts'.length →
      Choice k (decorated k next' (outA k mark' ss' (grants k (outB k us' b)))) v →
      startsN b → ss.length = us'.length →
      (Compatible ss ts → Compatible ss' ts' → ¬Compatible ss us') →
      Own k x (suffix k first (outB k ts
        (uCore k ++ (qFront k m ++ grant k (outB k ts' (tail k prev y))))))

theorem Visit.endHeader (v : Visit k ss y) (prev : Bool) (hd : Body k (G3.Seams.body ts)) :
    QEnd k (outB k ts (tail k prev y)) := by
  cases v with
  | body ch | stop ch =>
    simpa only [G3.Seams.body,outB,List.append_assoc] using QEnd.header hd ch prev

theorem Own.reject (hk : 6010 ≤ k) (own : Own k x z) :
    ¬ Reads x (run k P ++ z) := by
  intro h
  have hs : 10 ≤ k := by omega
  cases own with
  | @marked b ts first ch =>
    have hit := (suffix_iff checked_true hs (Nat.le_refl _) (.stop _) outB_real ch first).mp h
    exact Reads.mark_excludes_lock _ _ (lock_spec 1).complement hit.2.2.2
  | nonlast len len' bad hb ch v =>
    have r := (suffix_out checked_true hs (Nat.le_refl _) (tail_starts hs _ _) len ch h).2
    exact v.reject hs hb len' bad r.swap
  | @d_last m ss ts z v y a first next mark next' mark' hm len hz ch ch' hv bad =>
    have hb : startsN ((uCore k ++ dFront k m) ++ (run (2*k) N ++ y)) := by
      rw [List.append_assoc]
      exact u_starts _
    have r := (suffix_out checked_true hs (Nat.le_refl _) hb len ch h).2
    have e := (extension_force hk hm hz ch' hv false true r.swap).2
    exact bad.reject hs ((second_grant checked_true hv.real next').mp e).2
  | @q_last m ss ts z v y b ss' ts' us' first next mark prev next' mark'
      hm len hz ch visit hd len' ch' hb same bad =>
    obtain ⟨p,r⟩ := suffix_out checked_true hs (Nat.le_refl _) (u_starts _) len ch h
    have hy := visit.endHeader prev hd
    have e := (extension_force hk hm hz ch' hy true false r).2
    have f := ((second_grant checked_true hy.real next').mp e).2
    obtain ⟨p',t⟩ := (out_iff checked_true hs (tail_starts hs prev y) len').mp f
    exact visit.reject hs hb same (bad p p') t.swap

/-- Partition the remainder of the packet into short segments and full
grants. Each full grant belongs to one of the cases above. -/
inductive Segment (k : Nat) (x rest : Word) : Word → Prop where
  | final {w : Word} : w.length < 2*k → Segment k x rest w
  | short {a b : Word} : Barrier k a → Segment k x rest b → Segment k x rest (a ++ b)
  | long {v w : Word} : w ++ rest = preB (k-1) ++ v → Payload v →
      Own k x (preB (k-1) ++ v) → Segment k x rest w →
      Segment k x rest (run (3*k) P ++ w)

theorem Segment.scan (hk : 6010 ≤ k) (need : Demand k b) (s : Segment k x b w) :
    Scan k w b (fun _ q => ∃ v, q = run (3*k) P ++ v ∧ Own k x v ∧ startsN v) := by
  induction s with
  | final small => exact Scan.fence (by omega) small need
  | short ha _ ih => exact Scan.free ha ih
  | @long v w e py own _ ih =>
    refine Scan.grant e py ⟨_,rfl,own,?_⟩ ih
    rw [preB_eq,after]
    exact ⟨_,ncons (by omega) _⟩

/-- A first packet exit leaves at most k positives at a grant of this
very packet. Spare positives may always be deleted. -/
theorem Segment.no_exit (hk : 6010 ≤ k) (need : Demand k b)
    (ch : Choice k a x) (s : Segment k x b w) (e : w = p ++ q) :
    ¬ Reads (run (2*k) N ++ x) (q ++ b) := by
  intro h
  obtain ⟨v,r,own,t,hv⟩ := s.scan hk need e (ch.demand (by omega)) h
  rw [r,hv] at h
  obtain ⟨l,hl,read⟩ := h.grant
  rw [← hv] at read
  have del : Reads [] (run (k-l) P) := (fund (by simp)).swap
  have pay := del.append read
  rw [List.nil_append,← List.append_assoc,Reads.run_add,show k-l+l=k by omega] at pay
  exact own.reject hk pay

/-- Neither path starting at a common suffix q of one packet can reach
the next menu successfully. The suffix can start partway into a grant.
The two entries may make unrelated subsequent choices. -/
theorem no_common (hk : 6010 ≤ k) (ch : Choice k a x) (ch' : Choice k b y)
    (left : Segment k y (run (2*k) N ++ x) w)
    (right : Segment k x (run (2*k) N ++ y) w)
    (e : w = p ++ q) :
    ¬Reads (q ++ (run (2*k) N ++ x)) (q ++ (run (2*k) N ++ y)) := by
  intro h
  rcases h.cut with ⟨u,v,f,_,r⟩ | ⟨u,v,f,_,r⟩
  · exact right.no_exit hk (ch'.demand (by omega)) ch (p := p ++ u) (q := v)
      (by simp only [e,f,List.append_assoc]) r
  · exact left.no_exit hk (ch.demand (by omega)) ch' (p := p ++ u) (q := v)
      (by simp only [e,f,List.append_assoc]) r.swap

theorem common_negative {j : Nat} (h : 0 < j) (a b : Word) :
    ¬Reads (run j N ++ a) (run j N ++ b) := by
  intro hit
  rw [ncons h a,ncons h b] at hit
  cases hit

/-- If the other path has stopped before the optional mark of the A
header, its whole remaining positive prefix is too short to pay a debit.
The initial k negatives cannot help. -/
theorem no_early_mark (hk : 6010 ≤ k) (ch : Choice k a x)
    (e : run k N ++ preA (k-1) false = p ++ q) :
    ¬ Reads q (w ++ (run (2*k) N ++ x)) := by
  intro h
  obtain ⟨u,v,f,_,r⟩ := h.swap.cut_left
  have bad : Scan k (run k N ++ preA (k-1) false) [] (fun _ _ => False) := by
    refine Scan.free (Barrier.neg (by omega) _) ?_
    intro s t y eq need rd
    obtain ⟨n,z,hn,rfl⟩ := need.negative
    have small : (preA (k-1) false).length < 2*k := by
      simp [preA,lead,run]
      omega
    rw [eq,List.length_append] at small
    rw [List.append_nil] at rd
    have used := enough rd
    rw [List.count_append,List.count_replicate_self] at used
    have := List.count_le_length (a := P) (l := t)
    omega
  exact bad (p := p ++ u) (q := v) (by simp only [e,f,List.append_assoc])
    (ch.demand (by omega)) (by simpa using r)

end G3.Seams

