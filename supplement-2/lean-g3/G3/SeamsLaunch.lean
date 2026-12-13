import G3.SeamsSuffix

/-! The launch. A catalogue is a decomposition of a physical sign word,
not a constraint on a reading. Each long grant is the fixed second header,
a separator, a body rejected by the initial header, or the terminal end. -/
namespace G3.Seams
open Reading
open Certificate (lock lock_spec checked)
variable {k i j : Nat} {ss ts a b x y u v w : Word}

inductive GrantAt (k : Nat) (ss target : Word) : Word → Prop where
  | second : RealB target → GrantAt k ss target target
  | separator (v : Word) : GrantAt k ss target (bar (lock 3) ++ v)
  | other {ts b : Word} : ss.length = ts.length → startsN b → ¬Compatible ss ts →
      GrantAt k ss target (outB k ts b)
  | dummy : GrantAt k ss target [N]
  | stop : GrantAt k ss target []

theorem GrantAt.payload (g : GrantAt k ss y x) : Payload x := by
  cases g with
  | second r => exact r.payload
  | separator => exact .real (lock_spec 3).complement
  | other => exact outB_real.payload
  | dummy => exact .dummy
  | stop => exact .stop

theorem GrantAt.unique (ok : checked) (hk : 10 ≤ k)
    (g : GrantAt k ss y x) (r : Reads (outA k false ss a) (preB (k-1) ++ x)) :
    x = y := by
  cases g with
  | second => rfl
  | separator v =>
    have bad := (Reading.Reads.prelude_iff _ _).mp r
    rw [← List.append_assoc,← List.append_assoc [P,N]] at bad
    have sf := lead_short false
    have sg : ([P,N] : Word).length ≤ 3 := by decide
    have e := (Reads.align (Preface.short sf) (Preface.short sg)
      (by omega) (by omega) (lock_spec 1) (lock_spec 3).complement (first_sep ok) bad).1
    have same : lock 3 = lock 1 := by simpa only [bar_bar] using congrArg bar e
    exact (Certificate.first_lock_distinct same.symm).elim
  | other len hb forbidden => exact (forbidden ((out_iff ok hk hb len).mp r).1).elim
  | dummy => exact (Reads.dummy_excludes_lock _ _ (lock_spec 1) r).elim
  | stop =>
    rw [List.append_nil] at r
    exact (no_truncated_dummy _ _ (lock_spec 1) r).elim

/-- A catalogue lists all grant positions, including those inside any
spelled menu alternatives. The induction continues immediately after
each grant, so a later grant cannot be skipped. -/
inductive Catalogue (k : Nat) (ss y : Word) : Word → Prop where
  | final {x : Word} : x.length < 2*k → Catalogue k ss y x
  | short {x w : Word} : Barrier k x → Catalogue k ss y w → Catalogue k ss y (x ++ w)
  | long {v : Word} : GrantAt k ss y v → Catalogue k ss y (preB (k-1) ++ v) →
      Catalogue k ss y (grant k v)

theorem Catalogue.scan (cat : Catalogue k ss y w) :
    Scan k w [] (fun _ q => ∃ v, q = grant k v ∧ GrantAt k ss y v) := by
  induction cat with
  | final small =>
    intro p q a e h r
    obtain ⟨n,t,hn,rfl⟩ := h.negative
    subst_vars
    rw [List.length_append] at small
    rw [List.append_nil] at r
    have used := enough r
    rw [List.count_append,List.count_replicate_self] at used
    have := List.count_le_length (a := P) (l := q)
    omega
  | short hx _ ih => exact Scan.free hx ih
  | long h _ ih =>
    exact Scan.grant (List.append_nil _) h.payload ⟨_,rfl,h⟩ ih

def initial (k : Nat) (ss a : Word) : Word :=
  run (3*k) N ++ outA k false ss a

theorem initial_eq (k : Nat) (ss a : Word) :
    initial k ss a = run (2*k) N ++ (run k N ++ outA k false ss a) := by
  rw [← List.append_assoc,Reads.run_add,show 2*k+k=3*k by omega]
  rfl

/-- The reader that departs the padding last must meet the fixed
second header, even when the two copies use different spelling branches. -/
theorem depart (ok : checked) (hk : 10 ≤ k) (cat : Catalogue k ss y w)
    (h : Reads (u ++ initial k ss a) w) :
    Reads (outA k false ss a) (preB (k-1) ++ y) := by
  obtain ⟨p,q,e,_,r⟩ := h.cut_left
  obtain ⟨t,g,at₀⟩ := cat.scan e (long_demand hk (outA k false ss a)) (by simpa [initial] using r)
  rw [List.append_nil] at g
  rw [g] at r
  have hit := (pay_full hk).mp r
  rwa [at₀.unique ok hk hit] at hit

theorem launch_force (ok : checked) (hk : 10 ≤ k)
    (left : Catalogue k ts x (initial k ss a))
    (right : Catalogue k ss y (initial k ts b))
    (h : Reads (run i P ++ initial k ss a) (run j P ++ initial k ts b)) :
    Reads (outA k false ss a) (preB (k-1) ++ y) ∨
    Reads (outA k false ts b) (preB (k-1) ++ x) := by
  rcases h.cut with ⟨_,_,_,_,r⟩ | ⟨_,_,_,_,r⟩
  · exact .inr (depart ok hk left r.swap)
  · exact .inl (depart ok hk right r)

/-- Pay every preceding negative with the launch padding. This works
for arbitrary padding on the faster copy. -/
theorem launch_build (i j : Nat) (e : w = u ++ grant k y) (budget : u.count N ≤ i)
    (h : Reads (outA k false ss a) (preB (k-1) ++ y)) :
    Reads (run i P ++ initial k ss a) (run j P ++ w) := by
  have h₀ : Reads (run i P) (run j P ++ u) := by
    apply fund
    simpa [run,List.count_replicate,P,N] using budget
  have h₁ := (Reads.runs (3*k)).append h
  rw [e,← List.append_assoc]
  exact h₀.append h₁

/-- An exact launch equivalence, allowing either reader to depart first. -/
theorem launch_iff (ok : checked) (hk : 10 ≤ k)
    (left : Catalogue k ts x (initial k ss a))
    (right : Catalogue k ss y (initial k ts b))
    (el : initial k ss a = u ++ grant k x) (bl : u.count N ≤ j)
    (er : initial k ts b = v ++ grant k y) (br : v.count N ≤ i) :
    Reads (run i P ++ initial k ss a) (run j P ++ initial k ts b) ↔
    Reads (outA k false ss a) (preB (k-1) ++ y) ∨
    Reads (outA k false ts b) (preB (k-1) ++ x) := by
  refine ⟨launch_force ok hk left right,?_⟩
  rintro (h|h)
  · exact launch_build i j er br h
  · exact (launch_build j i el bl h).swap

end G3.Seams

