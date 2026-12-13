import G3.SeamsLaunch
import G3.Finite
import G3.JoinSlots
import G3.Detector

/-! Global synchronization for paired words with specified physical cuts.
The third index of Checks is the conjunction of the finite table tests,
entry and color equalities, with disjunction at the two possible launch
orientations. No constructor assumes a successful reading. -/
namespace G3.Seams
open Reading
open Certificate (checked_true lock lock_spec)

inductive Checks (k : Nat) : Word → Word → Prop → Prop where
  /-- In Accepts, neither of the observed final signs belongs to the prefixes. -/
  | stop : Checks k (preA (k-1) false) (preB (k-1)) True
  | endpoint (mark : Bool) :
      Checks k (preA (k-1) mark) (preB (k-1) ++ [N]) (mark = true)
  | no_mark (mark : Bool) (ss a : Word) :
      Checks k (outA k mark ss a) (preB (k-1)) False
  | no_dummy (mark : Bool) (ts b : Word) :
      Checks k (preA (k-1) mark) (preB (k-1) ++ outB k ts b) False
  | swap {a b : Word} {p : Prop} : Checks k a b p → Checks k b a p
  | token {m n : Nat} {a b : Word} {p : Prop} (A B : Vertical.Label m n) :
      startsN b → Checks k a b p →
      Checks k (outA k A.datum.marked.isSome (Vertical.slotsA A) a)
        (preB (k-1) ++ outB k (Vertical.slotsB B) b) (Vertical.Test A B ∧ p)
  | ordinary {a x y : Word} {p : Prop} (prev next : Bool) :
      RealA k a → RealB y → Choice k (decorated k next a) x →
      Checks k a (preB (k-1) ++ y) p →
      Checks k (tail k prev x) (grants k y)
        (x = run k N ++ decorated k next a ∧ next = prev ∧ p)
  | plain {a y : Word} {p : Prop} (next : Bool) :
      RealB y → Checks k a (preB (k-1) ++ y) p →
      Checks k (decorated k next a) (preB (k-1) ++ y) (next = false ∧ p)
  | extension {m : Nat} {a x y z : Word} {p : Prop} (left : Bool) :
      m < k → Body k z → z.count N + 3043 ≤ m → Choice k a x → QEnd k y →
      Checks k a (preB (k-1) ++ y) p →
      Checks k ((stem k z left ++ dFront k m) ++ (run (2*k) N ++ x))
        (stem k z (!left) ++ (qFront k m ++ grant k y)) (x = run k N ++ a ∧ p)
  | launch {i j : Nat} {ss ts a b x y u v : Word} {p q : Prop} :
      Catalogue k ts x (initial k ss a) → Catalogue k ss y (initial k ts b) →
      initial k ss a = u ++ grant k x → u.count N ≤ j →
      initial k ts b = v ++ grant k y → v.count N ≤ i →
      Checks k (outA k false ss a) (preB (k-1) ++ y) p →
      Checks k (outA k false ts b) (preB (k-1) ++ x) q →
      Checks k (run i P ++ initial k ss a) (run j P ++ initial k ts b) (p ∨ q)

variable {k : Nat} {a b : Word} {p q : Prop}

/-- The same derivation handles soundness and construction, traversing
all comparisons and row extensions up to the actual observation. -/
theorem Checks.iff (hk : 6010 ≤ k) (cert : Checks k a b p) : Reads a b ↔ p := by
  have hs : 10 ≤ k := by omega
  induction cert with
  | stop =>
    exact ⟨fun _ => trivial, fun _ => (Reads.runs _).swap.append (Reads.leading false)⟩
  | endpoint mark => exact Reads.dummy_iff _ mark
  | no_mark mark ss a => exact iff_false_intro (no_truncated_dummy _ _ (lock_spec 1))
  | no_dummy mark ts b => exact iff_false_intro (Reads.mark_excludes_lock _ _ (lock_spec 1).complement)
  | swap _ ih => exact ⟨fun r => ih.mp r.swap,fun f => (ih.mpr f).swap⟩
  | token A B hb _ ih =>
    rw [out_iff checked_true hs hb (Vertical.slot_lengths A B),Vertical.slots_iff]
    exact and_congr_right fun _ => ih
  | ordinary prev next ra rb ch _ ih =>
    rw [G3.Seams.ordinary checked_true hs ra rb ch prev]
    exact and_congr_right fun _ => and_congr_right fun _ => ih
  | plain next rb _ ih =>
    rw [second_grant checked_true rb next]
    exact and_congr_right fun _ => ih
  | extension left hm hz budget ch hy _ ih =>
    rw [extension_iff hk hm hz budget ch hy left]
    exact and_congr_right fun _ => ih
  | launch cl cr el bl er br _ _ ih jh =>
    rw [launch_iff checked_true hs cl cr el bl er br]
    exact or_congr ih jh

/-- Different decompositions of the same paired words cannot disagree
about acceptance, even if their cuts were specified independently. -/
theorem Checks.agree (hk : 6010 ≤ k) (c : Checks k a b p) (d : Checks k a b q) :
    p ↔ q := (c.iff hk).symm.trans (d.iff hk)

/-- One checked comparison of labels outside a recursive derivation. -/
theorem token_iff {m n : Nat} (hk : 6010 ≤ k)
    (A B : Vertical.Label m n) (hb : startsN b) :
    Reads (outA k A.datum.marked.isSome (Vertical.slotsA A) a)
      (preB (k-1) ++ outB k (Vertical.slotsB B) b) ↔
      Vertical.Test A B ∧ Reads a b := by
  rw [out_iff checked_true (by omega) hb (Vertical.slot_lengths A B),Vertical.slots_iff]

end G3.Seams

namespace G3.Supply
open STape STape.Tm Seams

variable {k i d : Nat} {w A E : Word} {ys : List Word}

/-- All candidate cuts for this mark and terminal have a physical
decomposition. This is a property of the supplied spelling alone. -/
def Covers (k i : Nat) (w : Word) : Prop :=
  ∀ a b z : Word, w = a ++ .plus (some i) :: z → w = b ++ [.minus] →
    ∃ p, Checks k (a.map bit) (b.map bit) p

/-- A successful finite system of label tests at one marked cut. -/
def Passes (k i : Nat) (w : Word) : Prop :=
  ∃ (a b z : Word) (p : Prop), w = a ++ .plus (some i) :: z ∧ w = b ++ [.minus] ∧
    Checks k (a.map bit) (b.map bit) p ∧ p

theorem Passes.accepts (hk : 6010 ≤ k) (h : Passes k i w) : Accepts i w := by
  obtain ⟨a,b,z,_,u,v,c,h⟩ := h
  exact ⟨a,b,z,u,v,(c.iff hk).mpr h⟩

theorem accepts_iff (hk : 6010 ≤ k) (cov : Covers k i w) :
    Accepts i w ↔ Passes k i w := by
  refine ⟨?_,Passes.accepts hk⟩
  rintro ⟨a,b,z,u,v,r⟩
  obtain ⟨p,c⟩ := cov a b z u v
  exact ⟨a,b,z,p,u,v,c,(c.iff hk).mp r⟩

def CheckedProposal (k i : Nat) (ys : List Word) (A E : Word) : Prop :=
  ∃ Ys : List Word, (∀ Y ∈ Ys, Y ∈ ys) ∧
    Passes k i (A ++ (Ys.flatten ++ (E ++ [Sign.minus])))

theorem CheckedProposal.proposal (hk : 6010 ≤ k) (h : CheckedProposal k i ys A E) :
    Proposal i ys A E := by
  obtain ⟨words,mem,pass⟩ := h
  exact ⟨words,mem,pass.accepts hk⟩

theorem proposal_iff (hk : 6010 ≤ k)
    (cov : ∀ Ys : List Word, (∀ Y ∈ Ys, Y ∈ ys) →
      Covers k i (A ++ (Ys.flatten ++ (E ++ [Sign.minus])))) :
    Proposal i ys A E ↔ CheckedProposal k i ys A E := by
  refine ⟨?_,CheckedProposal.proposal hk⟩
  rintro ⟨words,mem,accepts⟩
  exact ⟨words,mem,(accepts_iff hk (cov words mem)).mp accepts⟩

/-- Constructive composition down to the literal S detector. Neither
a lock-check result nor a reading is assumed by this theorem. -/
theorem CheckedProposal.detect (hk : 6010 ≤ k) (hd : 0 < d) (ha : A ≠ [])
    (h : CheckedProposal k i ys A E) :
    (∃ n, detects i (ticks n (start d ys A E)) = true) ∧
    (∀ r : IRun, r.tree 0 = start d ys A E → r.Fair →
      ∃ n, detects i (r.tree n) = true) := by
  simp only [detects_spec]
  exact ⟨proposal_ticks hd ha (h.proposal hk),proposal_fair hd ha (h.proposal hk)⟩

end G3.Supply

