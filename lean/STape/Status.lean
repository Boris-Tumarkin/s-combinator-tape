/-
The local state of the detectors (Section 5, "Local state"): the four labels of Section 2,
the first-argument status, and the predicates IR and IR+ of Section 7.1.
-/
import STape.Library
namespace STape
open Tm

/-- The label of a node of a raw snapshot, by the normality of its two children.
A leaf gets the last label. -/
inductive Label where
  | F     -- left nonnormal, right nonnormal
  | R     -- left normal, right nonnormal
  | L     -- left nonnormal, right normal
  | dash  -- both normal (the paper's –)
  deriving DecidableEq, Repr

def label : Tm → Label
  | S => .dash
  | app l r =>
    match nf l, nf r with
    | false, false => .F
    | true, false => .R
    | false, true => .L
    | true, true => .dash

/-- The status of the first argument of a normal bracket or pair: for a bracket the status
of its argument, for a pair the left child's first-argument status, otherwise ⊥. -/
def first : Tm → Option Nat
  | S => none
  | app l r =>
    match arity (l ⬝ r) with
    | some 1 => arity r
    | some 2 => first l
    | _ => none

/-- IR: true exactly at an application with left status 2 and right child normal
(an innermost redex). -/
def IR : Tm → Bool
  | S => false
  | app l r => arity l == some 2 && nf r

/-- IR+: IR, and the right child has status 2, the left child's first-argument status is 0
or 1, and the right child's first-argument status is 2. -/
def IRp : Tm → Bool
  | S => false
  | app l r =>
    IR (l ⬝ r) && arity r == some 2 && (first l == some 0 || first l == some 1)
      && first r == some 2

theorem label_eq_F {l r : Tm} : label (l ⬝ r) = .F ↔ ¬ Normal l ∧ ¬ Normal r := by
  simp only [label, normal_iff_nf]
  cases nf l <;> cases nf r <;> simp

theorem label_eq_R {l r : Tm} : label (l ⬝ r) = .R ↔ Normal l ∧ ¬ Normal r := by
  simp only [label, normal_iff_nf]
  cases nf l <;> cases nf r <;> simp

theorem label_eq_L {l r : Tm} : label (l ⬝ r) = .L ↔ ¬ Normal l ∧ Normal r := by
  simp only [label, normal_iff_nf]
  cases nf l <;> cases nf r <;> simp

theorem label_eq_dash {l r : Tm} : label (l ⬝ r) = .dash ↔ Normal l ∧ Normal r := by
  simp only [label, normal_iff_nf]
  cases nf l <;> cases nf r <;> simp

theorem Normal.arity_pair {a b : Tm} (ha : Normal a) (hb : Normal b) :
    arity (S ⬝ a ⬝ b) = some 2 := arity_two ha.arity_isSome hb.arity_isSome

theorem Normal.arity_br {a : Tm} (ha : Normal a) : arity (S ⬝ a) = some 1 :=
  arity_one ha.arity_isSome

/-- IR is the test for an innermost redex: a normal pair applied to a normal value. -/
theorem IR_iff {t : Tm} :
    IR t = true ↔ ∃ a b z, t = S ⬝ a ⬝ b ⬝ z ∧ Normal a ∧ Normal b ∧ Normal z := by
  constructor
  · intro h
    cases t with
    | S => simp [IR] at h
    | app l r =>
      simp only [IR, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨a, b, rfl, ha, hb⟩ := (arity_spec l).2.2.1 h.1
      exact ⟨a, b, r, rfl, normal_of_arity_isSome _ ha, normal_of_arity_isSome _ hb,
        normal_iff_nf.mpr h.2⟩
  · rintro ⟨a, b, z, rfl, ha, hb, hz⟩
    simp [IR, ha.arity_pair hb, normal_iff_nf.mp hz]

theorem IR_redex {a b z : Tm} (ha : Normal a) (hb : Normal b) (hz : Normal z) :
    IR (S ⬝ a ⬝ b ⬝ z) = true := IR_iff.mpr ⟨a, b, z, rfl, ha, hb, hz⟩

theorem IRp_IR {t : Tm} (h : IRp t = true) : IR t = true := by
  cases t with
  | S => simp [IRp] at h
  | app l r =>
    simp only [IRp, Bool.and_eq_true] at h
    exact h.1.1.1

theorem RightFailing.not_IR {t : Tm} (h : RightFailing t) : IR t = false := by
  cases hIR : IR t with
  | false => rfl
  | true =>
    obtain ⟨a, b, z, e, ha, hb, hz⟩ := IR_iff.mp hIR
    exact (h.not_innermost ⟨a, b, z, e, ha, hb, hz⟩).elim

theorem BothRF.label {u : Tm} (h : BothRF u) : label u = .F := by
  obtain ⟨l, r, rfl, hl, hr⟩ := h
  exact label_eq_F.mpr ⟨hl.fails.not_normal, hr.fails.not_normal⟩

theorem label_redex {a b z : Tm} (ha : Normal a) (hb : Normal b) (hz : Normal z) :
    label (S ⬝ a ⬝ b ⬝ z) = .dash := label_eq_dash.mpr ⟨.two ha hb, hz⟩

end STape
