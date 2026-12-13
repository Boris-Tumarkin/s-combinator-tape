/-
Stage 1, part 1.  Terms over one leaf S, the rule `S a b c → (a c)(b c)` at any address,
normal values, innermost steps.  (Proof.md, Sections 1 and 2.)
-/
namespace STape

/-- Reflexive transitive closure of a relation (finite reduction sequences). -/
inductive Star {α : Type} (R : α → α → Prop) : α → α → Prop
  | refl {a : α} : Star R a a
  | head {a b c : α} : R a b → Star R b c → Star R a c

namespace Star
variable {α : Type} {R : α → α → Prop}

theorem single {a b : α} (h : R a b) : Star R a b := .head h .refl

theorem trans {a b c : α} (h₁ : Star R a b) (h₂ : Star R b c) : Star R a c := by
  induction h₁ with
  | refl => exact h₂
  | head h _ ih => exact .head h (ih h₂)

theorem tail {a b c : α} (h₁ : Star R a b) (h₂ : R b c) : Star R a c :=
  h₁.trans (single h₂)

theorem map {β : Type} {Q : β → β → Prop} (f : α → β)
    (hf : ∀ a b, R a b → Q (f a) (f b)) {a b : α} (h : Star R a b) : Star Q (f a) (f b) := by
  induction h with
  | refl => exact .refl
  | head h _ ih => exact .head (hf _ _ h) ih

theorem mono {Q : α → α → Prop} (hf : ∀ a b, R a b → Q a b) {a b : α} (h : Star R a b) :
    Star Q a b := map id hf h

/-- Induction that adds steps at the end. -/
theorem tail_induction {a : α} {motive : α → Prop} (h0 : motive a)
    (hs : ∀ b c, Star R a b → R b c → motive b → motive c) {b : α} (h : Star R a b) :
    motive b := by
  induction h with
  | refl => exact h0
  | head hab _ ih =>
    exact ih (hs _ _ .refl hab h0) (fun x y hx hxy mx => hs x y (.head hab hx) hxy mx)

/-- A property preserved by single steps is preserved by sequences. -/
theorem preserve {P : α → Prop} (hP : ∀ a b, R a b → P a → P b) {a b : α}
    (h : Star R a b) (ha : P a) : P b := by
  induction h with
  | refl => exact ha
  | head hab _ ih => exact ih (hP _ _ hab ha)

end Star

/-- Terms: binary trees over one leaf `S`. -/
inductive Tm where
  | S : Tm
  | app : Tm → Tm → Tm
  deriving DecidableEq, Repr, Inhabited

/-- Application of terms (juxtaposition in the paper; it associates to the left). -/
infixl:70 " ⬝ " => Tm.app

namespace Tm

/-- Number of S leaves. -/
def leaves : Tm → Nat
  | S => 1
  | app l r => l.leaves + r.leaves

/-- Number of nodes (leaves and applications); used as an induction measure. -/
def size : Tm → Nat
  | S => 1
  | app l r => l.size + r.size + 1

theorem size_pos (t : Tm) : 0 < t.size := by cases t <;> simp [size]

theorem leaves_pos (t : Tm) : 0 < t.leaves := by
  induction t with
  | S => simp [leaves]
  | app l r ihl _ => simp [leaves]; omega

end Tm

open Tm

/-- A normal value is `S`, `[a] = S a`, or `⟨a,b⟩ = S a b`, with normal children. -/
inductive Normal : Tm → Prop
  | leaf : Normal S
  | one {a : Tm} : Normal a → Normal (S ⬝ a)
  | two {a b : Tm} : Normal a → Normal b → Normal (S ⬝ a ⬝ b)

/-- The arity status of Section 5: `some k` for a normal value whose head S has `k = 0,1,2`
arguments, `none` (the paper's ⊥) for a nonnormal term.  Computed bottom-up. -/
def arity : Tm → Option Nat
  | S => some 0
  | app l r =>
    match arity l, arity r with
    | some 0, some _ => some 1
    | some 1, some _ => some 2
    | _, _ => none

/-- Normality as a computable test: the status is not ⊥. -/
def nf (t : Tm) : Bool := (arity t).isSome

theorem arity_app_eq (l r : Tm) :
    arity (l ⬝ r) =
      match arity l, arity r with
      | some 0, some _ => some 1
      | some 1, some _ => some 2
      | _, _ => none := rfl

theorem arity_spec (t : Tm) :
    (arity t = some 0 → t = S) ∧
    (arity t = some 1 → ∃ a, t = S ⬝ a ∧ (arity a).isSome) ∧
    (arity t = some 2 → ∃ a b, t = S ⬝ a ⬝ b ∧ (arity a).isSome ∧ (arity b).isSome) ∧
    (∀ n, arity t = some (n + 3) → False) := by
  induction t with
  | S => simp [arity]
  | app l r ihl ihr =>
    rw [arity_app_eq]
    obtain ⟨l0, l1, _, _⟩ := ihl
    split
    · next n hl hr =>
      refine ⟨by simp, fun _ => ⟨r, ?_, by simp [hr]⟩, by simp, by simp⟩
      rw [l0 hl]
    · next n hl hr =>
      refine ⟨by simp, by simp, fun _ => ?_, by simp⟩
      obtain ⟨a, rfl, ha⟩ := l1 hl
      exact ⟨a, r, rfl, ha, by simp [hr]⟩
    · simp

theorem arity_le_two {t : Tm} {n : Nat} (h : arity t = some n) : n ≤ 2 := by
  rcases Nat.lt_or_ge n 3 with h3 | h3
  · omega
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    exact ((arity_spec t).2.2.2 k h).elim

theorem arity_one {a : Tm} (h : (arity a).isSome) : arity (S ⬝ a) = some 1 := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h
  simp [arity, hn]

theorem arity_two {a b : Tm} (ha : (arity a).isSome) (hb : (arity b).isSome) :
    arity (S ⬝ a ⬝ b) = some 2 := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hb
  rw [arity_app_eq, arity_one ha, hn]
  rfl

theorem Normal.arity_isSome {t : Tm} (h : Normal t) : (arity t).isSome := by
  induction h with
  | leaf => rfl
  | one _ ih => rw [arity_one ih]; rfl
  | two _ _ iha ihb => rw [arity_two iha ihb]; rfl

theorem normal_of_arity_isSome : ∀ (t : Tm), (arity t).isSome → Normal t
  | S, _ => .leaf
  | app l r, h => by
    have hl := normal_of_arity_isSome l
    have hr := normal_of_arity_isSome r
    cases hk : arity (l ⬝ r) with
    | none => simp [hk] at h
    | some k =>
      have h2 := arity_le_two hk
      obtain ⟨s0, s1, s2, _⟩ := arity_spec (l ⬝ r)
      rcases k with _ | _ | _ | k
      · exact absurd (s0 hk) (by simp)
      · obtain ⟨a, e, ha⟩ := s1 hk
        injection e with e1 e2
        subst e1 e2
        exact .one (hr ha)
      · obtain ⟨a, b, e, ha, hb⟩ := s2 hk
        injection e with e1 e2
        subst e1 e2
        have := hl (by rw [arity_one ha]; rfl)
        cases this with
        | one h' => exact .two h' (hr hb)
      · omega

theorem normal_iff_nf {t : Tm} : Normal t ↔ nf t = true :=
  ⟨fun h => h.arity_isSome, normal_of_arity_isSome t⟩

instance (t : Tm) : Decidable (Normal t) := decidable_of_iff _ normal_iff_nf.symm

theorem Normal.of_one {a : Tm} (h : Normal (S ⬝ a)) : Normal a := by
  cases h with
  | one h => exact h

theorem Normal.of_two {a b : Tm} (h : Normal (S ⬝ a ⬝ b)) : Normal a ∧ Normal b := by
  cases h with
  | two ha hb => exact ⟨ha, hb⟩

/-- Shape of a normal application. -/
theorem Normal.app_cases {l r : Tm} (h : Normal (l ⬝ r)) :
    (l = S ∧ Normal r) ∨ (∃ a, l = S ⬝ a ∧ Normal a ∧ Normal r) := by
  cases h with
  | one h => exact .inl ⟨rfl, h⟩
  | two ha hb => exact .inr ⟨_, rfl, ha, hb⟩

theorem Normal.left {l r : Tm} (h : Normal (l ⬝ r)) : Normal l := by
  rcases h.app_cases with ⟨rfl, _⟩ | ⟨a, rfl, ha, _⟩
  · exact .leaf
  · exact .one ha

theorem Normal.right {l r : Tm} (h : Normal (l ⬝ r)) : Normal r := by
  rcases h.app_cases with ⟨_, h⟩ | ⟨a, _, _, h⟩ <;> exact h

/-- The only rewrite, `S a b c → (a c)(b c)`, at any address and with arbitrary operands. -/
inductive Step : Tm → Tm → Prop
  | root (a b c : Tm) : Step (S ⬝ a ⬝ b ⬝ c) (a ⬝ c ⬝ (b ⬝ c))
  | left {l l' : Tm} (r : Tm) : Step l l' → Step (l ⬝ r) (l' ⬝ r)
  | right (l : Tm) {r r' : Tm} : Step r r' → Step (l ⬝ r) (l ⬝ r')

/-- An innermost step: the contracted redex has normal proper subterms. -/
inductive IStep : Tm → Tm → Prop
  | root {a b c : Tm} : Normal a → Normal b → Normal c →
      IStep (S ⬝ a ⬝ b ⬝ c) (a ⬝ c ⬝ (b ⬝ c))
  | left {l l' : Tm} (r : Tm) : IStep l l' → IStep (l ⬝ r) (l' ⬝ r)
  | right (l : Tm) {r r' : Tm} : IStep r r' → IStep (l ⬝ r) (l ⬝ r')

/-- Innermost step at an address (a word of child choices from the root: `false` = left). -/
inductive IStepAt : List Bool → Tm → Tm → Prop
  | root {a b c : Tm} : Normal a → Normal b → Normal c →
      IStepAt [] (S ⬝ a ⬝ b ⬝ c) (a ⬝ c ⬝ (b ⬝ c))
  | left {p : List Bool} {l l' : Tm} (r : Tm) :
      IStepAt p l l' → IStepAt (false :: p) (l ⬝ r) (l' ⬝ r)
  | right {p : List Bool} (l : Tm) {r r' : Tm} :
      IStepAt p r r' → IStepAt (true :: p) (l ⬝ r) (l ⬝ r')

/-- Finite unrestricted reduction. -/
abbrev Red : Tm → Tm → Prop := Star Step
/-- Finite innermost reduction. -/
abbrev IRed : Tm → Tm → Prop := Star IStep

theorem IStep.step {t u : Tm} (h : IStep t u) : Step t u := by
  induction h with
  | root => exact .root _ _ _
  | left r _ ih => exact .left r ih
  | right l _ ih => exact .right l ih

theorem IRed.red {t u : Tm} (h : IRed t u) : Red t u := Star.mono (fun _ _ => IStep.step) h

theorem istep_iff_at {t u : Tm} : IStep t u ↔ ∃ p, IStepAt p t u := by
  constructor
  · intro h
    induction h with
    | root ha hb hc => exact ⟨[], .root ha hb hc⟩
    | left r _ ih => obtain ⟨p, hp⟩ := ih; exact ⟨_, .left r hp⟩
    | right l _ ih => obtain ⟨p, hp⟩ := ih; exact ⟨_, .right l hp⟩
  · rintro ⟨p, h⟩
    induction h with
    | root ha hb hc => exact .root ha hb hc
    | left r _ ih => exact .left r ih
    | right l _ ih => exact .right l ih

/-- A normal value has no redex at all. -/
theorem Normal.no_step {t : Tm} (h : Normal t) : ∀ u, ¬ Step t u := by
  induction h with
  | leaf => intro u hu; cases hu
  | one _ ih =>
    intro u hu
    cases hu with
    | left _ h => cases h
    | right _ h => exact ih _ h
  | two _ _ iha ihb =>
    intro u hu
    cases hu with
    | left _ h =>
      cases h with
      | left _ h => cases h
      | right _ h => exact iha _ h
    | right _ h => exact ihb _ h

theorem Normal.no_istep {t : Tm} (h : Normal t) (u : Tm) : ¬ IStep t u :=
  fun hu => h.no_step u hu.step

theorem Normal.red_eq {t u : Tm} (h : Normal t) (hu : Red t u) : u = t := by
  cases hu with
  | refl => rfl
  | head h' _ => exact (h.no_step _ h').elim

theorem Normal.ired_eq {t u : Tm} (h : Normal t) (hu : IRed t u) : u = t :=
  h.red_eq hu.red

/-- A nonnormal term has an innermost redex. -/
theorem exists_istep_of_not_normal : ∀ (t : Tm), ¬ Normal t → ∃ u, IStep t u
  | S, h => (h .leaf).elim
  | app l r, h => by
    by_cases hl : Normal l
    · by_cases hr : Normal r
      · cases hl with
        | leaf => exact (h (.one hr)).elim
        | one ha => exact (h (.two ha hr)).elim
        | two ha hb => exact ⟨_, .root ha hb hr⟩
      · obtain ⟨r', h'⟩ := exists_istep_of_not_normal r hr
        exact ⟨_, .right l h'⟩
    · obtain ⟨l', h'⟩ := exists_istep_of_not_normal l hl
      exact ⟨_, .left r h'⟩

theorem normal_iff_no_istep {t : Tm} : Normal t ↔ ∀ u, ¬ IStep t u :=
  ⟨fun h => h.no_istep, fun h => Classical.byContradiction fun hn =>
    let ⟨u, hu⟩ := exists_istep_of_not_normal t hn; h u hu⟩

/-! Congruence of reductions. -/

theorem Red.app {l l' r r' : Tm} (hl : Red l l') (hr : Red r r') : Red (l ⬝ r) (l' ⬝ r') :=
  (Star.map (· ⬝ r) (fun _ _ h => Step.left r h) hl).trans
    (Star.map (l' ⬝ ·) (fun _ _ h => Step.right l' h) hr)

theorem IRed.app {l l' r r' : Tm} (hl : IRed l l') (hr : IRed r r') : IRed (l ⬝ r) (l' ⬝ r') :=
  (Star.map (· ⬝ r) (fun _ _ h => IStep.left r h) hl).trans
    (Star.map (l' ⬝ ·) (fun _ _ h => IStep.right l' h) hr)

/-- The contraction increases the leaf count by `|c| − 1` (Section 8). -/
theorem Step.leaves_le {t u : Tm} (h : Step t u) : t.leaves ≤ u.leaves := by
  induction h with
  | root a b c => have := c.leaves_pos; simp [leaves]; omega
  | left r _ ih => simp [leaves]; omega
  | right l _ ih => simp [leaves]; omega

end STape
