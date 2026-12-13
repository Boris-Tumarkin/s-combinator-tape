import G3.SeedFacts

/-! An unrestricted step records its address. Erasing the address
gives exactly the existing unguarded S rule. -/
namespace G3.Encoding
open STape STape.Tm
open Orbit (Machine Config)

inductive StepAt : List Bool → Tm → Tm → Prop where
  | root (a b c : Tm) : StepAt [] (S ⬝ a ⬝ b ⬝ c) (a ⬝ c ⬝ (b ⬝ c))
  | left {p : List Bool} {l l' : Tm} (r : Tm) :
      StepAt p l l' → StepAt (false :: p) (l ⬝ r) (l' ⬝ r)
  | right {p : List Bool} (l : Tm) {r r' : Tm} :
      StepAt p r r' → StepAt (true :: p) (l ⬝ r) (l ⬝ r')

variable {t u : Tm} {p : List Bool}

theorem StepAt.step (h : StepAt p t u) : Step t u := by
  induction h with
  | root => exact .root _ _ _
  | left r _ ih => exact .left r ih
  | right l _ ih => exact .right l ih

theorem step_iff : Step t u ↔ ∃ p, StepAt p t u := by
  constructor
  · intro h
    induction h with
    | root => exact ⟨_,.root _ _ _⟩
    | left r _ ih =>
      obtain ⟨_,h⟩ := ih
      exact ⟨_,.left r h⟩
    | right l _ ih =>
      obtain ⟨_,h⟩ := ih
      exact ⟨_,.right l h⟩
  · rintro ⟨_,e⟩
    exact e.step

private theorem only_root {v : Tm} (h : IStepAt [] t v) :
    StepAt p t u ↔ p = [] ∧ u = v := by
  cases h with
  | root a b c =>
    constructor
    · intro k
      cases k with
      | root => exact ⟨rfl,rfl⟩
      | left _ e => exact ((Normal.two a b).no_step _ e.step).elim
      | right _ e => exact (c.no_step _ e.step).elim
    · rintro ⟨rfl,rfl⟩
      exact .root _ _ _

variable {m n : Nat} {M : Machine m n} {x : Config m n}

/-- The root is the only redex even if contractions below other
redexes are permitted. -/
theorem seed_redex_iff :
    StepAt p (seed M x) u ↔ p = [] ∧ u = firstTick M x :=
  only_root (seed_root M x)

theorem seed_step_iff : Step (seed M x) u ↔ u = firstTick M x := by
  simp only [step_iff,seed_redex_iff,exists_eq_left]

end G3.Encoding
