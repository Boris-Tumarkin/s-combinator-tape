/-
Stage 3, part 5.  Lemma 3a (Section 7.2, "Decomposition at the first root step"), with the
head factorization of its proof.

A head step contracts the unique prefix `S x y z` of the application spine
`S x y z r₁ … rₖ`.  `t ⇒ u` (`Par`) contracts a finite set of disjoint redexes
simultaneously, including the empty set.
-/
import STape.Reduct
namespace STape
open Tm

/-- A head step: contract the prefix `S x y z` of the spine. -/
inductive HStep : Tm → Tm → Prop
  | root (a b c : Tm) : HStep (S ⬝ a ⬝ b ⬝ c) (a ⬝ c ⬝ (b ⬝ c))
  | left {l l' : Tm} (r : Tm) : HStep l l' → HStep (l ⬝ r) (l' ⬝ r)

/-- Head reduction. -/
abbrev HRed : Tm → Tm → Prop := Star HStep

theorem HStep.step {t u : Tm} (h : HStep t u) : Step t u := by
  induction h with
  | root a b c => exact .root a b c
  | left r _ ih => exact .left r ih

theorem HRed.red {t u : Tm} (h : HRed t u) : Red t u := Star.mono (fun _ _ => HStep.step) h

theorem HRed.left {l l' : Tm} (h : HRed l l') (r : Tm) : HRed (l ⬝ r) (l' ⬝ r) :=
  Star.map (· ⬝ r) (fun _ _ h => HStep.left r h) h

/-- A spine with fewer than three arguments has no head step: here, two arguments. -/
theorem HStep.not_pair {a b u : Tm} : ¬ HStep (S ⬝ a ⬝ b) u := by
  intro h
  cases h with
  | left _ h' =>
    cases h' with
    | left _ h'' => cases h''

/-- Head reduction is deterministic. -/
theorem HStep.det {t u u' : Tm} (h₁ : HStep t u) (h₂ : HStep t u') : u = u' := by
  induction h₁ generalizing u' with
  | root a b c =>
    cases h₂ with
    | root => rfl
    | left _ h => exact (HStep.not_pair h).elim
  | left r h ih =>
    cases h₂ with
    | root => exact (HStep.not_pair h).elim
    | left _ h' => rw [ih h']

/-- So the form at which head reduction stops is unique. -/
theorem HRed.stop_unique {t u v : Tm} (h₁ : HRed t u) (h₂ : HRed t v)
    (hu : ∀ w, ¬ HStep u w) (hv : ∀ w, ¬ HStep v w) : u = v := by
  induction h₁ with
  | refl =>
    cases h₂ with
    | refl => rfl
    | head h _ => exact (hu _ h).elim
  | head h _ ih =>
    cases h₂ with
    | refl => exact (hv _ h).elim
    | head h' hr =>
      have e := h.det h'
      subst e
      exact ih hr hu

/-- "Head reduction of `l` stops at `S a b`" determines `a` and `b`. -/
theorem HRed.pair_unique {l a b a' b' : Tm} (h₁ : HRed l (S ⬝ a ⬝ b))
    (h₂ : HRed l (S ⬝ a' ⬝ b')) : a = a' ∧ b = b' := by
  have e := h₁.stop_unique h₂ (fun _ => HStep.not_pair) (fun _ => HStep.not_pair)
  injection e with e1 e2
  injection e1 with _ e3
  exact ⟨e3, e2⟩

/-- `t ⇒ u`: contract a finite set of disjoint redexes simultaneously, including the empty
set.  (A contracted redex has no selected redex inside it.) -/
inductive Par : Tm → Tm → Prop
  | refl (t : Tm) : Par t t
  | app {l l' r r' : Tm} : Par l l' → Par r r' → Par (l ⬝ r) (l' ⬝ r')
  | root (a b c : Tm) : Par (S ⬝ a ⬝ b ⬝ c) (a ⬝ c ⬝ (b ⬝ c))

/-- A single step is a simultaneous step of size one. -/
theorem Step.par {t u : Tm} (h : Step t u) : Par t u := by
  induction h with
  | root a b c => exact .root a b c
  | left r _ ih => exact .app ih (.refl r)
  | right l _ ih => exact .app (.refl l) ih

theorem Par.red {t u : Tm} (h : Par t u) : Red t u := by
  induction h with
  | refl => exact .refl
  | app _ _ ih1 ih2 => exact Red.app ih1 ih2
  | root a b c => exact .single (.root a b c)

theorem Par.inv_S {t : Tm} (h : Par t S) : t = S := by
  cases h with
  | refl => rfl

theorem Par.inv_br {t a' : Tm} (h : Par t (S ⬝ a')) : ∃ a, t = S ⬝ a ∧ Par a a' := by
  cases h with
  | refl => exact ⟨a', rfl, .refl _⟩
  | app h1 h2 =>
    rw [h1.inv_S]
    exact ⟨_, rfl, h2⟩

/-- If `H₀ ⇒ S a′ b′`, then `H₀` head-reduces (in at most one step) to a form `S a b` with
`a ⇒ a′` and `b ⇒ b′`: the selected redexes are inside the two arguments, or `H₀` is the head
redex `S S y a′` itself. -/
theorem Par.inv_pair {t a' b' : Tm} (h : Par t (S ⬝ a' ⬝ b')) :
    ∃ a b, HRed t (S ⬝ a ⬝ b) ∧ Par a a' ∧ Par b b' := by
  cases h with
  | refl => exact ⟨a', b', .refl, .refl _, .refl _⟩
  | app h1 h2 =>
    obtain ⟨a, rfl, ha⟩ := h1.inv_br
    exact ⟨a, _, .refl, ha, h2⟩
  | root => exact ⟨_, _, .single (.root _ _ _), .refl _, .refl _⟩

/-- One head step after a simultaneous step: if `t ⇒ u` and `u` takes a head step to `u′`,
then `t` head-reduces to some `t′ ⇒ u′`.  If the head redex was selected, perform it first;
if unselected, perform the head step in both trees, copying every selected position in the
third operand twice. -/
theorem Par.hstep {t u u' : Tm} (h : Par t u) (hs : HStep u u') :
    ∃ t', HRed t t' ∧ Par t' u' := by
  induction h generalizing u' with
  | refl t => exact ⟨u', .single hs, .refl _⟩
  | root a b c => exact ⟨u', .head (.root a b c) (.single hs), .refl _⟩
  | @app l l' r r' h1 h2 ih1 _ =>
    cases hs with
    | left _ hs' =>
      obtain ⟨l₀, hl, hp⟩ := ih1 hs'
      exact ⟨l₀ ⬝ r, hl.left r, .app hp h2⟩
    | root =>
      obtain ⟨a, b, hh, ha, hb⟩ := h1.inv_pair
      exact ⟨a ⬝ r ⬝ (b ⬝ r), (hh.left r).tail (.root a b r),
        .app (.app ha h2) (.app hb h2)⟩

/-- **The claim in the proof of Lemma 3a.**  Suppose `t ⇒ u` and `u` head-reduces to `v`.
Then `t` head-reduces to some `t′` with `t′ ⇒ v`. -/
theorem Par.hred {t u v : Tm} (h : Par t u) (hs : HRed u v) : ∃ t', HRed t t' ∧ Par t' v := by
  induction hs generalizing t with
  | refl => exact ⟨t, .refl, h⟩
  | head hstep _ ih =>
    obtain ⟨t₁, h1, hp1⟩ := h.hstep hstep
    obtain ⟨t', h2, hp2⟩ := ih hp1
    exact ⟨t', h1.trans h2, hp2⟩

theorem head_factor_aux {l u : Tm} (h : Red l u) : ∀ a' b', u = S ⬝ a' ⬝ b' →
    ∃ a b, HRed l (S ⬝ a ⬝ b) ∧ Red a a' ∧ Red b b' := by
  induction h with
  | refl =>
    intro a' b' e
    subst e
    exact ⟨a', b', .refl, .refl, .refl⟩
  | head hstep _ ih =>
    intro a' b' e
    obtain ⟨a₁, b₁, hh, ha, hb⟩ := ih a' b' e
    obtain ⟨H₀, h0, hp⟩ := hstep.par.hred hh
    obtain ⟨a₀, b₀, h1, pa, pb⟩ := hp.inv_pair
    exact ⟨a₀, b₀, h0.trans h1, pa.red.trans ha, pb.red.trans hb⟩

/-- **Head factorization** (first sentence of the proof of Lemma 3a).  If `l` reduces to
`S a′ b′` by any finite path, then its deterministic head reduction reaches `S a b` with
`a →* a′` and `b →* b′`. -/
theorem head_factor {l a' b' : Tm} (h : Red l (S ⬝ a' ⬝ b')) :
    ∃ a b, HRed l (S ⬝ a ⬝ b) ∧ Red a a' ∧ Red b b' :=
  head_factor_aux h a' b' rfl

/-- **Lemma 3a.**  For any application `l r`,

    Red(l r) = { l′ r′ | l′ ∈ Red(l), r′ ∈ Red(r) } ∪ Red((a r)(b r))

where the second set is present exactly if head reduction of `l` stops at `S a b` (and then
`a`, `b` are unique, `HRed.pair_unique`). -/
theorem lemma3a (l r u : Tm) :
    Red (l ⬝ r) u ↔
      (∃ l' r', u = l' ⬝ r' ∧ Red l l' ∧ Red r r') ∨
      (∃ a b, HRed l (S ⬝ a ⬝ b) ∧ Red (a ⬝ r ⬝ (b ⬝ r)) u) := by
  constructor
  · intro h
    rcases red_app_cases h with h' | ⟨a', b', c, h1, h2, h3⟩
    · exact .inl h'
    · obtain ⟨a, b, hh, ha, hb⟩ := head_factor h1
      exact .inr ⟨a, b, hh, (Red.app (Red.app ha h2) (Red.app hb h2)).trans h3⟩
  · rintro (⟨l', r', rfl, h1, h2⟩ | ⟨a, b, hh, h3⟩)
    · exact Red.app h1 h2
    · exact ((Red.app hh.red .refl).tail (.root a b r)).trans h3

end STape
