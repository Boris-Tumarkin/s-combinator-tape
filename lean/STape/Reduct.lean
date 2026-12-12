/-
Reducts of an application, in two modes: innermost reduction (for the plain detector H,
Lemma 2 / 2a and Section 5) and unrestricted reduction (for the guarded detector H⁺,
Section 7).  The generic lemmas here are the "Consequence for calls" of Lemma 0 and the
case split at the first root contraction used throughout Section 7.
-/
import STape.Status
namespace STape
open Tm

/-- The two settings of the paper. -/
inductive Mode where
  | plain    -- innermost reduction, detector H (u = v = ⊤)
  | guarded  -- unrestricted reduction, detector H⁺ (u = IR, v = IR+)
  deriving DecidableEq, Repr

/-- Reducts in the given mode. -/
def Rd : Mode → Tm → Tm → Prop
  | .plain => IRed
  | .guarded => Red

/-- The predicate `u` of Section 5: ⊤ for H, IR for H⁺. -/
def uf : Mode → Tm → Bool
  | .plain, _ => true
  | .guarded, t => IR t

/-- The predicate `v` of Section 5: ⊤ for H, IR+ for H⁺. -/
def vf : Mode → Tm → Bool
  | .plain, _ => true
  | .guarded, t => IRp t

theorem vf_uf {μ : Mode} {t : Tm} (h : vf μ t = true) : uf μ t = true := by
  cases μ
  · rfl
  · exact IRp_IR h

namespace Rd
variable {μ : Mode} {t u a b c l l' r r' : Tm}

theorem red (h : Rd μ t u) : Red t u := by
  cases μ
  · exact IRed.red h
  · exact h

theorem refl (μ : Mode) (t : Tm) : Rd μ t t := by cases μ <;> exact Star.refl

theorem trans (h₁ : Rd μ a b) (h₂ : Rd μ b c) : Rd μ a c := by
  cases μ <;> exact Star.trans h₁ h₂

theorem app (hl : Rd μ l l') (hr : Rd μ r r') : Rd μ (l ⬝ r) (l' ⬝ r') := by
  cases μ
  · exact IRed.app hl hr
  · exact Red.app hl hr

theorem of_ired (h : IRed t u) : Rd μ t u := by
  cases μ
  · exact h
  · exact h.red

theorem fails (hf : Fails t) (h : Rd μ t u) : Fails u := hf.red h.red

theorem normal_eq (hn : Normal t) (h : Rd μ t u) : u = t := hn.red_eq h.red

end Rd

/-! ### A redex with normal operands -/

theorem red_redex {a b z u : Tm} (ha : Normal a) (hb : Normal b) (hz : Normal z)
    (h : Red (S ⬝ a ⬝ b ⬝ z) u) : u = S ⬝ a ⬝ b ⬝ z ∨ Red (a ⬝ z ⬝ (b ⬝ z)) u := by
  cases h with
  | refl => exact .inl rfl
  | head hs hrest =>
    cases hs with
    | root => exact .inr hrest
    | left _ h' => exact ((Normal.two ha hb).no_step _ h').elim
    | right _ h' => exact (hz.no_step _ h').elim

theorem ired_redex {a b z u : Tm} (ha : Normal a) (hb : Normal b) (hz : Normal z)
    (h : IRed (S ⬝ a ⬝ b ⬝ z) u) : u = S ⬝ a ⬝ b ⬝ z ∨ IRed (a ⬝ z ⬝ (b ⬝ z)) u := by
  cases h with
  | refl => exact .inl rfl
  | head hs hrest =>
    cases hs with
    | root => exact .inr hrest
    | left _ h' => exact ((Normal.two ha hb).no_istep _ h').elim
    | right _ h' => exact (hz.no_istep _ h').elim

/-- A redex on normal operands has no proper steps before its contraction: its reducts are
itself and the reducts of its contractum. -/
theorem rd_redex {μ : Mode} {a b z u : Tm} (ha : Normal a) (hb : Normal b) (hz : Normal z)
    (h : Rd μ (S ⬝ a ⬝ b ⬝ z) u) : u = S ⬝ a ⬝ b ⬝ z ∨ Rd μ (a ⬝ z ⬝ (b ⬝ z)) u := by
  cases μ
  · exact ired_redex ha hb hz h
  · exact red_redex ha hb hz h

/-- The forced contraction itself. -/
theorem rd_contract (μ : Mode) {a b z : Tm} (ha : Normal a) (hb : Normal b) (hz : Normal z) :
    Rd μ (S ⬝ a ⬝ b ⬝ z) (a ⬝ z ⬝ (b ⬝ z)) :=
  Rd.of_ired (.single (.root ha hb hz))

/-! ### Reducts of an application: the split at the first root contraction -/

/-- Unrestricted reduction of `l r`: either no contraction at the root, and the result is a
pair of independent reducts, or there is a first root contraction, of `S a b c` with `S a b`
a reduct of `l` and `c` a reduct of `r`. -/
theorem red_app_cases {l r u : Tm} (h : Red (l ⬝ r) u) :
    (∃ u₁ u₂, u = u₁ ⬝ u₂ ∧ Red l u₁ ∧ Red r u₂) ∨
    (∃ a b c, Red l (S ⬝ a ⬝ b) ∧ Red r c ∧ Red (a ⬝ c ⬝ (b ⬝ c)) u) := by
  refine Star.tail_induction (motive := fun u =>
    (∃ u₁ u₂, u = u₁ ⬝ u₂ ∧ Red l u₁ ∧ Red r u₂) ∨
    (∃ a b c, Red l (S ⬝ a ⬝ b) ∧ Red r c ∧ Red (a ⬝ c ⬝ (b ⬝ c)) u)) ?_ ?_ h
  · exact .inl ⟨l, r, rfl, .refl, .refl⟩
  · intro x y _ hxy ih
    rcases ih with ⟨u₁, u₂, rfl, h1, h2⟩ | ⟨a, b, c, h1, h2, h3⟩
    · cases hxy with
      | root => exact .inr ⟨_, _, _, h1, h2, .refl⟩
      | left _ h' => exact .inl ⟨_, _, rfl, h1.tail h', h2⟩
      | right _ h' => exact .inl ⟨_, _, rfl, h1, h2.tail h'⟩
    · exact .inr ⟨a, b, c, h1, h2, h3.tail hxy⟩

/-- Innermost reduction of `l r` ("Consequence for calls" of Lemma 0): before the first root
contraction all steps project to independent innermost prefixes in `l` and `r`; a root
contraction needs both children to have returned, to a pair `S a b` and a value `c`. -/
theorem ired_app_cases {l r u : Tm} (h : IRed (l ⬝ r) u) :
    (∃ u₁ u₂, u = u₁ ⬝ u₂ ∧ IRed l u₁ ∧ IRed r u₂) ∨
    (∃ a b c, IRed l (S ⬝ a ⬝ b) ∧ IRed r c ∧ Normal a ∧ Normal b ∧ Normal c ∧
      IRed (a ⬝ c ⬝ (b ⬝ c)) u) := by
  refine Star.tail_induction (motive := fun u =>
    (∃ u₁ u₂, u = u₁ ⬝ u₂ ∧ IRed l u₁ ∧ IRed r u₂) ∨
    (∃ a b c, IRed l (S ⬝ a ⬝ b) ∧ IRed r c ∧ Normal a ∧ Normal b ∧ Normal c ∧
      IRed (a ⬝ c ⬝ (b ⬝ c)) u)) ?_ ?_ h
  · exact .inl ⟨l, r, rfl, .refl, .refl⟩
  · intro x y _ hxy ih
    rcases ih with ⟨u₁, u₂, rfl, h1, h2⟩ | ⟨a, b, c, h1, h2, ha, hb, hc, h3⟩
    · cases hxy with
      | root ha hb hc => exact .inr ⟨_, _, _, h1, h2, ha, hb, hc, .refl⟩
      | left _ h' => exact .inl ⟨_, _, rfl, h1.tail h', h2⟩
      | right _ h' => exact .inl ⟨_, _, rfl, h1, h2.tail h'⟩
    · exact .inr ⟨a, b, c, h1, h2, ha, hb, hc, h3.tail hxy⟩

/-- If either child fails, no root contraction is ever possible under innermost reduction. -/
theorem ired_app_of_fails {l r u : Tm} (hf : Fails l ∨ Fails r) (h : IRed (l ⬝ r) u) :
    ∃ u₁ u₂, u = u₁ ⬝ u₂ ∧ IRed l u₁ ∧ IRed r u₂ := by
  rcases ired_app_cases h with h' | ⟨a, b, c, h1, h2, ha, hb, hc, _⟩
  · exact h'
  · rcases hf with hf | hf
    · exact ((hf.ired h1).not_normal (.two ha hb)).elim
    · exact ((hf.ired h2).not_normal hc).elim

/-- An application with a failed right child, in either mode: the result is a pair of
independent reducts, or (unrestricted mode only) the root was contracted and then both
children are right-failing for ever (Lemma 5). -/
theorem rd_fork {μ : Mode} {l r u : Tm} (hr : Fails r) (h : Rd μ (l ⬝ r) u) :
    (∃ u₁ u₂, u = u₁ ⬝ u₂ ∧ Rd μ l u₁ ∧ Rd μ r u₂) ∨ (μ = .guarded ∧ BothRF u) := by
  cases μ with
  | plain => exact .inl (ired_app_of_fails (.inr hr) h)
  | guarded =>
    rcases red_app_cases h with h' | ⟨a, b, c, _, h2, h3⟩
    · exact .inl h'
    · exact .inr ⟨rfl, lemma5_root ⟨_, _, rfl, hr.red h2⟩ h3⟩

/-- **Fork position** (one tested branch).  Both children fail.  Every reduct is an
application with label F.  If the guard `u` holds on at least one child (always, in plain
mode), the two children are reducts of the two calls. -/
theorem pos_fork {μ : Mode} {l r u : Tm} (hl : Fails l) (hr : Fails r) (h : Rd μ (l ⬝ r) u) :
    ∃ u₁ u₂, u = u₁ ⬝ u₂ ∧ label u = .F ∧
      (uf μ u₁ = true ∨ uf μ u₂ = true → Rd μ l u₁ ∧ Rd μ r u₂) := by
  rcases rd_fork hr h with ⟨u₁, u₂, rfl, h1, h2⟩ | ⟨rfl, hb⟩
  · exact ⟨u₁, u₂, rfl, label_eq_F.mpr ⟨(h1.fails hl).not_normal, (h2.fails hr).not_normal⟩,
      fun _ => ⟨h1, h2⟩⟩
  · have hlab := hb.label
    obtain ⟨u₁, u₂, rfl, h1, h2⟩ := hb
    refine ⟨u₁, u₂, rfl, hlab, fun hg => ?_⟩
    simp [uf, h1.not_IR, h2.not_IR] at hg

/-- **Redex then fork** (the stage pattern `– › F`). -/
theorem pos_redex_fork {μ : Mode} {a b z u : Tm} (ha : Normal a) (hb : Normal b)
    (hz : Normal z) (hl : Fails (a ⬝ z)) (hr : Fails (b ⬝ z)) (h : Rd μ (S ⬝ a ⬝ b ⬝ z) u) :
    u = S ⬝ a ⬝ b ⬝ z ∨
    ∃ u₁ u₂, u = u₁ ⬝ u₂ ∧ label u = .F ∧
      (uf μ u₁ = true ∨ uf μ u₂ = true → Rd μ (a ⬝ z) u₁ ∧ Rd μ (b ⬝ z) u₂) := by
  rcases rd_redex ha hb hz h with e | h'
  · exact .inl e
  · exact .inr (pos_fork hl hr h')

/-- **Fixed R**: a bracket `[z]` applied to anything.  The root can never contract (the spine
cannot supply a third operand); only the right child develops. -/
theorem pos_R_br {μ : Mode} {z r u : Tm} (hz : Normal z) (h : Rd μ (S ⬝ z ⬝ r) u) :
    ∃ u₂, u = S ⬝ z ⬝ u₂ ∧ Rd μ r u₂ := by
  have hn : Normal (S ⬝ z) := .one hz
  cases μ with
  | plain =>
    rcases ired_app_cases h with ⟨u₁, u₂, rfl, h1, h2⟩ | ⟨a, b, c, h1, _⟩
    · rw [hn.ired_eq h1]; exact ⟨u₂, rfl, h2⟩
    · have := hn.ired_eq h1; injection this with e1 _; cases e1
  | guarded =>
    rcases red_app_cases h with ⟨u₁, u₂, rfl, h1, h2⟩ | ⟨a, b, c, h1, _⟩
    · rw [hn.red_eq h1]; exact ⟨u₂, rfl, h2⟩
    · have := hn.red_eq h1; injection this with e1 _; cases e1

/-- **The stage pattern `– › R`** for `D(f)·z = S S f z → [z](f·z)`. -/
theorem pos_D {μ : Mode} {f z u : Tm} (hf : Normal f) (hz : Normal z) (h : Rd μ (D f ⬝ z) u) :
    u = D f ⬝ z ∨ ∃ u₂, u = S ⬝ z ⬝ u₂ ∧ Rd μ (f ⬝ z) u₂ := by
  rcases rd_redex .leaf hf hz h with e | h'
  · exact .inl e
  · exact .inr (pos_R_br hz h')

/-- **The stage pattern `– › – › R`** for
`G·z → D(z)·D(z) → [D(z)](z·D(z))`. -/
theorem pos_G {μ : Mode} {z u : Tm} (hz : Normal z) (h : Rd μ (G ⬝ z) u) :
    u = G ⬝ z ∨ u = D z ⬝ D z ∨ ∃ u₂, u = S ⬝ D z ⬝ u₂ ∧ Rd μ (z ⬝ D z) u₂ := by
  rcases rd_redex (.one .leaf) (.one .leaf) hz h with e | h'
  · exact .inl e
  · rcases pos_D hz (.two .leaf hz) h' with e | h''
    · exact .inr (.inl e)
    · exact .inr (.inr h'')

/-- **Normal left child, failed right child** (the `R` of row 4): the label is R exactly
when the root was not contracted, and then the right child is a reduct of the call.  In
unrestricted mode the left pair can consume the failed right child, and then the label is F
for ever. -/
theorem pos_R_normal {μ : Mode} {v r u : Tm} (hv : Normal v) (hr : Fails r)
    (h : Rd μ (v ⬝ r) u) :
    (∃ u₂, u = v ⬝ u₂ ∧ Rd μ r u₂ ∧ label u = .R) ∨ (μ = .guarded ∧ BothRF u) := by
  rcases rd_fork hr h with ⟨u₁, u₂, rfl, h1, h2⟩ | h'
  · have e := Rd.normal_eq hv h1
    subst e
    exact .inl ⟨u₂, rfl, h2, label_eq_R.mpr ⟨hv, (h2.fails hr).not_normal⟩⟩
  · exact .inr h'

/-- **Failed left child, normal right child** (the `L` of row 5).  `hpair` is the fact used
in Section 7.4: if the left call ever reduces to a pair `S a b`, then `b` fails.  Then the
label is L exactly when the root was not contracted; after a root contraction the right
child fails for ever. -/
theorem pos_L {μ : Mode} {l c u : Tm} (hl : Fails l) (hc : Normal c)
    (hpair : ∀ a b, Red l (S ⬝ a ⬝ b) → Fails b) (h : Rd μ (l ⬝ c) u) :
    (∃ u₁, u = u₁ ⬝ c ∧ Rd μ l u₁ ∧ label u = .L) ∨ (μ = .guarded ∧ RightFailing u) := by
  cases μ with
  | plain =>
    obtain ⟨u₁, u₂, rfl, h1, h2⟩ := ired_app_of_fails (.inl hl) h
    have e := hc.ired_eq h2
    subst e
    exact .inl ⟨u₁, rfl, h1, label_eq_L.mpr ⟨(hl.ired h1).not_normal, hc⟩⟩
  | guarded =>
    rcases red_app_cases h with ⟨u₁, u₂, rfl, h1, h2⟩ | ⟨a, b, c', h1, h2, h3⟩
    · have e := hc.red_eq h2
      subst e
      exact .inl ⟨u₁, rfl, h1, label_eq_L.mpr ⟨(hl.red h1).not_normal, hc⟩⟩
    · exact .inr ⟨rfl, lemma5_rf ⟨_, _, rfl, (hpair a b h1).app_left c'⟩ h3⟩

theorem RightFailing.label_ne_L {u : Tm} (h : RightFailing u) : label u ≠ .L := by
  obtain ⟨l, r, rfl, hr⟩ := h
  intro e
  exact hr.not_normal (label_eq_L.mp e).2

end STape
