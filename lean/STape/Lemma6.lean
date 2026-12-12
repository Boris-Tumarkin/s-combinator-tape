/-
Stage 3, part 2.  Lemma 6 (Section 7.3.1, "The two-branch check"): at a genuine seek fork
`(U·W)(C₀·W)` the logical L test cannot succeed after a contraction at the fork.
-/
import STape.Machine
namespace STape
open Tm

variable {k : Nat} {α : Type}

/-! ### Reading tests at an application -/

section holdsApp
variable {μ : Mode} {cl : α → List (Clause α)} {t l r : Tm} {p q : Ex α}

theorem holds_F_app : holds μ cl (l ⬝ r) (.F p q) = true ↔
    label (l ⬝ r) = .F ∧ holds μ cl l p = true ∧ holds μ cl r q = true := by
  rw [holds_F]
  constructor
  · rintro ⟨l', r', e, h⟩
    injection e with e1 e2
    subst e1 e2
    exact h
  · intro h; exact ⟨l, r, rfl, h⟩

theorem holds_R_app : holds μ cl (l ⬝ r) (.R p) = true ↔
    label (l ⬝ r) = .R ∧ holds μ cl r p = true := by
  rw [holds_R]
  constructor
  · rintro ⟨l', r', e, h⟩
    injection e with e1 e2
    subst e1 e2
    exact h
  · intro h; exact ⟨l, r, rfl, h⟩

theorem holds_L_app : holds μ cl (l ⬝ r) (.L p) = true ↔
    label (l ⬝ r) = .L ∧ holds μ cl l p = true := by
  rw [holds_L]
  constructor
  · rintro ⟨l', r', e, h⟩
    injection e with e1 e2
    subst e1 e2
    exact h
  · intro h; exact ⟨l, r, rfl, h⟩

theorem holds_F_label (h : holds μ cl t (.F p q) = true) : label t = .F := by
  obtain ⟨_, _, _, hl, _⟩ := holds_F.mp h; exact hl

theorem holds_R_label (h : holds μ cl t (.R p) = true) : label t = .R := by
  obtain ⟨_, _, _, hl, _⟩ := holds_R.mp h; exact hl

theorem holds_L_label (h : holds μ cl t (.L p) = true) : label t = .L := by
  obtain ⟨_, _, _, hl, _⟩ := holds_L.mp h; exact hl

end holdsApp

/-! ### The first-argument status on the library -/

theorem first_pr {a b : Tm} (ha : Normal a) (hb : Normal b) : first (S ⬝ a ⬝ b) = arity a := by
  simp [first, ha.arity_pair hb, ha.arity_br]

theorem arity_tagI : ∀ (j : Nat), arity (tagI j) = some 2
  | 0 => G_normal.arity_pair G_normal
  | j + 1 => Normal.arity_pair .leaf (tagI_normal j)

/-- The first field of a cell `Mᵢ(X)` is the bracket `[Iᵢ]`. -/
theorem first_cellM (i : Nat) {X : Tm} (hX : Normal X) : first (cellM i X) = some 1 :=
  (first_pr (.one (tagI_normal i)) (.one hX)).trans (tagI_normal i).arity_br

theorem IRp_app {l r : Tm} (h : IRp (l ⬝ r) = true) :
    (first l = some 0 ∨ first l = some 1) ∧ first r = some 2 := by
  simp only [IRp, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  exact ⟨h.1.2, h.2⟩

theorem RightFailing.not_IRp {t : Tm} (h : RightFailing t) : IRp t = false := by
  cases hI : IRp t with
  | false => rfl
  | true =>
    have := IRp_IR hI
    rw [h.not_IR] at this
    cases this

/-- **Lemma 6, second paragraph.**  No reduct of `C₀·W` passes IR+, for `W = Mᵢ(X)` and `C₀`
either `Mⱼ(V)` or `D(Mⱼ(V))`.  A wrapped cell has first function field `S`, but the first
field of its argument `W` is a bracket; after one step it is right-failing.  A bare cell
starts with the same disqualifying argument; its only first step gives `⟨Iⱼ,W⟩·⟨V,W⟩`, whose
first function field `Iⱼ` is a pair; its only next step gives a right-failing fork. -/
theorem cell_not_IRp (e : Bool) (j i : Nat) {V X x : Tm} (hV : Normal V) (hX : Normal X)
    (h : Red (wrapD e (cellM j V) ⬝ cellM i X) x) : IRp x = false := by
  have hW : Normal (cellM i X) := cellM_normal i hX
  have hM : Normal (cellM j V) := cellM_normal j hV
  have hfW : first (cellM i X) ≠ some 2 := by rw [first_cellM i hX]; simp
  cases hI : IRp x with
  | false => rfl
  | true =>
    exfalso
    cases e with
    | true =>
      rcases red_redex .leaf hM hW h with rfl | h'
      · exact hfW (IRp_app hI).2
      · have hrf : RightFailing (S ⬝ cellM i X ⬝ (cellM j V ⬝ cellM i X)) :=
          ⟨_, _, rfl, lemma1_sealed hM hW (cellM_sealed _ _) (cellM_inQ _ _)⟩
        rw [(lemma5_rf hrf h').not_IRp] at hI
        cases hI
    | false =>
      rcases red_redex (.one (tagI_normal j)) (.one hV) hW h with rfl | h'
      · exact hfW (IRp_app hI).2
      · rcases red_redex (tagI_normal j) hW (.two hV hW) h' with rfl | h''
        · have hf : first (pr (tagI j) (cellM i X)) = some 2 :=
            (first_pr (tagI_normal j) hW).trans (arity_tagI j)
          have h01 := (IRp_app hI).1
          rw [hf] at h01
          simp at h01
        · have hrf : RightFailing
              (tagI j ⬝ pr V (cellM i X) ⬝ (cellM i X ⬝ pr V (cellM i X))) :=
            ⟨_, _, rfl, lemma1_sealed hW (.two hV hW) (cellM_sealed _ _) (by simp)⟩
          rw [(lemma5_rf hrf h'').not_IRp] at hI
          cases hI

/-- The invariant of Lemma 6 after the first contraction at the seek fork: the tree is
`t₁ (y x)` where `t₁` is right-failing, `y` and `x` fail, and `x` is a reduct of `C₀·W` or is
right-failing.  (`cw` stands for `C₀·W`.) -/
def AfterFork (cw t : Tm) : Prop :=
  ∃ t₁ y x, t = t₁ ⬝ (y ⬝ x) ∧ RightFailing t₁ ∧ Fails y ∧ Fails x ∧
    (Red cw x ∨ RightFailing x)

/-- **Lemma 6, third paragraph**: the invariant is kept by every step, at any address. -/
theorem AfterFork.step {cw t t' : Tm} (h : AfterFork cw t) (hs : Step t t') :
    AfterFork cw t' := by
  obtain ⟨t₁, y, x, rfl, h1, hy, hx, hc⟩ := h
  cases hs with
  | root =>
    -- a further step at the seek fork: `t₁ = S a' b'`
    obtain ⟨l, r, e, hr⟩ := h1
    injection e with e1 e2
    subst e1 e2
    exact ⟨_, _, _, rfl, ⟨_, _, rfl, hx.app_right y⟩, hr, hx.app_right y, .inr ⟨_, _, rfl, hx⟩⟩
  | left _ h' => exact ⟨_, y, x, rfl, h1.step h', hy, hx, hc⟩
  | right _ h' =>
    cases h' with
    | root =>
      -- a step at the root of the right subtree `y x`
      exact ⟨t₁, _, _, rfl, h1, hx.app_right _, hx.app_right _, .inr ⟨_, _, rfl, hx⟩⟩
    | left _ h'' => exact ⟨t₁, _, x, rfl, h1, (lemma4_step h'').mp hy, hx, hc⟩
    | right _ h'' =>
      exact ⟨t₁, y, _, rfl, h1, hy, (lemma4_step h'').mp hx,
        hc.elim (fun h => .inl (h.tail h'')) (fun h => .inr (h.step h''))⟩

/-- **Lemma 6.**  At a genuine seek fork `(U·W)(C₀·W)`, with `U` an environment, `W = Mᵢ(X)`
and `C₀` either `Mⱼ(V)` or `D(Mⱼ(V))`: after a contraction at the fork (the left side being
then `S a b`, the right side `c`), every further reduct keeps its right subtree at label F
with its own right child failing IR+. -/
theorem lemma6 (U X V : Env k) (i : Nat) (e : Bool) (j : Nat) {a b c t : Tm}
    (hl : Red (U.tm ⬝ cellM i X.tm) (S ⬝ a ⬝ b))
    (hr : Red (wrapD e (cellM j V.tm) ⬝ cellM i X.tm) c)
    (ht : Red (a ⬝ c ⬝ (b ⬝ c)) t) :
    ∃ t₁ y x, t = t₁ ⬝ (y ⬝ x) ∧ label (y ⬝ x) = .F ∧ IRp x = false := by
  have hW := cellM_normal i X.tm_normal
  have hC : Normal (wrapD e (cellM j V.tm)) := wrapD_normal e (cellM_normal j V.tm_normal)
  -- first paragraph: if `U·W` reduces to `S a b` then `b` fails
  have hb : Fails b := U.pair_fails hW (cellM_sealed _ _) a b hl
  have hc : Fails c :=
    (lemma1_sealed hC hW (wrapD_sealed e (cellM_sealed _ _)) (cellM_inQ _ _)).red hr
  have inv : AfterFork (wrapD e (cellM j V.tm) ⬝ cellM i X.tm) t :=
    Star.preserve (P := AfterFork (wrapD e (cellM j V.tm) ⬝ cellM i X.tm))
      (fun _ _ hs h => h.step hs) ht ⟨a ⬝ c, b, c, rfl, ⟨a, c, rfl, hc⟩, hb, hc, .inl hr⟩
  obtain ⟨t₁, y, x, rfl, _, hy, hx, hcase⟩ := inv
  refine ⟨t₁, y, x, rfl, label_eq_F.mpr ⟨hy.not_normal, hx.not_normal⟩, ?_⟩
  rcases hcase with h | h
  · exact cell_not_IRp e j i V.tm_normal X.tm_normal h
  · exact h.not_IRp

/-- **Lemma 6, as a statement about the detector**: after a contraction at the seek fork, no
clause `F(·, Cellⱼ′(·))` of the guarded detector holds there.  "It cannot be read as a wrapped
cell, which starts with R, or as a bare cell, which needs IR+ on its right child." -/
theorem lemma6_test (U X V : Env k) (i : Nat) (e : Bool) (j : Nat) {a b c t : Tm}
    (hl : Red (U.tm ⬝ cellM i X.tm) (S ⬝ a ⬝ b))
    (hr : Red (wrapD e (cellM j V.tm) ⬝ cellM i X.tm) c)
    (ht : Red (a ⬝ c ⬝ (b ⬝ c)) t)
    (cl : α → List (Clause α)) (p p' : Ex α) (j' : Nat) :
    holds .guarded cl t (.F p (cellEx j' p')) = false := by
  obtain ⟨t₁, y, x, rfl, hlab, hx⟩ := lemma6 U X V i e j hl hr ht
  cases hh : holds .guarded cl (t₁ ⬝ (y ⬝ x)) (.F p (cellEx j' p')) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨_, _, h2⟩ := holds_F_app.mp hh
    simp only [cellEx, bareEx] at h2
    rcases holds_or.mp h2 with hb | hR
    · obtain ⟨_, _, h3⟩ := holds_F_app.mp hb
      rw [holds_v] at h3
      have h4 : IRp x = true := h3
      rw [hx] at h4
      cases h4
    · have := holds_R_label hR
      rw [hlab] at this
      cases this

/-- **The two-branch fork**, in both modes: if a clause `F(·, Cellⱼ′(·))` holds at a reduct
of the seek fork `(U·W)(C₀·W)`, the two children are reducts of the two calls.  In plain mode
this is the "Consequence for calls" of Lemma 0; in guarded mode it is Lemma 6. -/
theorem fork2 {μ : Mode} (U X V : Env k) (i : Nat) (e : Bool) (j : Nat) {t : Tm}
    {cl : α → List (Clause α)} {p p' : Ex α} {j' : Nat}
    (ht : Rd μ (U.tm ⬝ cellM i X.tm ⬝ (wrapD e (cellM j V.tm) ⬝ cellM i X.tm)) t)
    (hh : holds μ cl t (.F p (cellEx j' p')) = true) :
    ∃ u₁ u₂, t = u₁ ⬝ u₂ ∧ Rd μ (U.tm ⬝ cellM i X.tm) u₁ ∧
      Rd μ (wrapD e (cellM j V.tm) ⬝ cellM i X.tm) u₂ := by
  have hW : Normal (cellM i X.tm) := cellM_normal i X.tm_normal
  cases μ with
  | plain => exact ired_app_of_fails (.inl (U.fails_call hW (by simp))) ht
  | guarded =>
    rcases red_app_cases ht with h' | ⟨a, b, c, h1, h2, h3⟩
    · exact h'
    · rw [lemma6_test U X V i e j h1 h2 h3] at hh
      cases hh

end STape
