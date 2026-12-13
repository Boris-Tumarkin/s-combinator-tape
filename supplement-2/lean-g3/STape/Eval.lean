/-
Stage 1, part 3.  "Returns" and "fails" (Section 2), the finite return derivation
("Consequence for calls"), Lemma 4 and Lemma 5 (Section 7.3).
-/
import STape.Lemma0
namespace STape
open Tm

/-- A term **returns** if some finite innermost reduction takes it to a normal value. -/
def Returns (t : Tm) : Prop := ∃ v, IRed t v ∧ Normal v

/-- Otherwise it **fails**. -/
def Fails (t : Tm) : Prop := ¬ Returns t

/-- The finite return derivation of a call `f·z` of values: `Apply f z v` says that the
application of the value `f` to the value `z` returns `v`. -/
inductive Apply : Tm → Tm → Tm → Prop
  | zero {z : Tm} : Apply S z (S ⬝ z)
  | one {a z : Tm} : Apply (S ⬝ a) z (S ⬝ a ⬝ z)
  | two {a b z x y v : Tm} : Apply a z x → Apply b z y → Apply x y v → Apply (S ⬝ a ⬝ b) z v

/-- The partial innermost value of a term, as a derivation: both children return and the call
of their values returns. -/
inductive Eval : Tm → Tm → Prop
  | leaf : Eval S S
  | app {l r f z v : Tm} : Eval l f → Eval r z → Apply f z v → Eval (l ⬝ r) v

theorem Apply.det {f z v v' : Tm} (h : Apply f z v) (h' : Apply f z v') : v = v' := by
  induction h generalizing v' with
  | zero => cases h'; rfl
  | one => cases h'; rfl
  | two _ _ _ ih1 ih2 ih3 =>
    cases h' with
    | two h1 h2 h3 =>
      have e1 := ih1 h1
      have e2 := ih2 h2
      subst e1 e2
      exact ih3 h3

theorem Eval.det {t v v' : Tm} (h : Eval t v) (h' : Eval t v') : v = v' := by
  induction h generalizing v' with
  | leaf => cases h'; rfl
  | app _ _ ha ih1 ih2 =>
    cases h' with
    | app h1 h2 h3 =>
      have e1 := ih1 h1
      have e2 := ih2 h2
      subst e1 e2
      exact ha.det h3

/-- A returning call of values reduces innermost to a normal value. -/
theorem Apply.sound {f z v : Tm} (h : Apply f z v) (hf : Normal f) (hz : Normal z) :
    Normal v ∧ IRed (f ⬝ z) v := by
  induction h with
  | zero => exact ⟨.one hz, .refl⟩
  | one => exact ⟨.two hf.of_one hz, .refl⟩
  | two _ _ _ ih1 ih2 ih3 =>
    obtain ⟨ha, hb⟩ := hf.of_two
    obtain ⟨nx, rx⟩ := ih1 ha hz
    obtain ⟨ny, ry⟩ := ih2 hb hz
    obtain ⟨nv, rv⟩ := ih3 nx ny
    exact ⟨nv, .head (.root ha hb hz) ((IRed.app rx ry).trans rv)⟩

theorem Eval.sound {t v : Tm} (h : Eval t v) : Normal v ∧ IRed t v := by
  induction h with
  | leaf => exact ⟨.leaf, .refl⟩
  | app _ _ ha ih1 ih2 =>
    obtain ⟨nf, rf⟩ := ih1
    obtain ⟨nz, rz⟩ := ih2
    obtain ⟨nv, rv⟩ := ha.sound nf nz
    exact ⟨nv, (IRed.app rf rz).trans rv⟩

/-- A normal value evaluates to itself. -/
theorem Normal.eval {v : Tm} (h : Normal v) : Eval v v := by
  induction h with
  | leaf => exact .leaf
  | one _ ih => exact .app .leaf ih .zero
  | two _ _ iha ihb => exact .app (.app .leaf iha .zero) ihb .one

theorem Eval.of_normal {t v : Tm} (ht : Normal t) (h : Eval t v) : v = t := h.det ht.eval

/-- For values, the call `f·z` evaluates exactly when `Apply` holds. -/
theorem eval_app_iff {f z v : Tm} (hf : Normal f) (hz : Normal z) :
    Eval (f ⬝ z) v ↔ Apply f z v := by
  constructor
  · intro h
    cases h with
    | app h1 h2 h3 =>
      have e1 := h1.of_normal hf
      have e2 := h2.of_normal hz
      subst e1 e2
      exact h3
  · intro h
    exact .app hf.eval hz.eval h

/-- One unrestricted step does not change the partial value (the core of Lemma 4). -/
theorem Step.eval_iff {t t' : Tm} (h : Step t t') (v : Tm) : Eval t v ↔ Eval t' v := by
  induction h generalizing v with
  | root a b c =>
    constructor
    · intro h
      cases h with
      | app hab hc hap =>
        cases hab with
        | app hSa hb hap2 =>
          cases hSa with
          | app hS ha hap3 =>
            cases hS
            cases hap3
            cases hap2
            cases hap with
            | two h1 h2 h3 => exact .app (.app ha hc h1) (.app hb hc h2) h3
    · intro h
      cases h with
      | app hac hbc hap =>
        cases hac with
        | app ha hc h1 =>
          cases hbc with
          | app hb hc' h2 =>
            have e := hc.det hc'
            subst e
            exact .app (.app (.app .leaf ha .zero) hb .one) hc (.two h1 h2 hap)
  | left r _ ih =>
    constructor
    · intro h
      cases h with
      | app h1 h2 h3 => exact .app ((ih _).mp h1) h2 h3
    · intro h
      cases h with
      | app h1 h2 h3 => exact .app ((ih _).mpr h1) h2 h3
  | right l _ ih =>
    constructor
    · intro h
      cases h with
      | app h1 h2 h3 => exact .app h1 ((ih _).mp h2) h3
    · intro h
      cases h with
      | app h1 h2 h3 => exact .app h1 ((ih _).mpr h2) h3

theorem Red.eval_iff {t t' : Tm} (h : Red t t') (v : Tm) : Eval t v ↔ Eval t' v := by
  induction h with
  | refl => exact Iff.rfl
  | head h _ ih => exact (h.eval_iff v).trans ih

/-- A term returns exactly when it has a finite return derivation ("Consequence for calls" of
Lemma 0), and then the derivation computes its value. -/
theorem eval_iff {t v : Tm} : Eval t v ↔ IRed t v ∧ Normal v :=
  ⟨fun h => ⟨h.sound.2, h.sound.1⟩, fun ⟨h, hv⟩ => (h.red.eval_iff v).mpr hv.eval⟩

theorem returns_iff_eval {t : Tm} : Returns t ↔ ∃ v, Eval t v :=
  ⟨fun ⟨v, h, hv⟩ => ⟨v, eval_iff.mpr ⟨h, hv⟩⟩, fun ⟨v, h⟩ => ⟨v, eval_iff.mp h⟩⟩

theorem Normal.returns {t : Tm} (h : Normal t) : Returns t := ⟨t, .refl, h⟩

theorem Fails.not_normal {t : Tm} (h : Fails t) : ¬ Normal t := fun hn => h hn.returns

/-- A failed term remains nonnormal after every finite innermost prefix (Section 2), and in
fact every innermost reduct of it fails. -/
theorem Fails.ired {t u : Tm} (h : Fails t) (hu : IRed t u) : Fails u :=
  fun ⟨v, huv, hv⟩ => h ⟨v, hu.trans huv, hv⟩

/-- **Lemma 4, first sentence.**  Failure is invariant in both directions under an arbitrary
S step. -/
theorem lemma4_step {t t' : Tm} (h : Step t t') : Fails t ↔ Fails t' := by
  unfold Fails
  rw [returns_iff_eval, returns_iff_eval]
  exact not_congr ⟨fun ⟨v, hv⟩ => ⟨v, (h.eval_iff v).mp hv⟩, fun ⟨v, hv⟩ => ⟨v, (h.eval_iff v).mpr hv⟩⟩

/-- Lemma 4 for finite unrestricted reductions. -/
theorem lemma4 {t t' : Tm} (h : Red t t') : Fails t ↔ Fails t' := by
  induction h with
  | refl => exact Iff.rfl
  | head h _ ih => exact (lemma4_step h).trans ih

theorem Fails.red {t u : Tm} (h : Fails t) (hu : Red t u) : Fails u := (lemma4 hu).mp h

/-- Application is strict: if either child fails, the application fails. -/
theorem Fails.app_left {l : Tm} (h : Fails l) (r : Tm) : Fails (l ⬝ r) := by
  intro hr
  obtain ⟨v, hv⟩ := returns_iff_eval.mp hr
  cases hv with
  | app h1 _ _ => exact h (returns_iff_eval.mpr ⟨_, h1⟩)

theorem Fails.app_right (l : Tm) {r : Tm} (h : Fails r) : Fails (l ⬝ r) := by
  intro hr
  obtain ⟨v, hv⟩ := returns_iff_eval.mp hr
  cases hv with
  | app _ h2 _ => exact h (returns_iff_eval.mpr ⟨_, h2⟩)

/-- `s` is a subterm of `t` (at any depth, possibly `t` itself). -/
inductive Subterm : Tm → Tm → Prop
  | refl {t : Tm} : Subterm t t
  | left {s l : Tm} (r : Tm) : Subterm s l → Subterm s (l ⬝ r)
  | right {s r : Tm} (l : Tm) : Subterm s r → Subterm s (l ⬝ r)

/-- **Lemma 4, second sentence.**  Every term containing a failed subterm fails. -/
theorem lemma4_subterm {s t : Tm} (h : Subterm s t) (hs : Fails s) : Fails t := by
  induction h with
  | refl => exact hs
  | left r _ ih => exact ih.app_left r
  | right l _ ih => exact ih.app_right l

/-- For values, the call fails exactly when there is no return derivation. -/
theorem fails_app_iff {f z : Tm} (hf : Normal f) (hz : Normal z) :
    Fails (f ⬝ z) ↔ ∀ v, ¬ Apply f z v := by
  unfold Fails
  rw [returns_iff_eval]
  constructor
  · intro h v hv; exact h ⟨v, (eval_app_iff hf hz).mpr hv⟩
  · rintro h ⟨v, hv⟩; exact h v ((eval_app_iff hf hz).mp hv)

/-! ### Lemma 5 -/

/-- An application is **right-failing** if its immediate right child fails. -/
def RightFailing (t : Tm) : Prop := ∃ l r, t = l ⬝ r ∧ Fails r

/-- Both children of an application are right-failing (the state after a root contraction of a
right-failing application). -/
def BothRF (t : Tm) : Prop := ∃ l r, t = l ⬝ r ∧ RightFailing l ∧ RightFailing r

theorem RightFailing.fails {t : Tm} (h : RightFailing t) : Fails t := by
  obtain ⟨l, r, rfl, hr⟩ := h
  exact hr.app_right l

theorem BothRF.rf {t : Tm} (h : BothRF t) : RightFailing t := by
  obtain ⟨l, r, rfl, _, hr⟩ := h
  exact ⟨l, r, rfl, hr.fails⟩

/-- Contracting the root of a right-failing application makes both children right-failing. -/
theorem RightFailing.root {a b c : Tm} (h : RightFailing (S ⬝ a ⬝ b ⬝ c)) :
    BothRF (a ⬝ c ⬝ (b ⬝ c)) := by
  obtain ⟨l, r, e, hr⟩ := h
  injection e with e1 e2
  subst e2
  exact ⟨_, _, rfl, ⟨_, _, rfl, hr⟩, ⟨_, _, rfl, hr⟩⟩

/-- **Lemma 5, first sentence.**  A right-failing application stays right-failing after an
arbitrary step. -/
theorem RightFailing.step {t t' : Tm} (h : RightFailing t) (hs : Step t t') :
    RightFailing t' := by
  obtain ⟨l, r, rfl, hr⟩ := h
  cases hs with
  | root a b c => exact (RightFailing.root ⟨_, _, rfl, hr⟩).rf
  | left _ _ => exact ⟨_, _, rfl, hr⟩
  | right _ h' => exact ⟨_, _, rfl, (lemma4_step h').mp hr⟩

theorem lemma5_rf {t t' : Tm} (h : RightFailing t) (hs : Red t t') : RightFailing t' :=
  Star.preserve (P := RightFailing) (fun _ _ hs h => RightFailing.step h hs) hs h

theorem BothRF.step {t t' : Tm} (h : BothRF t) (hs : Step t t') : BothRF t' := by
  obtain ⟨l, r, rfl, hl, hr⟩ := h
  cases hs with
  | root a b c => exact RightFailing.root ⟨_, _, rfl, hr.fails⟩
  | left _ h' => exact ⟨_, _, rfl, hl.step h', hr⟩
  | right _ h' => exact ⟨_, _, rfl, hl, hr.step h'⟩

/-- **Lemma 5, second sentence.**  If the root of a right-failing application is contracted,
both resulting children are right-failing, and this remains so at that position through any
further reductions within the subtree (including further contractions at its root). -/
theorem lemma5_root {a b c t' : Tm} (h : RightFailing (S ⬝ a ⬝ b ⬝ c))
    (hs : Red (a ⬝ c ⬝ (b ⬝ c)) t') : BothRF t' :=
  Star.preserve (P := BothRF) (fun _ _ hs h => BothRF.step h hs) hs h.root

theorem lemma5_both {t t' : Tm} (h : BothRF t) (hs : Red t t') : BothRF t' :=
  Star.preserve (P := BothRF) (fun _ _ hs h => BothRF.step h hs) hs h

/-- "In particular neither child can ever again be an innermost redex": a right-failing term
is not a redex with normal operands. -/
theorem RightFailing.not_innermost {t : Tm} (h : RightFailing t) :
    ¬ ∃ a b c, t = S ⬝ a ⬝ b ⬝ c ∧ Normal a ∧ Normal b ∧ Normal c := by
  rintro ⟨a, b, c, rfl, _, _, hc⟩
  obtain ⟨l, r, e, hr⟩ := h
  injection e with e1 e2
  subst e2
  exact hr.not_normal hc

end STape
