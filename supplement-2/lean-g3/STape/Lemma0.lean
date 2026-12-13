/-
Stage 1, part 2.  Lemma 0 of Proof.md (Section 2): independence of innermost steps.
-/
import STape.Basic
namespace STape
open Tm

theorem IStepAt.istep {p : List Bool} {t u : Tm} (h : IStepAt p t u) : IStep t u :=
  istep_iff_at.mpr ⟨p, h⟩

/-- A contraction at a given address has one result. -/
theorem IStepAt.det {p : List Bool} {t a a' : Tm} (h : IStepAt p t a) (h' : IStepAt p t a') :
    a = a' := by
  induction h generalizing a' with
  | root _ _ _ => cases h'; rfl
  | left r _ ih => cases h' with | left _ h2 => rw [ih h2]
  | right l _ ih => cases h' with | right _ h2 => rw [ih h2]

/-- **Lemma 0, first sentence.**  Two different enabled (innermost) redex occurrences, at
addresses `p ≠ q`, persist through one another's contractions: after contracting at `p` the
redex at `q` is still an enabled innermost redex at the same address, and conversely, and the
two orders give the same tree `c`. -/
theorem lemma0_persist {p q : List Bool} {t a b : Tm}
    (hp : IStepAt p t a) (hq : IStepAt q t b) (hne : p ≠ q) :
    ∃ c, IStepAt q a c ∧ IStepAt p b c := by
  induction hp generalizing q b with
  | root ha hb hc =>
    cases hq with
    | root => exact (hne rfl).elim
    | left _ h => exact ((Normal.two ha hb).no_istep _ h.istep).elim
    | right _ h => exact (hc.no_istep _ h.istep).elim
  | left r hl ih =>
    cases hq with
    | root ha hb hc => exact ((Normal.two ha hb).no_istep _ hl.istep).elim
    | left _ h =>
      obtain ⟨c, h1, h2⟩ := ih h (fun e => hne (by rw [e]))
      exact ⟨c ⬝ r, .left r h1, .left r h2⟩
    | right _ h => exact ⟨_, .right _ h, .left _ hl⟩
  | right l hr ih =>
    cases hq with
    | root ha hb hc => exact (hc.no_istep _ hr.istep).elim
    | left _ h => exact ⟨_, .left _ h, .right _ hr⟩
    | right _ h =>
      obtain ⟨c, h1, h2⟩ := ih h (fun e => hne (by rw [e]))
      exact ⟨l ⬝ c, .right l h1, .right l h2⟩

/-- The same statement without addresses: two innermost steps from one term either give the
same tree or can be joined by one innermost step each. -/
theorem istep_diamond {t a b : Tm} (h1 : IStep t a) (h2 : IStep t b) :
    a = b ∨ ∃ c, IStep a c ∧ IStep b c := by
  obtain ⟨p, hp⟩ := istep_iff_at.mp h1
  obtain ⟨q, hq⟩ := istep_iff_at.mp h2
  by_cases e : p = q
  · subst e; exact .inl (hp.det hq)
  · obtain ⟨c, hc1, hc2⟩ := lemma0_persist hp hq e
    exact .inr ⟨c, hc1.istep, hc2.istep⟩

/-- Innermost reduction in exactly `n` individual contractions. -/
inductive IStepN : Nat → Tm → Tm → Prop
  | zero {t : Tm} : IStepN 0 t t
  | succ {n : Nat} {t u v : Tm} : IStep t u → IStepN n u v → IStepN (n + 1) t v

theorem IStepN.ired {n : Nat} {t u : Tm} (h : IStepN n t u) : IRed t u := by
  induction h with
  | zero => exact .refl
  | succ h _ ih => exact .head h ih

theorem IRed.stepN {t u : Tm} (h : IRed t u) : ∃ n, IStepN n t u := by
  induction h with
  | refl => exact ⟨0, .zero⟩
  | head h _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .succ h hn⟩

theorem IStepN.trans {n m : Nat} {t u v : Tm} (h₁ : IStepN n t u) (h₂ : IStepN m u v) :
    IStepN (n + m) t v := by
  induction h₁ with
  | zero => simpa using h₂
  | succ h _ ih => rw [Nat.add_right_comm]; exact .succ h (ih h₂)

theorem IStepN.of_normal {n : Nat} {t u : Tm} (ht : Normal t) (h : IStepN n t u) :
    n = 0 ∧ u = t := by
  cases h with
  | zero => exact ⟨rfl, rfl⟩
  | succ h _ => exact (ht.no_istep _ h).elim

/-- **Lemma 0, second sentence.**  If a term returns (reaches a normal value `v`) in `n`
individual innermost contractions, then every innermost reduction from it of any length `m`
has `m ≤ n` and continues to the same `v` in exactly `n - m` further contractions. -/
theorem lemma0_return : ∀ (n : Nat) {t v : Tm}, IStepN n t v → Normal v →
    ∀ (m : Nat) (u : Tm), IStepN m t u → m ≤ n ∧ IStepN (n - m) u v
  | 0, t, v, h, hv, m, u, hm => by
    cases h
    obtain ⟨rfl, rfl⟩ := hm.of_normal hv
    exact ⟨Nat.le_refl _, .zero⟩
  | n + 1, t, v, h, hv, m, u, hm => by
    cases h with
    | succ hA hrest =>
      cases hm with
      | zero => exact ⟨Nat.zero_le _, .succ hA hrest⟩
      | succ hB hBu =>
        rename_i m' B
        rcases istep_diamond hA hB with e | ⟨C, hAC, hBC⟩
        · subst e
          obtain ⟨h1, h2⟩ := lemma0_return n hrest hv m' u hBu
          exact ⟨by omega, by rw [Nat.add_sub_add_right]; exact h2⟩
        · obtain ⟨h1, h2⟩ := lemma0_return n hrest hv 1 C (.succ hAC .zero)
          have hB' : IStepN n B v := by
            have := IStepN.succ hBC h2
            rwa [show n - 1 + 1 = n by omega] at this
          obtain ⟨h3, h4⟩ := lemma0_return n hB' hv m' u hBu
          exact ⟨by omega, by rw [Nat.add_sub_add_right]; exact h4⟩

/-- Lemma 0 for maximal finite reductions: a reduction that cannot be continued ends in the
same value after exactly `n` contractions. -/
theorem lemma0_maximal {n m : Nat} {t u v : Tm} (h : IStepN n t v) (hv : Normal v)
    (hm : IStepN m t u) (hmax : ∀ u', ¬ IStep u u') : m = n ∧ u = v := by
  obtain ⟨h1, h2⟩ := lemma0_return n h hv m u hm
  obtain ⟨h3, h4⟩ := h2.of_normal (normal_iff_no_istep.mpr hmax)
  exact ⟨by omega, h4.symm⟩

/-- Lemma 0 for infinite reductions: a returning term has no infinite innermost reduction, so
every maximal innermost reduction is finite. -/
theorem lemma0_no_infinite {n : Nat} {t v : Tm} (h : IStepN n t v) (hv : Normal v)
    (f : Nat → Tm) (h0 : f 0 = t) (hf : ∀ i, IStep (f i) (f (i + 1))) : False := by
  have key : ∀ k, IStepN k t (f k) := by
    intro k
    induction k with
    | zero => rw [h0]; exact .zero
    | succ k ih => exact ih.trans (.succ (hf k) .zero)
  have := (lemma0_return n h hv (n + 1) _ (key (n + 1))).1
  omega

/-- The value of a returning term is unique. -/
theorem value_unique {t v v' : Tm} (h : IRed t v) (hv : Normal v) (h' : IRed t v')
    (hv' : Normal v') : v = v' := by
  obtain ⟨n, hn⟩ := h.stepN
  obtain ⟨m, hm⟩ := h'.stepN
  exact ((lemma0_return n hn hv m v' hm).2.of_normal hv').2

/-- Any innermost reduct of a returning term still reaches the value. -/
theorem ired_to_value {t u v : Tm} (h : IRed t v) (hv : Normal v) (hu : IRed t u) : IRed u v := by
  obtain ⟨n, hn⟩ := h.stepN
  obtain ⟨m, hm⟩ := hu.stepN
  exact (lemma0_return n hn hv m u hm).2.ired

/-! The parallel tick of Section 1: contract all currently innermost redexes. -/

/-- One parallel tick (the function `tick` of star.py). -/
def tick : Tm → Tm
  | S => S
  | app l r =>
    if nf l && nf r then
      match l with
      | app (app S a) b => a ⬝ r ⬝ (b ⬝ r)
      | _ => l ⬝ r
    else tick l ⬝ tick r

/-- A parallel tick is a finite sequence of innermost contractions (it can be serialized). -/
theorem ired_tick : ∀ (t : Tm), IRed t (tick t)
  | S => .refl
  | app l r => by
    unfold tick
    split
    · next h =>
      simp only [Bool.and_eq_true] at h
      have hl := normal_iff_nf.mpr h.1
      have hr := normal_iff_nf.mpr h.2
      split
      · next a b => exact .single (.root hl.of_two.1 hl.of_two.2 hr)
      · exact .refl
    · exact IRed.app (ired_tick l) (ired_tick r)

/-- Iterated parallel ticks. -/
def ticks : Nat → Tm → Tm
  | 0, t => t
  | n + 1, t => ticks n (tick t)

theorem ired_ticks : ∀ (n : Nat) (t : Tm), IRed t (ticks n t)
  | 0, _ => .refl
  | n + 1, t => (ired_tick t).trans (ired_ticks n (tick t))

end STape
