/-
Stage 2, part 2.  The stage histories of the reader positions: Lemma 2a (Section 3) and,
in unrestricted mode, the table of Section 7.4.

Every row is one theorem, stated for both modes at once (`μ : Mode`):

* `μ = .plain`:   `Rd μ = IRed` (innermost reducts) and `uf μ _ = true`.  The theorem is the
  row of Lemma 2a: the listed stages, their labels, and at the last stage the selected child
  (both children at a fork) is a reduct of the indicated call.
* `μ = .guarded`: `Rd μ = Red` (arbitrary reducts) and `uf μ = IR`.  The theorem is the row of
  the table in Section 7.4: after the forced stages the root can be contracted once more
  ("split"); then both children are right-failing for ever, so no child passes IR.

The last stage is always described as "a reduct of the explicit term at which that stage
starts", so its label persists by construction.
-/
import STape.Reduct
namespace STape
open Tm

variable {μ : Mode} {u : Tm}

/-- The last stage of a fork position with the two calls `l`, `r`: the label is F for ever,
and if at least one child passes `u` (void in plain mode) the children are reducts of the
calls. -/
def ForkStage (μ : Mode) (l r u : Tm) : Prop :=
  Rd μ (l ⬝ r) u ∧ ∃ u₁ u₂, u = u₁ ⬝ u₂ ∧ label u = .F ∧
    (uf μ u₁ = true ∨ uf μ u₂ = true → Rd μ l u₁ ∧ Rd μ r u₂)

/-- The last stage of a fixed-R position `[z] r`: the label is R for ever and the right child
is a reduct of the call `r`. -/
def RStage (μ : Mode) (z r u : Tm) : Prop :=
  Rd μ (S ⬝ z ⬝ r) u ∧ ∃ u₂, u = S ⬝ z ⬝ u₂ ∧ label u = .R ∧ Rd μ r u₂

theorem fails_G {z : Tm} (hz : Normal z) (hs : isSealed z = true) : Fails (G ⬝ z) :=
  lemma1_bad G_normal hz G_bad hs

/-- Stage pattern `– › F`: a pair of two functions which both fail on `z`
(Lemma 2, part 1). -/
theorem row_fork {a b z : Tm} (ha : Normal a) (hb : Normal b) (hz : Normal z)
    (hl : Fails (a ⬝ z)) (hr : Fails (b ⬝ z)) (h : Rd μ (S ⬝ a ⬝ b ⬝ z) u) :
    (u = S ⬝ a ⬝ b ⬝ z ∧ label u = .dash) ∨ ForkStage μ (a ⬝ z) (b ⬝ z) u := by
  rcases rd_redex ha hb hz h with e | h'
  · exact .inl ⟨e, e ▸ label_redex ha hb hz⟩
  · exact .inr ⟨h', pos_fork hl hr h'⟩

/-- Stage pattern `– › R`: `D(f)·z → [z](f·z)` when `f` fails on `z` (Lemma 2, part 2). -/
theorem row_D {f z : Tm} (hf : Normal f) (hz : Normal z) (hfail : Fails (f ⬝ z))
    (h : Rd μ (D f ⬝ z) u) :
    (u = D f ⬝ z ∧ label u = .dash) ∨ RStage μ z (f ⬝ z) u := by
  rcases rd_redex .leaf hf hz h with e | h'
  · exact .inl ⟨e, e ▸ label_redex .leaf hf hz⟩
  · obtain ⟨u₂, rfl, h2⟩ := pos_R_br hz h'
    exact .inr ⟨h', u₂, rfl, label_eq_R.mpr ⟨.one hz, (h2.fails hfail).not_normal⟩, h2⟩

/-- Stage pattern `– › – › R`: `G·z → D(z)·D(z) → [D(z)](z·D(z))` for sealed `z`
(Lemma 2, part 2). -/
theorem row_G {z : Tm} (hz : Normal z) (hs : isSealed z = true) (h : Rd μ (G ⬝ z) u) :
    (u = G ⬝ z ∧ label u = .dash) ∨ (u = D z ⬝ D z ∧ label u = .dash) ∨
      RStage μ (D z) (z ⬝ D z) u := by
  rcases rd_redex (.one .leaf) (.one .leaf) hz h with e | h'
  · exact .inl ⟨e, e ▸ label_redex (.one .leaf) (.one .leaf) hz⟩
  · have hfail : Fails (z ⬝ D z) := lemma1_sealed hz (.two .leaf hz) hs (by simp)
    exact .inr (row_D hz (.two .leaf hz) hfail h')

/-- `P·z` on sealed `z`: `– › F`, left exit to `G·z`, right exit into the menu. -/
theorem row_P (m : Nat) {z : Tm} (hz : Normal z) (hs : isSealed z = true)
    (h : Rd μ (P m ⬝ z) u) :
    (u = P m ⬝ z ∧ label u = .dash) ∨ ForkStage μ (G ⬝ z) (menu 0 m ⬝ z) u :=
  row_fork G_normal (menu_normal m 0) hz (fails_G hz hs)
    (lemma1_sealed (menu_normal m 0) hz (menu_sealed m 0) (sealed_inQ z hs)) h

/-- An internal menu node on `z`: `– › F`. -/
theorem row_menu {lo n : Nat} (hn : ¬ n ≤ 1) {z : Tm} (hz : Normal z) (hq : inQ z = true)
    (h : Rd μ (menu lo n ⬝ z) u) :
    (u = menu lo n ⬝ z ∧ label u = .dash) ∨
      ForkStage μ (menu lo (n / 2) ⬝ z) (menu (lo + n / 2) (n - n / 2) ⬝ z) u := by
  have e : menu lo n = pr (menu lo (n / 2)) (menu (lo + n / 2) (n - n / 2)) := by
    rw [menu]; simp [hn]
  rw [e] at h ⊢
  exact row_fork (menu_normal _ _) (menu_normal _ _) hz
    (lemma1_sealed (menu_normal _ _) hz (menu_sealed _ _) hq)
    (lemma1_sealed (menu_normal _ _) hz (menu_sealed _ _) hq) h

theorem fails_J (i : Nat) {X : Tm} (hX : Normal X) (hs : isSealed X = true) :
    Fails (J i ⬝ br X) :=
  lemma1_sealed (J_normal i) (.one hX) (by simp [J, B]) (by simpa using sealed_inQ X hs)

theorem fails_self_br {X : Tm} (hX : Normal X) (hs : isSealed X = true) : Fails (X ⬝ br X) :=
  lemma1_sealed hX (.one hX) hs (by simpa using sealed_inQ X hs)

/-- `Kᵢ·X`: `– › – › F`, left to `Jᵢ·[X]` (first two contractions of Lemma 2, part 3). -/
theorem row_K (i : Nat) {X : Tm} (hX : Normal X) (hs : isSealed X = true)
    (h : Rd μ (K i ⬝ X) u) :
    (u = K i ⬝ X ∧ label u = .dash) ∨ (u = pr (J i) X ⬝ br X ∧ label u = .dash) ∨
      ForkStage μ (J i ⬝ br X) (X ⬝ br X) u := by
  rcases rd_redex (.one (J_normal i)) .leaf hX h with e | h'
  · exact .inl ⟨e, e ▸ label_redex (.one (J_normal i)) .leaf hX⟩
  · exact .inr (row_fork (J_normal i) hX (.one hX) (fails_J i hX hs) (fails_self_br hX hs) h')

/-- A redex on normal operands in function position with a normal argument: the only possible
step is the contraction of that redex (the spine has four arguments). -/
theorem rd_redex_left {a b z c : Tm} (ha : Normal a) (hb : Normal b) (hz : Normal z)
    (hc : Normal c) (h : Rd μ (S ⬝ a ⬝ b ⬝ z ⬝ c) u) :
    u = S ⬝ a ⬝ b ⬝ z ⬝ c ∨ Rd μ (a ⬝ z ⬝ (b ⬝ z) ⬝ c) u := by
  cases μ with
  | plain =>
    cases h with
    | refl => exact .inl rfl
    | head hs hrest =>
      cases hs with
      | left _ h' =>
        cases h' with
        | root => exact .inr hrest
        | left _ h'' => exact ((Normal.two ha hb).no_istep _ h'').elim
        | right _ h'' => exact (hz.no_istep _ h'').elim
      | right _ h' => exact (hc.no_istep _ h').elim
  | guarded =>
    cases h with
    | refl => exact .inl rfl
    | head hs hrest =>
      cases hs with
      | left _ h' =>
        cases h' with
        | root => exact .inr hrest
        | left _ h'' => exact ((Normal.two ha hb).no_step _ h'').elim
        | right _ h'' => exact (hz.no_step _ h'').elim
      | right _ h' => exact (hc.no_step _ h').elim

theorem label_redex_left {a b z c : Tm} (hc : Normal c) :
    label (S ⬝ a ⬝ b ⬝ z ⬝ c) = .L := by
  refine label_eq_L.mpr ⟨fun hn => ?_, hc⟩
  rcases hn.app_cases with ⟨e, _⟩ | ⟨x, e, _⟩
  · cases e
  · injection e with e1 _; cases e1

/-- The right call of row 4 fails: `⟨X,[[X]]⟩·W → (X·W)([[X]]·W)` and `X·W` fails. -/
theorem fails_row5 {X W : Tm} (hfail : Fails (X ⬝ W)) : Fails (pr X (br (br X)) ⬝ W) :=
  (lemma4_step (.root X (br (br X)) W)).mpr (hfail.app_left _)

/-- `Jᵢ·[X]`: `– › {L, –} › R`, right to `⟨X,[[X]]⟩·W` with `W = Mᵢ(X)`
(Lemma 2, part 3, and row 4 of both tables).  The middle stage is listed term by term:
`(B·[X]) W`, `(D([X])·[[X]]) W` with label L, then `⟨[[X]],⟨X,[[X]]⟩⟩·W` with label –.
In unrestricted mode the left pair `⟨[X],W⟩` can consume the failed right child; then both
children are right-failing and the label is F for ever. -/
theorem row_J (i : Nat) {X : Tm} (hX : Normal X) (hfail : Fails (X ⬝ cellM i X))
    (h : Rd μ (J i ⬝ br X) u) :
    (u = J i ⬝ br X ∧ label u = .dash) ∨
    (u = B ⬝ br X ⬝ cellM i X ∧ label u = .L) ∨
    (u = D (br X) ⬝ br (br X) ⬝ cellM i X ∧ label u = .L) ∨
    (u = pr (br (br X)) (pr X (br (br X))) ⬝ cellM i X ∧ label u = .dash) ∨
    (Rd μ (pr (br X) (cellM i X) ⬝ (pr X (br (br X)) ⬝ cellM i X)) u ∧
      ((∃ u₂, u = pr (br X) (cellM i X) ⬝ u₂ ∧ Rd μ (pr X (br (br X)) ⬝ cellM i X) u₂ ∧
          label u = .R) ∨
       (μ = .guarded ∧ BothRF u))) := by
  have hW : Normal (cellM i X) := cellM_normal i hX
  have hbX : Normal (br X) := .one hX
  have hbbX : Normal (br (br X)) := .one hbX
  have hI : Normal (br (br (tagI i))) := .one (.one (tagI_normal i))
  rcases rd_redex B_normal hI hbX h with e | h1
  · exact .inl ⟨e, e ▸ label_redex B_normal hI hbX⟩
  -- now at (B·[X]) W
  rcases rd_redex_left (.one .leaf) .leaf hbX hW h1 with e | h2
  · exact .inr (.inl ⟨e, e ▸ label_redex_left hW⟩)
  -- now at (D([X])·[[X]]) W
  rcases rd_redex_left .leaf hbX hbbX hW h2 with e | h3
  · exact .inr (.inr (.inl ⟨e, e ▸ label_redex_left hW⟩))
  -- now at ⟨[[X]],⟨X,[[X]]⟩⟩·W
  have hpair : Normal (pr X (br (br X))) := .two hX hbbX
  rcases rd_redex hbbX hpair hW h3 with e | h4
  · exact .inr (.inr (.inr (.inl ⟨e, e ▸ label_redex hbbX hpair hW⟩)))
  -- last stage
  exact .inr (.inr (.inr (.inr ⟨h4, pos_R_normal (.two hbX hW) (fails_row5 hfail) h4⟩)))

/-- `⟨X,[[X]]⟩·W`: `– › L`, left to `X·W` (Lemma 2, part 3, and row 5 of both tables).
`hpair` is the first paragraph of Lemma 6: if `X·W` reduces to a pair `S a b` then `b` fails.
In unrestricted mode, after a contraction at the root the right child fails for ever, so the
label L is lost. -/
theorem row_L {X W : Tm} (hX : Normal X) (hW : Normal W) (hfail : Fails (X ⬝ W))
    (hpair : ∀ a b, Red (X ⬝ W) (S ⬝ a ⬝ b) → Fails b)
    (h : Rd μ (pr X (br (br X)) ⬝ W) u) :
    (u = pr X (br (br X)) ⬝ W ∧ label u = .dash) ∨
    (Rd μ (X ⬝ W ⬝ pr (br X) W) u ∧
      ((∃ u₁, u = u₁ ⬝ pr (br X) W ∧ Rd μ (X ⬝ W) u₁ ∧ label u = .L) ∨
       (μ = .guarded ∧ RightFailing u))) := by
  have hbbX : Normal (br (br X)) := .one (.one hX)
  rcases rd_redex hX hbbX hW h with e | h'
  · exact .inl ⟨e, e ▸ label_redex hX hbbX hW⟩
  · exact .inr ⟨h', pos_L hfail (.two (.one hX) hW) hpair h'⟩

/-- A bare cell `Mⱼ(V)·T` on a sealed argument `T`: `– › – › F`, left to `Iⱼ·Z` with
`Z = ⟨V,T⟩` (Lemma 2, part 4). -/
theorem row_cell (j : Nat) {V T : Tm} (hV : Normal V) (hT : Normal T)
    (hs : isSealed T = true) (h : Rd μ (cellM j V ⬝ T) u) :
    (u = cellM j V ⬝ T ∧ label u = .dash) ∨
    (u = pr (tagI j) T ⬝ pr V T ∧ label u = .dash) ∨
    ForkStage μ (tagI j ⬝ pr V T) (T ⬝ pr V T) u := by
  have hZ : Normal (pr V T) := .two hV hT
  rcases rd_redex (.one (tagI_normal j)) (.one hV) hT h with e | h'
  · exact .inl ⟨e, e ▸ label_redex (.one (tagI_normal j)) (.one hV) hT⟩
  · exact .inr (row_fork (tagI_normal j) hT hZ
      (lemma1_sealed (tagI_normal j) hZ (tagI_sealed j) (by simp))
      (lemma1_sealed hT hZ hs (by simp)) h')

/-- A positive tag `I_(k+1)·Z`: `– › R`, right to `Iₖ·Z`. -/
theorem row_tag_succ (k : Nat) {Z : Tm} (hZ : Normal Z) (hq : inQ Z = true)
    (h : Rd μ (tagI (k + 1) ⬝ Z) u) :
    (u = tagI (k + 1) ⬝ Z ∧ label u = .dash) ∨ RStage μ Z (tagI k ⬝ Z) u :=
  row_D (tagI_normal k) hZ (lemma1_sealed (tagI_normal k) hZ (tagI_sealed k) hq) h

/-- The tag `I₀·Z`: `– › F`, both children are `G·Z`. -/
theorem row_tag_zero {Z : Tm} (hZ : Normal Z) (hs : isSealed Z = true)
    (h : Rd μ (tagI 0 ⬝ Z) u) :
    (u = tagI 0 ⬝ Z ∧ label u = .dash) ∨ ForkStage μ (G ⬝ Z) (G ⬝ Z) u :=
  row_fork G_normal G_normal hZ (fails_G hZ hs) (fails_G hZ hs) h

end STape
