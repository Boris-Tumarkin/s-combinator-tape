/-
Stage 2, part 4.  The 19 rows of the stage table of Lemma 2a, in the order and with the
notation of the paper.  Each row holds in both modes (see Rows.lean): for `μ = .plain` it is
the row of Lemma 2a, for `μ = .guarded` the same row of the table of Section 7.4.

Notation of Lemma 2a: `X`, `U`, `V` are environments, `W = Mᵢ(X)` is the cell offered by the
chosen menu entry, `C = Dᵉ(Mⱼ(V))` is a stored cell and `A = ⟨U,C⟩`.  In a cell test `T` is
its sealed argument, and `Z = ⟨V,T⟩`.
-/
import STape.Lemma2
namespace STape
open Tm

variable {μ : Mode} {u : Tm} {k : Nat}

theorem Env.cellTm_normal (e : Bool) (j : Tag k) (V : Env k) : Normal (Env.cellTm e j V) :=
  wrapD_normal e (cellM_normal _ V.tm_normal)

@[simp] theorem Env.cellTm_sealed (e : Bool) (j : Tag k) (V : Env k) :
    isSealed (Env.cellTm e j V) = true := wrapD_sealed e (cellM_sealed _ _)

/-- Row 1.  Boundary `P·X`: `– › F`.  Take the right menu or recognize halt. -/
theorem row01_boundary (X : Env k) (h : Rd μ (P (6 * k) ⬝ X.tm) u) :
    (u = P (6 * k) ⬝ X.tm ∧ label u = .dash) ∨
      ForkStage μ (G ⬝ X.tm) (menu 0 (6 * k) ⬝ X.tm) u :=
  row_P _ X.tm_normal X.tm_sealed h

/-- Row 2.  Internal menu on `X`: `– › F`.  Take the child containing the index. -/
theorem row02_menu (X : Env k) {lo n : Nat} (hn : ¬ n ≤ 1) (h : Rd μ (menu lo n ⬝ X.tm) u) :
    (u = menu lo n ⬝ X.tm ∧ label u = .dash) ∨
      ForkStage μ (menu lo (n / 2) ⬝ X.tm) (menu (lo + n / 2) (n - n / 2) ⬝ X.tm) u :=
  row_menu hn X.tm_normal X.tm_inQ h

/-- Row 3.  `Kᵢ·X`: `– › – › F`.  Left to `Jᵢ·[X]`. -/
theorem row03_K (X : Env k) (i : Nat) (h : Rd μ (K i ⬝ X.tm) u) :
    (u = K i ⬝ X.tm ∧ label u = .dash) ∨ (u = pr (J i) X.tm ⬝ br X.tm ∧ label u = .dash) ∨
      ForkStage μ (J i ⬝ br X.tm) (X.tm ⬝ br X.tm) u :=
  row_K i X.tm_normal X.tm_sealed h

/-- Row 4.  `Jᵢ·[X]`: `– › {L, –} › R`.  Right to `⟨X,[[X]]⟩·W`. -/
theorem row04_J (X : Env k) (i : Nat) (h : Rd μ (J i ⬝ br X.tm) u) :
    (u = J i ⬝ br X.tm ∧ label u = .dash) ∨
    (u = B ⬝ br X.tm ⬝ cellM i X.tm ∧ label u = .L) ∨
    (u = D (br X.tm) ⬝ br (br X.tm) ⬝ cellM i X.tm ∧ label u = .L) ∨
    (u = pr (br (br X.tm)) (pr X.tm (br (br X.tm))) ⬝ cellM i X.tm ∧ label u = .dash) ∨
    (Rd μ (pr (br X.tm) (cellM i X.tm) ⬝ (pr X.tm (br (br X.tm)) ⬝ cellM i X.tm)) u ∧
      ((∃ u₂, u = pr (br X.tm) (cellM i X.tm) ⬝ u₂ ∧
          Rd μ (pr X.tm (br (br X.tm)) ⬝ cellM i X.tm) u₂ ∧ label u = .R) ∨
       (μ = .guarded ∧ BothRF u))) :=
  row_J i X.tm_normal (X.fails_call (cellM_normal i X.tm_normal) (by simp)) h

/-- Row 5.  `⟨X,[[X]]⟩·W`: `– › L`.  Left to `X·W`. -/
theorem row05_L (X : Env k) (i : Nat) (h : Rd μ (pr X.tm (br (br X.tm)) ⬝ cellM i X.tm) u) :
    (u = pr X.tm (br (br X.tm)) ⬝ cellM i X.tm ∧ label u = .dash) ∨
    (Rd μ (X.tm ⬝ cellM i X.tm ⬝ pr (br X.tm) (cellM i X.tm)) u ∧
      ((∃ u₁, u = u₁ ⬝ pr (br X.tm) (cellM i X.tm) ∧ Rd μ (X.tm ⬝ cellM i X.tm) u₁ ∧
          label u = .L) ∨
       (μ = .guarded ∧ RightFailing u))) :=
  row_L X.tm_normal (cellM_normal i X.tm_normal)
    (X.fails_call (cellM_normal i X.tm_normal) (by simp))
    (X.pair_fails (cellM_normal i X.tm_normal) (by simp)) h

/-- Row 6.  Seek at `P·W`: `– › F`.  Left to `G·W` for an empty pop. -/
theorem row06_seekP (X : Env k) (i : Nat) (h : Rd μ (P (6 * k) ⬝ cellM i X.tm) u) :
    (u = P (6 * k) ⬝ cellM i X.tm ∧ label u = .dash) ∨
      ForkStage μ (G ⬝ cellM i X.tm) (menu 0 (6 * k) ⬝ cellM i X.tm) u :=
  row_P _ (cellM_normal i X.tm_normal) (cellM_sealed _ _) h

/-- An environment `D(A)` applied to any normal argument `T` in Q: `– › R`, right to `A·T`. -/
theorem row_envD (U V : Env k) (e : Bool) (j : Tag k) {T : Tm} (hT : Normal T)
    (hq : inQ T = true) (h : Rd μ ((Env.cons U e j V).tm ⬝ T) u) :
    (u = (Env.cons U e j V).tm ⬝ T ∧ label u = .dash) ∨
      RStage μ T (pr U.tm (Env.cellTm e j V) ⬝ T) u :=
  row_D (.two U.tm_normal (Env.cellTm_normal e j V)) hT
    (lemma1_sealed (.two U.tm_normal (Env.cellTm_normal e j V)) hT
      (by simp [sealed_inQ _ U.tm_sealed]) hq) h

/-- The fork `A·T` with `A = ⟨U,C⟩`: `– › F`, left `U·T` and right `C·T`. -/
theorem row_envFork (U V : Env k) (e : Bool) (j : Tag k) {T : Tm} (hT : Normal T)
    (hq : inQ T = true) (h : Rd μ (pr U.tm (Env.cellTm e j V) ⬝ T) u) :
    (u = pr U.tm (Env.cellTm e j V) ⬝ T ∧ label u = .dash) ∨
      ForkStage μ (U.tm ⬝ T) (Env.cellTm e j V ⬝ T) u :=
  row_fork U.tm_normal (Env.cellTm_normal e j V) hT (U.fails_call hT hq)
    (lemma1_sealed (Env.cellTm_normal e j V) hT (Env.cellTm_sealed e j V) hq) h

/-- Row 7.  Seek at `D(A)·W`: `– › R`.  Right to `A·W`. -/
theorem row07_seekD (X U V : Env k) (i : Nat) (e : Bool) (j : Tag k)
    (h : Rd μ ((Env.cons U e j V).tm ⬝ cellM i X.tm) u) :
    (u = (Env.cons U e j V).tm ⬝ cellM i X.tm ∧ label u = .dash) ∨
      RStage μ (cellM i X.tm) (pr U.tm (Env.cellTm e j V) ⬝ cellM i X.tm) u :=
  row_envD U V e j (cellM_normal i X.tm_normal) (by simp) h

/-- Row 8.  Seek fork `A·W`: `– › F`.  Left `U·W` and right `C·W`. -/
theorem row08_seekFork (X U V : Env k) (i : Nat) (e : Bool) (j : Tag k)
    (h : Rd μ (pr U.tm (Env.cellTm e j V) ⬝ cellM i X.tm) u) :
    (u = pr U.tm (Env.cellTm e j V) ⬝ cellM i X.tm ∧ label u = .dash) ∨
      ForkStage μ (U.tm ⬝ cellM i X.tm) (Env.cellTm e j V ⬝ cellM i X.tm) u :=
  row_envFork U V e j (cellM_normal i X.tm_normal) (by simp) h

/-- Row 9.  Bare cell `Mⱼ(V)·T`, including `W·D(W)`: `– › – › F`.  Left to `Iⱼ·Z`. -/
theorem row09_bareCell (V : Env k) (j : Nat) {T : Tm} (hT : Normal T)
    (hs : isSealed T = true) (h : Rd μ (cellM j V.tm ⬝ T) u) :
    (u = cellM j V.tm ⬝ T ∧ label u = .dash) ∨
    (u = pr (tagI j) T ⬝ pr V.tm T ∧ label u = .dash) ∨
    ForkStage μ (tagI j ⬝ pr V.tm T) (T ⬝ pr V.tm T) u :=
  row_cell j V.tm_normal hT hs h

/-- Row 10.  Wrapped cell `D(Mⱼ(V))·W`: `– › R`.  Right to the bare cell. -/
theorem row10_wrappedCell (X V : Env k) (i j : Nat)
    (h : Rd μ (D (cellM j V.tm) ⬝ cellM i X.tm) u) :
    (u = D (cellM j V.tm) ⬝ cellM i X.tm ∧ label u = .dash) ∨
      RStage μ (cellM i X.tm) (cellM j V.tm ⬝ cellM i X.tm) u :=
  row_D (cellM_normal j V.tm_normal) (cellM_normal i X.tm_normal)
    (lemma1_sealed (cellM_normal j V.tm_normal) (cellM_normal i X.tm_normal)
      (cellM_sealed _ _) (by simp)) h

/-- Row 11.  Bare cell under that D: `– › – › F`.  Left to `Iⱼ·⟨V,W⟩`. -/
theorem row11_bareUnderD (X V : Env k) (i j : Nat)
    (h : Rd μ (cellM j V.tm ⬝ cellM i X.tm) u) :
    (u = cellM j V.tm ⬝ cellM i X.tm ∧ label u = .dash) ∨
    (u = pr (tagI j) (cellM i X.tm) ⬝ pr V.tm (cellM i X.tm) ∧ label u = .dash) ∨
    ForkStage μ (tagI j ⬝ pr V.tm (cellM i X.tm)) (cellM i X.tm ⬝ pr V.tm (cellM i X.tm)) u :=
  row_cell j V.tm_normal (cellM_normal i X.tm_normal) (cellM_sealed _ _) h

/-- Row 12.  Tag `Iₖ·Z`, `k` positive (here `k = n+1`): `– › R`.  Right to `Iₖ₋₁·Z`. -/
theorem row12_tagPos (V : Env k) (n : Nat) {T : Tm} (hT : Normal T)
    (h : Rd μ (tagI (n + 1) ⬝ pr V.tm T) u) :
    (u = tagI (n + 1) ⬝ pr V.tm T ∧ label u = .dash) ∨
      RStage μ (pr V.tm T) (tagI n ⬝ pr V.tm T) u :=
  row_tag_succ n (.two V.tm_normal hT) (by simp) h

/-- Row 13.  Tag `I₀·Z`: `– › F`.  Left to `G·Z` or finish the side test. -/
theorem row13_tagZero (V : Env k) {T : Tm} (hT : Normal T) (h : Rd μ (tagI 0 ⬝ pr V.tm T) u) :
    (u = tagI 0 ⬝ pr V.tm T ∧ label u = .dash) ∨
      ForkStage μ (G ⬝ pr V.tm T) (G ⬝ pr V.tm T) u :=
  row_tag_zero (.two V.tm_normal hT) (by simp) h

/-- Row 14.  Empty pop `G·W`: `– › – › R`.  Right to `W·D(W)`. -/
theorem row14_emptyPop (X : Env k) (i : Nat) (h : Rd μ (G ⬝ cellM i X.tm) u) :
    (u = G ⬝ cellM i X.tm ∧ label u = .dash) ∨
    (u = D (cellM i X.tm) ⬝ D (cellM i X.tm) ∧ label u = .dash) ∨
    RStage μ (D (cellM i X.tm)) (cellM i X.tm ⬝ D (cellM i X.tm)) u :=
  row_G (cellM_normal i X.tm_normal) (cellM_sealed _ _) h

/-- Row 15.  Restart `G·Z`: `– › – › R`.  Right to `Z·D(Z)`. -/
theorem row15_restartG (V : Env k) {T : Tm} (hT : Normal T) (h : Rd μ (G ⬝ pr V.tm T) u) :
    (u = G ⬝ pr V.tm T ∧ label u = .dash) ∨
    (u = D (pr V.tm T) ⬝ D (pr V.tm T) ∧ label u = .dash) ∨
    RStage μ (D (pr V.tm T)) (pr V.tm T ⬝ D (pr V.tm T)) u :=
  row_G (.two V.tm_normal hT) (by simp) h

/-- Row 16.  Restart fork `Z·D(Z)`: `– › F`.  Left to `V·D(Z)`. -/
theorem row16_restartFork (V : Env k) {T : Tm} (hT : Normal T) (hs : isSealed T = true)
    (h : Rd μ (pr V.tm T ⬝ D (pr V.tm T)) u) :
    (u = pr V.tm T ⬝ D (pr V.tm T) ∧ label u = .dash) ∨
      ForkStage μ (V.tm ⬝ D (pr V.tm T)) (T ⬝ D (pr V.tm T)) u :=
  row_fork V.tm_normal hT (.two .leaf (.two V.tm_normal hT))
    (V.fails_call (.two .leaf (.two V.tm_normal hT)) (by simp))
    (lemma1_sealed hT (.two .leaf (.two V.tm_normal hT)) hs (by simp)) h

/-- Row 17.  Restart at `D(A)·D(Z)`: `– › R`.  Right to `A·D(Z)`. -/
theorem row17_restartD (U V V' : Env k) (e : Bool) (j : Tag k) {T : Tm} (hT : Normal T)
    (h : Rd μ ((Env.cons U e j V).tm ⬝ D (pr V'.tm T)) u) :
    (u = (Env.cons U e j V).tm ⬝ D (pr V'.tm T) ∧ label u = .dash) ∨
      RStage μ (D (pr V'.tm T)) (pr U.tm (Env.cellTm e j V) ⬝ D (pr V'.tm T)) u :=
  row_envD U V e j (.two .leaf (.two V'.tm_normal hT)) (by simp) h

/-- Row 18.  Restart fork `A·D(Z)`: `– › F`.  Left to `U·D(Z)`. -/
theorem row18_restartEnvFork (U V V' : Env k) (e : Bool) (j : Tag k) {T : Tm} (hT : Normal T)
    (h : Rd μ (pr U.tm (Env.cellTm e j V) ⬝ D (pr V'.tm T)) u) :
    (u = pr U.tm (Env.cellTm e j V) ⬝ D (pr V'.tm T) ∧ label u = .dash) ∨
      ForkStage μ (U.tm ⬝ D (pr V'.tm T)) (Env.cellTm e j V ⬝ D (pr V'.tm T)) u :=
  row_envFork U V e j (.two .leaf (.two V'.tm_normal hT)) (by simp) h

/-- Row 19.  Restart at `P·D(Z)`: `– › F`.  Reuse this fork as the next boundary. -/
theorem row19_restartP (V : Env k) {T : Tm} (hT : Normal T)
    (h : Rd μ (P (6 * k) ⬝ D (pr V.tm T)) u) :
    (u = P (6 * k) ⬝ D (pr V.tm T) ∧ label u = .dash) ∨
      ForkStage μ (G ⬝ D (pr V.tm T)) (menu 0 (6 * k) ⬝ D (pr V.tm T)) u :=
  row_P _ (.two .leaf (.two V.tm_normal hT)) (by simp) h

end STape
