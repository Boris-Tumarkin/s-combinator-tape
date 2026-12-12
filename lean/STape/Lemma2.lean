/-
Stage 2, part 3.  Lemma 2 (Section 3), "Reading the local calls", for innermost reduction.

Path instructions are those of Section 2: `F0`, `F1` require label F and enter the left or
right child; `R`, `L` require that label and enter the nonnormal child.  `follow p t` reads
the path `p` on the snapshot `t` (a reading operation only) and returns the endpoint.

For each path of Lemma 2, from a call `pos` to a call `call`, three things are proved:

* `Sound p pos call`: on every innermost reduct of `pos` on which the labels of `p` are
  present, the endpoint is an innermost reduct of `call`, and the path is *permanent*
  (`Perm`): every label on it is at a node whose active children fail and whose inactive
  child is normal.
* `Perm.persist`: a permanent path stays present after any further innermost steps.
* `Reach p pos call`: some innermost reduct of `pos` has the path, ending at `call` itself.

Difference from the paper: Lemma 2 says "eventually present under fairness".  Fair runs are
not defined in this file; `Reach` + `Perm.persist` are the two facts from which the fair
statement follows.
-/
import STape.Rows
namespace STape
open Tm

/-- Path instructions (Section 2). -/
inductive Instr where
  | F0 | F1 | R | L
  deriving DecidableEq, Repr

/-- Read a path on a snapshot: require every indicated label, return the endpoint. -/
def follow : List Instr → Tm → Option Tm
  | [], t => some t
  | _ :: _, S => none
  | i :: p, app l r =>
    match i, label (l ⬝ r) with
    | .F0, .F => follow p l
    | .F1, .F => follow p r
    | .R, .R => follow p r
    | .L, .L => follow p l
    | _, _ => none

/-- `Perm p t t'`: the path `p` is present at `t`, ends at `t'`, and is permanent. -/
inductive Perm : List Instr → Tm → Tm → Prop
  | nil {t : Tm} : Perm [] t t
  | F0 {p : List Instr} {l r t' : Tm} : Fails l → Fails r → Perm p l t' →
      Perm (.F0 :: p) (l ⬝ r) t'
  | F1 {p : List Instr} {l r t' : Tm} : Fails l → Fails r → Perm p r t' →
      Perm (.F1 :: p) (l ⬝ r) t'
  | R {p : List Instr} {l r t' : Tm} : Normal l → Fails r → Perm p r t' →
      Perm (.R :: p) (l ⬝ r) t'
  | L {p : List Instr} {l r t' : Tm} : Fails l → Normal r → Perm p l t' →
      Perm (.L :: p) (l ⬝ r) t'

theorem Perm.present {p : List Instr} {t t' : Tm} (h : Perm p t t') : follow p t = some t' := by
  induction h with
  | nil => rfl
  | F0 hl hr _ ih => simp [follow, label_eq_F.mpr ⟨hl.not_normal, hr.not_normal⟩, ih]
  | F1 hl hr _ ih => simp [follow, label_eq_F.mpr ⟨hl.not_normal, hr.not_normal⟩, ih]
  | R hl hr _ ih => simp [follow, label_eq_R.mpr ⟨hl, hr.not_normal⟩, ih]
  | L hl hr _ ih => simp [follow, label_eq_L.mpr ⟨hl.not_normal, hr⟩, ih]

/-- A permanent path persists: after any further innermost steps the same path is present and
its endpoint is an innermost reduct of the former endpoint. -/
theorem Perm.persist {p : List Instr} {t t' w : Tm} (h : Perm p t t') (hw : IRed t w) :
    ∃ w', Perm p w w' ∧ IRed t' w' := by
  induction h generalizing w with
  | nil => exact ⟨w, .nil, hw⟩
  | F0 hl hr _ ih =>
    obtain ⟨w₁, w₂, rfl, h1, h2⟩ := ired_app_of_fails (.inl hl) hw
    obtain ⟨w', hp, hr'⟩ := ih h1
    exact ⟨w', .F0 (hl.ired h1) (hr.ired h2) hp, hr'⟩
  | F1 hl hr _ ih =>
    obtain ⟨w₁, w₂, rfl, h1, h2⟩ := ired_app_of_fails (.inl hl) hw
    obtain ⟨w', hp, hr'⟩ := ih h2
    exact ⟨w', .F1 (hl.ired h1) (hr.ired h2) hp, hr'⟩
  | R hl hr _ ih =>
    obtain ⟨w₁, w₂, rfl, h1, h2⟩ := ired_app_of_fails (.inr hr) hw
    obtain ⟨w', hp, hr'⟩ := ih h2
    rw [hl.ired_eq h1]
    exact ⟨w', .R hl (hr.ired h2) hp, hr'⟩
  | L hl hr _ ih =>
    obtain ⟨w₁, w₂, rfl, h1, h2⟩ := ired_app_of_fails (.inl hl) hw
    obtain ⟨w', hp, hr'⟩ := ih h1
    rw [hr.ired_eq h2]
    exact ⟨w', .L (hl.ired h1) hr hp, hr'⟩

theorem Perm.append {p q : List Instr} {t m t' : Tm} (h₁ : Perm p t m) (h₂ : Perm q m t') :
    Perm (p ++ q) t t' := by
  induction h₁ with
  | nil => exact h₂
  | F0 hl hr _ ih => exact .F0 hl hr (ih h₂)
  | F1 hl hr _ ih => exact .F1 hl hr (ih h₂)
  | R hl hr _ ih => exact .R hl hr (ih h₂)
  | L hl hr _ ih => exact .L hl hr (ih h₂)

/-- Developing the endpoint of a permanent path by innermost steps. -/
theorem Perm.develop {p : List Instr} {t m m' : Tm} (h : Perm p t m) (hm : IRed m m') :
    ∃ t', IRed t t' ∧ Perm p t' m' := by
  induction h with
  | nil => exact ⟨m', hm, .nil⟩
  | @F0 p l r _ hl hr _ ih =>
    obtain ⟨l', h1, h2⟩ := ih hm
    exact ⟨l' ⬝ r, IRed.app h1 .refl, .F0 (hl.ired h1) hr h2⟩
  | @F1 p l r _ hl hr _ ih =>
    obtain ⟨r', h1, h2⟩ := ih hm
    exact ⟨l ⬝ r', IRed.app .refl h1, .F1 hl (hr.ired h1) h2⟩
  | @R p l r _ hl hr _ ih =>
    obtain ⟨r', h1, h2⟩ := ih hm
    exact ⟨l ⬝ r', IRed.app .refl h1, .R hl (hr.ired h1) h2⟩
  | @L p l r _ hl hr _ ih =>
    obtain ⟨l', h1, h2⟩ := ih hm
    exact ⟨l' ⬝ r, IRed.app h1 .refl, .L (hl.ired h1) hr h2⟩

theorem follow_append {p q : List Instr} {t t' : Tm} (h : follow (p ++ q) t = some t') :
    ∃ m, follow p t = some m ∧ follow q m = some t' := by
  induction p generalizing t with
  | nil => exact ⟨t, rfl, h⟩
  | cons i p ih =>
    cases t with
    | S => simp [follow] at h
    | app l r =>
      simp only [List.cons_append, follow] at h ⊢
      split at h <;> first | exact ih h | simp at h

/-- The path `p` from the call `pos` to the call `call` is sound as soon as its labels are
present, and then permanent. -/
def Sound (p : List Instr) (pos call : Tm) : Prop :=
  ∀ u u', IRed pos u → follow p u = some u' → Perm p u u' ∧ IRed call u'

/-- The path `p` can be made present by innermost steps, ending at the untouched `call`. -/
def Reach (p : List Instr) (pos call : Tm) : Prop := ∃ u, IRed pos u ∧ Perm p u call

theorem Sound.trans {p q : List Instr} {pos mid call : Tm} (h₁ : Sound p pos mid)
    (h₂ : Sound q mid call) : Sound (p ++ q) pos call := by
  intro u u' hu hf
  obtain ⟨m, hm, hq⟩ := follow_append hf
  obtain ⟨hp1, hr1⟩ := h₁ u m hu hm
  obtain ⟨hp2, hr2⟩ := h₂ m u' hr1 hq
  exact ⟨hp1.append hp2, hr2⟩

theorem Reach.trans {p q : List Instr} {pos mid call : Tm} (h₁ : Reach p pos mid)
    (h₂ : Reach q mid call) : Reach (p ++ q) pos call := by
  obtain ⟨u, hu, hp⟩ := h₁
  obtain ⟨m, hm, hq⟩ := h₂
  obtain ⟨u', hu', hp'⟩ := hp.develop hm
  exact ⟨u', hu.trans hu', hp'.append hq⟩

theorem Sound.nil (t : Tm) : Sound [] t t := fun u u' hu hf => by
  simp only [follow, Option.some.injEq] at hf
  subst hf
  exact ⟨.nil, hu⟩

theorem Reach.nil (t : Tm) : Reach [] t t := ⟨t, .refl, .nil⟩

/-! ### Reading one label -/

theorem follow_F0 {t t' : Tm} (h : follow [.F0] t = some t') :
    ∃ r, t = t' ⬝ r ∧ label t = .F := by
  cases t with
  | S => simp [follow] at h
  | app l r =>
    simp only [follow] at h
    split at h <;> simp_all

theorem follow_F1 {t t' : Tm} (h : follow [.F1] t = some t') :
    ∃ l, t = l ⬝ t' ∧ label t = .F := by
  cases t with
  | S => simp [follow] at h
  | app l r =>
    simp only [follow] at h
    split at h <;> simp_all

theorem follow_R {t t' : Tm} (h : follow [.R] t = some t') :
    ∃ l, t = l ⬝ t' ∧ label t = .R := by
  cases t with
  | S => simp [follow] at h
  | app l r =>
    simp only [follow] at h
    split at h <;> simp_all

theorem follow_L {t t' : Tm} (h : follow [.L] t = some t') :
    ∃ r, t = t' ⬝ r ∧ label t = .L := by
  cases t with
  | S => simp [follow] at h
  | app l r =>
    simp only [follow] at h
    split at h <;> simp_all

/-- In innermost mode the last stage of a fork has both children reducts of the calls. -/
theorem ForkStage.plain {l r u : Tm} (h : ForkStage .plain l r u) :
    ∃ u₁ u₂, u = u₁ ⬝ u₂ ∧ label u = .F ∧ IRed l u₁ ∧ IRed r u₂ := by
  obtain ⟨_, u₁, u₂, rfl, hlab, hg⟩ := h
  exact ⟨u₁, u₂, rfl, hlab, hg (.inl rfl)⟩

/-! ### Lemma 2, part 1 -/

/-- **Lemma 2 (1), first sentence.**  A pair of two functions which both fail on `z` gives a
persistent F on `z` after one contraction; the children are their respective calls. -/
theorem lemma2_1 {a b z u : Tm} (ha : Normal a) (hb : Normal b) (hz : Normal z)
    (hl : Fails (a ⬝ z)) (hr : Fails (b ⬝ z)) (h : IRed (S ⬝ a ⬝ b ⬝ z) u) :
    (u = S ⬝ a ⬝ b ⬝ z ∧ label u = .dash) ∨
    ∃ u₁ u₂, u = u₁ ⬝ u₂ ∧ label u = .F ∧ IRed (a ⬝ z) u₁ ∧ IRed (b ⬝ z) u₂ := by
  rcases row_fork (μ := .plain) ha hb hz hl hr h with e | h'
  · exact .inl e
  · exact .inr h'.plain

theorem sound_fork_left {a b z : Tm} (ha : Normal a) (hb : Normal b) (hz : Normal z)
    (hl : Fails (a ⬝ z)) (hr : Fails (b ⬝ z)) : Sound [.F0] (S ⬝ a ⬝ b ⬝ z) (a ⬝ z) := by
  intro u u' hu hf
  obtain ⟨r, rfl, hlab⟩ := follow_F0 hf
  rcases lemma2_1 ha hb hz hl hr hu with ⟨_, hd⟩ | ⟨u₁, u₂, e, _, h1, h2⟩
  · rw [hlab] at hd; cases hd
  · injection e with e1 e2
    subst e1 e2
    exact ⟨.F0 (hl.ired h1) (hr.ired h2) .nil, h1⟩

theorem sound_fork_right {a b z : Tm} (ha : Normal a) (hb : Normal b) (hz : Normal z)
    (hl : Fails (a ⬝ z)) (hr : Fails (b ⬝ z)) : Sound [.F1] (S ⬝ a ⬝ b ⬝ z) (b ⬝ z) := by
  intro u u' hu hf
  obtain ⟨l, rfl, hlab⟩ := follow_F1 hf
  rcases lemma2_1 ha hb hz hl hr hu with ⟨_, hd⟩ | ⟨u₁, u₂, e, _, h1, h2⟩
  · rw [hlab] at hd; cases hd
  · injection e with e1 e2
    subst e1 e2
    exact ⟨.F1 (hl.ired h1) (hr.ired h2) .nil, h2⟩

theorem reach_fork_left {a b z : Tm} (ha : Normal a) (hb : Normal b) (hz : Normal z)
    (hl : Fails (a ⬝ z)) (hr : Fails (b ⬝ z)) : Reach [.F0] (S ⬝ a ⬝ b ⬝ z) (a ⬝ z) :=
  ⟨_, .single (.root ha hb hz), .F0 hl hr .nil⟩

theorem reach_fork_right {a b z : Tm} (ha : Normal a) (hb : Normal b) (hz : Normal z)
    (hl : Fails (a ⬝ z)) (hr : Fails (b ⬝ z)) : Reach [.F1] (S ⬝ a ⬝ b ⬝ z) (b ⬝ z) :=
  ⟨_, .single (.root ha hb hz), .F1 hl hr .nil⟩

theorem fails_menu (lo n : Nat) {z : Tm} (hz : Normal z) (hq : inQ z = true) :
    Fails (menu lo n ⬝ z) :=
  lemma1_sealed (menu_normal n lo) hz (menu_sealed n lo) hq

/-- **Lemma 2 (1), second sentence.**  `P·z` on sealed `z` has a left exit to `G·z` and a
right exit into the menu. -/
theorem lemma2_1_P_left (m : Nat) {z : Tm} (hz : Normal z) (hs : isSealed z = true) :
    Sound [.F0] (P m ⬝ z) (G ⬝ z) ∧ Reach [.F0] (P m ⬝ z) (G ⬝ z) :=
  ⟨sound_fork_left G_normal (menu_normal m 0) hz (fails_G hz hs)
      (fails_menu 0 m hz (sealed_inQ z hs)),
   reach_fork_left G_normal (menu_normal m 0) hz (fails_G hz hs)
      (fails_menu 0 m hz (sealed_inQ z hs))⟩

theorem lemma2_1_P_right (m : Nat) {z : Tm} (hz : Normal z) (hs : isSealed z = true) :
    Sound [.F1] (P m ⬝ z) (menu 0 m ⬝ z) ∧ Reach [.F1] (P m ⬝ z) (menu 0 m ⬝ z) :=
  ⟨sound_fork_right G_normal (menu_normal m 0) hz (fails_G hz hs)
      (fails_menu 0 m hz (sealed_inQ z hs)),
   reach_fork_right G_normal (menu_normal m 0) hz (fails_G hz hs)
      (fails_menu 0 m hz (sealed_inQ z hs))⟩

/-- The sequence of left (F0) and right (F1) choices from the root of a menu of `n` entries to
its entry number `i` (Section 3: the left half has `⌊n/2⌋` entries). -/
def route (n i : Nat) : List Instr :=
  if n ≤ 1 then [] else
    if i < n / 2 then .F0 :: route (n / 2) i else .F1 :: route (n - n / 2) (i - n / 2)
termination_by n
decreasing_by all_goals omega

theorem menu_split {lo n : Nat} (hn : ¬ n ≤ 1) :
    menu lo n = pr (menu lo (n / 2)) (menu (lo + n / 2) (n - n / 2)) := by
  rw [menu]; simp [hn]

theorem menu_one {lo n : Nat} (hn : n ≤ 1) : menu lo n = K lo := by
  rw [menu]; simp [hn]

theorem route_one {n : Nat} (hn : n ≤ 1) (i : Nat) : route n i = [] := by
  rw [route]; simp [hn]

theorem route_left {n i : Nat} (hn : ¬ n ≤ 1) (h : i < n / 2) :
    route n i = .F0 :: route (n / 2) i := by
  rw [route]; simp [hn, h]

theorem route_right {n i : Nat} (hn : ¬ n ≤ 1) (h : ¬ i < n / 2) :
    route n i = .F1 :: route (n - n / 2) (i - n / 2) := by
  rw [route]; simp [hn, h]

/-- **Lemma 2 (1), third sentence.**  Each chosen menu branch reaches `Kᵢ·z`. -/
theorem lemma2_1_menu (n : Nat) : ∀ (lo i : Nat), i < n → ∀ {z : Tm}, Normal z →
    inQ z = true →
    Sound (route n i) (menu lo n ⬝ z) (K (lo + i) ⬝ z) ∧
    Reach (route n i) (menu lo n ⬝ z) (K (lo + i) ⬝ z) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro lo i hi z hz hq
    by_cases hn : n ≤ 1
    · have hi0 : i = 0 := by omega
      subst hi0
      rw [route_one hn, menu_one hn]
      exact ⟨Sound.nil _, Reach.nil _⟩
    · rw [menu_split hn]
      have fl := fails_menu lo (n / 2) hz hq
      have fr := fails_menu (lo + n / 2) (n - n / 2) hz hq
      have nl := menu_normal (n / 2) lo
      have nr := menu_normal (n - n / 2) (lo + n / 2)
      by_cases hlt : i < n / 2
      · rw [route_left hn hlt]
        obtain ⟨s, r⟩ := ih (n / 2) (by omega) lo i hlt hz hq
        exact ⟨(sound_fork_left nl nr hz fl fr).trans s,
          (reach_fork_left nl nr hz fl fr).trans r⟩
      · rw [route_right hn hlt]
        obtain ⟨s, r⟩ := ih (n - n / 2) (by omega) (lo + n / 2) (i - n / 2) (by omega) hz hq
        rw [show lo + n / 2 + (i - n / 2) = lo + i by omega] at s r
        exact ⟨(sound_fork_right nl nr hz fl fr).trans s,
          (reach_fork_right nl nr hz fl fr).trans r⟩

/-! ### Lemma 2, part 2 -/

/-- **Lemma 2 (2), first sentence.**  `D(f)·z` gives R to `f·z` when `f` fails on `z`. -/
theorem lemma2_2_D {f z : Tm} (hf : Normal f) (hz : Normal z) (hfail : Fails (f ⬝ z)) :
    Sound [.R] (D f ⬝ z) (f ⬝ z) ∧ Reach [.R] (D f ⬝ z) (f ⬝ z) := by
  refine ⟨fun u u' hu hfw => ?_, ⟨_, .single (.root .leaf hf hz), .R (.one hz) hfail .nil⟩⟩
  obtain ⟨l, rfl, hlab⟩ := follow_R hfw
  rcases row_D (μ := .plain) hf hz hfail hu with ⟨_, hd⟩ | ⟨_, u₂, e, _, h2⟩
  · rw [hlab] at hd; cases hd
  · injection e with e1 e2
    subst e1 e2
    exact ⟨.R (.one hz) (hfail.ired h2) .nil, h2⟩

theorem fails_self_D {z : Tm} (hz : Normal z) (hs : isSealed z = true) : Fails (z ⬝ D z) :=
  lemma1_sealed hz (.two .leaf hz) hs (by simp)

/-- **Lemma 2 (2), second sentence.**  `G·z` gives R to `z·D(z)` for sealed `z`: `G·z` first
becomes `D(z)·D(z)`, a redex on normal values, then `[D(z)]` applied to `z·D(z)`. -/
theorem lemma2_2_G {z : Tm} (hz : Normal z) (hs : isSealed z = true) :
    Sound [.R] (G ⬝ z) (z ⬝ D z) ∧ Reach [.R] (G ⬝ z) (z ⬝ D z) := by
  have hDz : Normal (D z) := .two .leaf hz
  have hfail := fails_self_D hz hs
  refine ⟨fun u u' hu hfw => ?_, ⟨_, ?_, .R (.one hDz) hfail .nil⟩⟩
  · obtain ⟨l, rfl, hlab⟩ := follow_R hfw
    rcases row_G (μ := .plain) hz hs hu with ⟨_, hd⟩ | ⟨_, hd⟩ | ⟨_, u₂, e, _, h2⟩
    · rw [hlab] at hd; cases hd
    · rw [hlab] at hd; cases hd
    · injection e with e1 e2
      subst e1 e2
      exact ⟨.R (.one hDz) (hfail.ired h2) .nil, h2⟩
  · exact .head (.root (.one .leaf) (.one .leaf) hz) (.single (.root .leaf hz hDz))

/-! ### Lemma 2, part 3 -/

/-- If the call `X·W` of an environment-like value ever reduces to a pair `S a b`, then `b`
fails (first paragraph of the proof of Lemma 6), for `X = P`. -/
theorem pair_fails_P (m : Nat) {W : Tm} (hW : Normal W) (hs : isSealed W = true) :
    ∀ a b, Red (P m ⬝ W) (S ⬝ a ⬝ b) → Fails b := by
  intro a b h
  rcases red_redex G_normal (menu_normal m 0) hW h with e | h'
  · injection e with e1 _; injection e1 with e2 _; cases e2
  · have hrf : RightFailing (G ⬝ W ⬝ (menu 0 m ⬝ W)) :=
      ⟨_, _, rfl, fails_menu 0 m hW (sealed_inQ W hs)⟩
    obtain ⟨l, r, e, hr⟩ := lemma5_rf hrf h'
    injection e with _ e2
    subst e2
    exact hr

/-- The same for `X = D(A)` with `A` sealed. -/
theorem pair_fails_D {A W : Tm} (hA : Normal A) (hsA : isSealed A = true) (hW : Normal W)
    (hq : inQ W = true) : ∀ a b, Red (D A ⬝ W) (S ⬝ a ⬝ b) → Fails b := by
  intro a b h
  rcases red_redex .leaf hA hW h with e | h'
  · injection e with e1 _; injection e1 with e2 _; cases e2
  · have hrf : RightFailing (S ⬝ W ⬝ (A ⬝ W)) := ⟨_, _, rfl, lemma1_sealed hA hW hsA hq⟩
    obtain ⟨l, r, e, hr⟩ := lemma5_rf hrf h'
    injection e with _ e2
    subst e2
    exact hr

theorem Env.pair_fails {k : Nat} (X : Env k) {W : Tm} (hW : Normal W)
    (hs : isSealed W = true) : ∀ a b, Red (X.tm ⬝ W) (S ⬝ a ⬝ b) → Fails b := by
  cases X with
  | base => exact pair_fails_P _ hW hs
  | cons U e i V =>
    exact pair_fails_D (.two U.tm_normal (wrapD_normal e (cellM_normal _ V.tm_normal)))
      (by simp [sealed_inQ _ U.tm_sealed]) hW (sealed_inQ W hs)

theorem Env.fails_call {k : Nat} (X : Env k) {W : Tm} (hW : Normal W) (hq : inQ W = true) :
    Fails (X.tm ⬝ W) := lemma1_sealed X.tm_normal hW X.tm_sealed hq

/-- **Lemma 2 (3).**  On an environment `X`, the path `F₀ R L` from `Kᵢ·X` reaches
`X·Mᵢ(X)`. -/
theorem lemma2_3 {k : Nat} (X : Env k) (i : Nat) :
    Sound [.F0, .R, .L] (K i ⬝ X.tm) (X.tm ⬝ cellM i X.tm) ∧
    Reach [.F0, .R, .L] (K i ⬝ X.tm) (X.tm ⬝ cellM i X.tm) := by
  have hX := X.tm_normal
  have hs := X.tm_sealed
  have hW : Normal (cellM i X.tm) := cellM_normal i hX
  have hfail : Fails (X.tm ⬝ cellM i X.tm) := X.fails_call hW (by simp)
  have hbX : Normal (br X.tm) := .one hX
  have hbbX : Normal (br (br X.tm)) := .one hbX
  have hI : Normal (br (br (tagI i))) := .one (.one (tagI_normal i))
  have fJ := fails_J i hX hs
  have fXX := fails_self_br hX hs
  have f5 : Fails (pr X.tm (br (br X.tm)) ⬝ cellM i X.tm) := fails_row5 hfail
  -- soundness of the three single instructions
  have s1 : Sound [.F0] (K i ⬝ X.tm) (J i ⬝ br X.tm) := by
    intro u u' hu hfw
    obtain ⟨r, rfl, hlab⟩ := follow_F0 hfw
    rcases row_K (μ := .plain) i hX hs hu with ⟨_, hd⟩ | ⟨_, hd⟩ | hfk
    · rw [hlab] at hd; cases hd
    · rw [hlab] at hd; cases hd
    · obtain ⟨u₁, u₂, e, _, h1, h2⟩ := hfk.plain
      injection e with e1 e2
      subst e1 e2
      exact ⟨.F0 (fJ.ired h1) (fXX.ired h2) .nil, h1⟩
  have s2 : Sound [.R] (J i ⬝ br X.tm) (pr X.tm (br (br X.tm)) ⬝ cellM i X.tm) := by
    intro u u' hu hfw
    obtain ⟨l, rfl, hlab⟩ := follow_R hfw
    rcases row_J (μ := .plain) i hX hfail hu with ⟨_, hd⟩ | ⟨_, hd⟩ | ⟨_, hd⟩ | ⟨_, hd⟩ |
      ⟨_, ⟨u₂, e, h2, _⟩ | ⟨hm, _⟩⟩
    · rw [hlab] at hd; cases hd
    · rw [hlab] at hd; cases hd
    · rw [hlab] at hd; cases hd
    · rw [hlab] at hd; cases hd
    · injection e with e1 e2
      subst e1 e2
      exact ⟨.R (.two hbX hW) (f5.ired h2) .nil, h2⟩
    · cases hm
  have s3 : Sound [.L] (pr X.tm (br (br X.tm)) ⬝ cellM i X.tm) (X.tm ⬝ cellM i X.tm) := by
    intro u u' hu hfw
    obtain ⟨r, rfl, hlab⟩ := follow_L hfw
    rcases row_L (μ := .plain) hX hW hfail (X.pair_fails hW (by simp)) hu with ⟨_, hd⟩ |
      ⟨_, ⟨u₁, e, h1, _⟩ | ⟨hm, _⟩⟩
    · rw [hlab] at hd; cases hd
    · injection e with e1 e2
      subst e1 e2
      exact ⟨.L (hfail.ired h1) (.two hbX hW) .nil, h1⟩
    · cases hm
  refine ⟨s1.trans (s2.trans s3), ?_⟩
  -- the forced contractions
  have r1 : Reach [.F0] (K i ⬝ X.tm) (J i ⬝ br X.tm) :=
    ⟨_, .head (.root (.one (J_normal i)) .leaf hX) (.single (.root (J_normal i) hX hbX)),
      .F0 fJ fXX .nil⟩
  have r2 : Reach [.R] (J i ⬝ br X.tm) (pr X.tm (br (br X.tm)) ⬝ cellM i X.tm) := by
    refine ⟨_, ?_, .R (.two hbX hW) f5 .nil⟩
    refine .head (.root B_normal hI hbX) ?_
    refine .head (.left _ (.root (.one .leaf) .leaf hbX)) ?_
    refine .head (.left _ (.root .leaf hbX hbbX)) ?_
    exact .single (.root hbbX (.two hX hbbX) hW)
  have r3 : Reach [.L] (pr X.tm (br (br X.tm)) ⬝ cellM i X.tm) (X.tm ⬝ cellM i X.tm) :=
    ⟨_, .single (.root hX hbbX hW), .L hfail (.two hbX hW) .nil⟩
  exact r1.trans (r2.trans r3)

/-! ### Lemma 2, part 4 -/

/-- The tag path: exactly `j` R steps and then F₀, from `Iⱼ·Z` to `G·Z`. -/
theorem tag_path (j : Nat) {Z : Tm} (hZ : Normal Z) (hs : isSealed Z = true) :
    Sound (List.replicate j .R ++ [.F0]) (tagI j ⬝ Z) (G ⬝ Z) ∧
    Reach (List.replicate j .R ++ [.F0]) (tagI j ⬝ Z) (G ⬝ Z) := by
  induction j with
  | zero =>
    exact ⟨sound_fork_left G_normal G_normal hZ (fails_G hZ hs) (fails_G hZ hs),
      reach_fork_left G_normal G_normal hZ (fails_G hZ hs) (fails_G hZ hs)⟩
  | succ j ih =>
    have hf : Fails (tagI j ⬝ Z) :=
      lemma1_sealed (tagI_normal j) hZ (tagI_sealed j) (sealed_inQ Z hs)
    obtain ⟨s, r⟩ := lemma2_2_D (tagI_normal j) hZ hf
    exact ⟨s.trans ih.1, r.trans ih.2⟩

/-- The count is exact: "The first F after the tag's unary steps terminates the count
uniquely."  A path with `j'` R steps followed by F₀ can only be present on a reduct of
`Iⱼ·Z` if `j' = j`. -/
theorem tag_count (j : Nat) : ∀ (j' : Nat) {Z u u' : Tm}, Normal Z → isSealed Z = true →
    IRed (tagI j ⬝ Z) u → follow (List.replicate j' .R ++ [.F0]) u = some u' → j' = j := by
  induction j with
  | zero =>
    intro j' Z u u' hZ hs hu hf
    cases j' with
    | zero => rfl
    | succ j' =>
      obtain ⟨m, hm, _⟩ := follow_append (p := [.R]) (q := List.replicate j' .R ++ [.F0])
        (by simpa [List.replicate_succ] using hf)
      obtain ⟨l, rfl, hlab⟩ := follow_R hm
      rcases row_tag_zero (μ := .plain) hZ hs hu with ⟨_, hd⟩ | hfk
      · rw [hlab] at hd; cases hd
      · obtain ⟨u₁, u₂, _, hF, _⟩ := hfk.plain
        rw [hlab] at hF; cases hF
  | succ j ih =>
    intro j' Z u u' hZ hs hu hf
    cases j' with
    | zero =>
      obtain ⟨r, rfl, hlab⟩ := follow_F0 (by simpa using hf)
      rcases row_tag_succ (μ := .plain) j hZ (sealed_inQ Z hs) hu with ⟨_, hd⟩ |
        ⟨_, u₂, _, hR, _⟩
      · rw [hlab] at hd; cases hd
      · rw [hlab] at hR; cases hR
    | succ j' =>
      obtain ⟨m, hm, hrest⟩ := follow_append (p := [.R]) (q := List.replicate j' .R ++ [.F0])
        (by simpa [List.replicate_succ] using hf)
      obtain ⟨l, rfl, hlab⟩ := follow_R hm
      rcases row_tag_succ (μ := .plain) j hZ (sealed_inQ Z hs) hu with ⟨_, hd⟩ |
        ⟨_, u₂, e, _, h2⟩
      · rw [hlab] at hd; cases hd
      · injection e with e1 e2
        subst e2
        rw [ih j' hZ hs h2 hrest]

/-- **Lemma 2 (4), first sentence.**  For sealed `W`, `Mᵢ(U)·W` gives F₀ to `Iᵢ·⟨U,W⟩`, then
exactly `i` R steps and F₀ to `G·⟨U,W⟩`. -/
theorem lemma2_4 (i : Nat) {U W : Tm} (hU : Normal U) (hW : Normal W)
    (hs : isSealed W = true) :
    Sound (.F0 :: (List.replicate i .R ++ [.F0])) (cellM i U ⬝ W) (G ⬝ pr U W) ∧
    Reach (.F0 :: (List.replicate i .R ++ [.F0])) (cellM i U ⬝ W) (G ⬝ pr U W) := by
  have hZ : Normal (pr U W) := .two hU hW
  have hsZ : isSealed (pr U W) = true := by simp [hs]
  have fI : Fails (tagI i ⬝ pr U W) :=
    lemma1_sealed (tagI_normal i) hZ (tagI_sealed i) (by simp)
  have fW : Fails (W ⬝ pr U W) := lemma1_sealed hW hZ hs (by simp)
  have s1 : Sound [.F0] (cellM i U ⬝ W) (tagI i ⬝ pr U W) := by
    intro u u' hu hfw
    obtain ⟨r, rfl, hlab⟩ := follow_F0 hfw
    rcases row_cell (μ := .plain) i hU hW hs hu with ⟨_, hd⟩ | ⟨_, hd⟩ | hfk
    · rw [hlab] at hd; cases hd
    · rw [hlab] at hd; cases hd
    · obtain ⟨u₁, u₂, e, _, h1, h2⟩ := hfk.plain
      injection e with e1 e2
      subst e1 e2
      exact ⟨.F0 (fI.ired h1) (fW.ired h2) .nil, h1⟩
  have r1 : Reach [.F0] (cellM i U ⬝ W) (tagI i ⬝ pr U W) :=
    ⟨_, .head (.root (.one (tagI_normal i)) (.one hU) hW)
      (.single (.root (tagI_normal i) hW hZ)), .F0 fI fW .nil⟩
  obtain ⟨s2, r2⟩ := tag_path i hZ hsZ
  exact ⟨s1.trans s2, r1.trans r2⟩

/-- The count in a bare cell is exact. -/
theorem lemma2_4_count (i j' : Nat) {U W u u' : Tm} (hU : Normal U) (hW : Normal W)
    (hs : isSealed W = true) (hu : IRed (cellM i U ⬝ W) u)
    (hf : follow (.F0 :: (List.replicate j' .R ++ [.F0])) u = some u') : j' = i := by
  have hZ : Normal (pr U W) := .two hU hW
  have hsZ : isSealed (pr U W) = true := by simp [hs]
  obtain ⟨m, hm, hrest⟩ := follow_append (p := [.F0]) (q := List.replicate j' .R ++ [.F0]) hf
  obtain ⟨r, rfl, hlab⟩ := follow_F0 hm
  rcases row_cell (μ := .plain) i hU hW hs hu with ⟨_, hd⟩ | ⟨_, hd⟩ | hfk
  · rw [hlab] at hd; cases hd
  · rw [hlab] at hd; cases hd
  · obtain ⟨u₁, u₂, e, _, h1, _⟩ := hfk.plain
    injection e with e1 e2
    subst e1
    exact tag_count i j' hZ hsZ h1 hrest

/-- **Lemma 2 (4), second sentence.**  If the cell has one extra D around it, consume one
additional R before the first fork. -/
theorem lemma2_4_wrapped (i : Nat) {U W : Tm} (hU : Normal U) (hW : Normal W)
    (hs : isSealed W = true) :
    Sound (.R :: .F0 :: (List.replicate i .R ++ [.F0])) (D (cellM i U) ⬝ W) (G ⬝ pr U W) ∧
    Reach (.R :: .F0 :: (List.replicate i .R ++ [.F0])) (D (cellM i U) ⬝ W) (G ⬝ pr U W) := by
  have hf : Fails (cellM i U ⬝ W) :=
    lemma1_sealed (cellM_normal i hU) hW (cellM_sealed i U) (sealed_inQ W hs)
  obtain ⟨s1, r1⟩ := lemma2_2_D (cellM_normal i hU) hW hf
  obtain ⟨s2, r2⟩ := lemma2_4 i hU hW hs
  exact ⟨s1.trans s2, r1.trans r2⟩

/-- "A cell with e=0 never starts with R, and one with e=1 must start with R": the first
label that can be read on a bare cell is F, on a wrapped cell R. -/
theorem cell_first_label (i : Nat) {U W u : Tm} (hU : Normal U) (hW : Normal W)
    (hs : isSealed W = true) :
    (IRed (cellM i U ⬝ W) u → label u ≠ .R) ∧ (IRed (D (cellM i U) ⬝ W) u → label u ≠ .F) := by
  constructor
  · intro hu hR
    rcases row_cell (μ := .plain) i hU hW hs hu with ⟨_, hd⟩ | ⟨_, hd⟩ | hfk
    · rw [hR] at hd; cases hd
    · rw [hR] at hd; cases hd
    · obtain ⟨_, _, _, hF, _⟩ := hfk.plain
      rw [hR] at hF; cases hF
  · intro hu hF
    have hf : Fails (cellM i U ⬝ W) :=
      lemma1_sealed (cellM_normal i hU) hW (cellM_sealed i U) (sealed_inQ W hs)
    rcases row_D (μ := .plain) (cellM_normal i hU) hW hf hu with ⟨_, hd⟩ | ⟨_, _, _, hR, _⟩
    · rw [hF] at hd; cases hd
    · rw [hF] at hR; cases hR

end STape
