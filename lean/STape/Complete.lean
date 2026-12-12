/-
Stage 3, part 4.  Existence of witnesses (Section 7.5), for both detectors at once.

For a halting run, each compatible route is developed by innermost contractions only.  At a
one-branch fork the unused call is left untouched; each such call is a normal pair applied to
a normal value, so it passes the guard `u` (IR).  At the bare-cell fork the untouched right
child passes `v` (IR+).  For the logical L search the right tag test is developed just to its
terminal fork, leaving both `G` calls there untouched.  At the last boundary `P·X` is
contracted once and both arms are left unopened.

Every builder lemma has the form: given a reduct `m` of the call at the end of a route on
which the continuation test `e` holds, there is an innermost reduct of the position on which
the whole route test holds.
-/
import STape.Sound
namespace STape
open Tm

variable {k : Nat} {Qc : Type} {α : Type} {μ : Mode} {cl : α → List (Clause α)}
  {Q : α → Clause α → Tm → Prop}

/-! ### Certificates

`Cert μ cl Q t e` is a derivation of the test `e` at `t` in which every label is justified by
permanent facts: at an F both children fail, at an R the left child is normal and the right
child fails, at an L the left child fails and the right child is normal.  A certificate
implies that the detector's test holds.  In plain mode it survives every innermost step
("each successful test is permanent", Section 5).

The parameter `Q` records an extra fact `Q n c x` at every use of a clause `c` for a named
flag `n` at a node `x`.  The halting theorems use the trivial record `NoQ`; the output
reading (Reader.lean) records what is certified below the next boundary. -/

inductive Cert (μ : Mode) (cl : α → List (Clause α)) (Q : α → Clause α → Tm → Prop) :
    Tm → Ex α → Prop
  | u {t : Tm} : uf μ t = true → Cert μ cl Q t .u
  | v {t : Tm} : vf μ t = true → Cert μ cl Q t .v
  | flag {t : Tm} {n : α} {c : Clause α} : c ∈ cl n → Q n c t → Cert μ cl Q t c.toEx →
      Cert μ cl Q t (.flag n)
  | F {l r : Tm} {p q : Ex α} : Fails l → Fails r → Cert μ cl Q l p → Cert μ cl Q r q →
      Cert μ cl Q (l ⬝ r) (.F p q)
  | R {l r : Tm} {p : Ex α} : Normal l → Fails r → Cert μ cl Q r p → Cert μ cl Q (l ⬝ r) (.R p)
  | L {l r : Tm} {p : Ex α} : Fails l → Normal r → Cert μ cl Q l p → Cert μ cl Q (l ⬝ r) (.L p)
  | orL {t : Tm} {p q : Ex α} : Cert μ cl Q t p → Cert μ cl Q t (.or p q)
  | orR {t : Tm} {p q : Ex α} : Cert μ cl Q t q → Cert μ cl Q t (.or p q)

/-- The trivial record. -/
def NoQ : α → Clause α → Tm → Prop := fun _ _ _ => True

/-- Nothing is recorded at a clause other than `F(u,u)`. -/
def BdOnly (Q : α → Clause α → Tm → Prop) : Prop := ∀ n c x, c ≠ .F .u .u → Q n c x

theorem bdOnly_noQ : BdOnly (NoQ : α → Clause α → Tm → Prop) := fun _ _ _ _ => trivial

theorem pathEx_f0_ne_u (p : List Instr) (e : Ex α) : pathEx p (f0 e) ≠ .u := by
  cases p with
  | nil => simp [pathEx, f0]
  | cons i p => cases i <;> simp [pathEx, f0, f1]

/-- A certified test holds. -/
theorem Cert.holds {t : Tm} {e : Ex α} (h : Cert μ cl Q t e) : holds μ cl t e = true := by
  induction h with
  | u h => rw [holds_u]; exact h
  | v h => rw [holds_v]; exact h
  | flag hc _ _ ih => exact holds_flag.mpr ⟨_, hc, ih⟩
  | F hl hr _ _ ih1 ih2 =>
    exact holds_F_app.mpr ⟨label_eq_F.mpr ⟨hl.not_normal, hr.not_normal⟩, ih1, ih2⟩
  | R hl hr _ ih => exact holds_R_app.mpr ⟨label_eq_R.mpr ⟨hl, hr.not_normal⟩, ih⟩
  | L hl hr _ ih => exact holds_L_app.mpr ⟨label_eq_L.mpr ⟨hl.not_normal, hr⟩, ih⟩
  | orL _ ih => exact holds_or.mpr (.inl ih)
  | orR _ ih => exact holds_or.mpr (.inr ih)

/-- In plain mode a certificate survives an innermost step, if the recorded facts do. -/
theorem Cert.istep (hQ : ∀ n c x x', Q n c x → IStep x x' → Q n c x') {t t' : Tm} {e : Ex α}
    (h : Cert .plain cl Q t e) (hs : IStep t t') : Cert .plain cl Q t' e := by
  induction h generalizing t' with
  | u _ => exact .u rfl
  | v _ => exact .v rfl
  | flag hc hq _ ih => exact .flag hc (hQ _ _ _ _ hq hs) (ih hs)
  | F hl hr hp hq ih1 ih2 =>
    cases hs with
    | root ha hb _ => exact (hl.not_normal (.two ha hb)).elim
    | left _ h' => exact .F (hl.ired (.single h')) hr (ih1 h') hq
    | right _ h' => exact .F hl (hr.ired (.single h')) hp (ih2 h')
  | R hl hr hp ih =>
    cases hs with
    | root _ _ hc => exact (hr.not_normal hc).elim
    | left _ h' => exact (hl.no_istep _ h').elim
    | right _ h' => exact .R hl (hr.ired (.single h')) (ih h')
  | L hl hr hp ih =>
    cases hs with
    | root ha hb _ => exact (hl.not_normal (.two ha hb)).elim
    | left _ h' => exact .L (hl.ired (.single h')) hr (ih h')
    | right _ h' => exact (hr.no_istep _ h').elim
  | orL _ ih => exact .orL (ih hs)
  | orR _ ih => exact .orR (ih hs)

/-- In plain mode a certificate survives every finite innermost reduction. -/
theorem Cert.ired (hQ : ∀ n c x x', Q n c x → IStep x x' → Q n c x') {t t' : Tm} {e : Ex α}
    (h : Cert .plain cl Q t e) (hs : IRed t t') : Cert .plain cl Q t' e :=
  Star.preserve (P := fun t => Cert .plain cl Q t e) (fun _ _ hs h => h.istep hQ hs) hs h

/-! ### Untouched calls pass the guards -/

/-- A normal pair. -/
def NPair (t : Tm) : Prop := ∃ a b, t = S ⬝ a ⬝ b ∧ Normal a ∧ Normal b

theorem NPair.normal {t : Tm} (h : NPair t) : Normal t := by
  obtain ⟨a, b, rfl, ha, hb⟩ := h
  exact .two ha hb

theorem NPair.arity {t : Tm} (h : NPair t) : arity t = some 2 := by
  obtain ⟨a, b, rfl, ha, hb⟩ := h
  exact ha.arity_pair hb

/-- An untouched call of a normal pair on a normal value passes the guard `u`: it is an
innermost redex. -/
theorem uf_call (μ : Mode) {f z : Tm} (hf : NPair f) (hz : Normal z) : uf μ (f ⬝ z) = true := by
  obtain ⟨a, b, rfl, ha, hb⟩ := hf
  cases μ
  · rfl
  · exact IR_redex ha hb hz

theorem G_pair : NPair G := ⟨_, _, rfl, .one .leaf, .one .leaf⟩

theorem D_pair {a : Tm} (ha : Normal a) : NPair (D a) := ⟨_, _, rfl, .leaf, ha⟩

theorem cellM_pair (i : Nat) {X : Tm} (hX : Normal X) : NPair (cellM i X) :=
  ⟨_, _, rfl, .one (tagI_normal i), .one hX⟩

theorem wrapD_pair (e : Bool) {C : Tm} (hC : NPair C) : NPair (wrapD e C) := by
  cases e
  · exact hC
  · exact D_pair hC.normal

theorem menu_pair (lo n : Nat) : NPair (menu lo n) := by
  by_cases hn : n ≤ 1
  · rw [menu_one hn]
    exact ⟨_, _, rfl, .one (J_normal lo), .leaf⟩
  · rw [menu_split hn]
    exact ⟨_, _, rfl, menu_normal _ _, menu_normal _ _⟩

theorem Env.tm_pair : ∀ (X : Env k), NPair X.tm
  | .base => ⟨_, _, rfl, G_normal, menu_normal _ _⟩
  | .cons U e j V => D_pair (.two U.tm_normal (Env.cellTm_normal e j V))

/-- The untouched right child `T·⟨V,T⟩` of a bare-cell fork passes the guard `v` (IR+), when
`V` and `T` are normal pairs and the first field of `T` is `S` or a bracket (Section 7.1,
item 2). -/
theorem vf_cell_arm (μ : Mode) {V T : Tm} (hV : NPair V) (hT : NPair T)
    (hfT : first T = some 0 ∨ first T = some 1) : vf μ (T ⬝ pr V T) = true := by
  cases μ
  · rfl
  · have hZ : Normal (pr V T) := .two hV.normal hT.normal
    have hIR : IR (T ⬝ pr V T) = true := by
      obtain ⟨a, b, rfl, ha, hb⟩ := hT
      exact IR_redex ha hb hZ
    have h1 : arity (pr V T) = some 2 := hV.normal.arity_pair hT.normal
    have h2 : first (pr V T) = some 2 := (first_pr hV.normal hT.normal).trans hV.arity
    show IRp (T ⬝ pr V T) = true
    simp only [IRp, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    exact ⟨⟨⟨hIR, h1⟩, hfT⟩, h2⟩

/-! ### Builders for the local positions (any clause set) -/

/-- A one-branch fork: develop the left call, leave the right call untouched. -/
theorem build_fork_left {a b z m : Tm} {e : Ex α} (ha : Normal a) (hb : Normal b)
    (hz : Normal z) (hl : Fails (a ⬝ z)) (hr : Fails (b ⬝ z)) (hu : uf μ (b ⬝ z) = true)
    (hm : IRed (a ⬝ z) m) (he : Cert μ cl Q m e) :
    ∃ t, IRed (S ⬝ a ⬝ b ⬝ z) t ∧ Cert μ cl Q t (.F e .u) :=
  ⟨m ⬝ (b ⬝ z), .head (.root ha hb hz) (IRed.app hm .refl),
    .F (hl.ired hm) hr he (.u hu)⟩

/-- A one-branch fork: develop the right call, leave the left call untouched. -/
theorem build_fork_right {a b z m : Tm} {e : Ex α} (ha : Normal a) (hb : Normal b)
    (hz : Normal z) (hl : Fails (a ⬝ z)) (hr : Fails (b ⬝ z)) (hu : uf μ (a ⬝ z) = true)
    (hm : IRed (b ⬝ z) m) (he : Cert μ cl Q m e) :
    ∃ t, IRed (S ⬝ a ⬝ b ⬝ z) t ∧ Cert μ cl Q t (.F .u e) :=
  ⟨a ⬝ z ⬝ m, .head (.root ha hb hz) (IRed.app .refl hm),
    .F hl (hr.ired hm) (.u hu) he⟩

/-- The exit R of `D(f)·z → [z](f·z)`. -/
theorem build_D {f z m : Tm} {e : Ex α} (hf : Normal f) (hz : Normal z)
    (hfail : Fails (f ⬝ z)) (hm : IRed (f ⬝ z) m) (he : Cert μ cl Q m e) :
    ∃ t, IRed (D f ⬝ z) t ∧ Cert μ cl Q t (.R e) :=
  ⟨S ⬝ z ⬝ m, .head (.root .leaf hf hz) (IRed.app .refl hm),
    .R (.one hz) (hfail.ired hm) he⟩

/-- The exit R of `G·z → D(z)·D(z) → [D(z)](z·D(z))`. -/
theorem build_G {z m : Tm} {e : Ex α} (hz : Normal z) (hs : isSealed z = true)
    (hm : IRed (z ⬝ D z) m) (he : Cert μ cl Q m e) :
    ∃ t, IRed (G ⬝ z) t ∧ Cert μ cl Q t (.R e) := by
  obtain ⟨t, ht, hh⟩ :=
    build_D (μ := μ) (cl := cl) hz (.two .leaf hz) (fails_self_D hz hs) hm he
  exact ⟨t, .head (.root (.one .leaf) (.one .leaf) hz) ht, hh⟩

/-- The menu route to `Kᵢ·z`; every unused arm is an untouched menu call. -/
theorem build_menu (n : Nat) : ∀ (lo i : Nat), i < n → ∀ {z m : Tm} {e : Ex α}, Normal z →
    inQ z = true → IRed (K (lo + i) ⬝ z) m → Cert μ cl Q m e →
    ∃ t, IRed (menu lo n ⬝ z) t ∧ Cert μ cl Q t (pathEx (route n i) e) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro lo i hi z m e hz hq hm he
    by_cases hn : n ≤ 1
    · have hi0 : i = 0 := by omega
      subst hi0
      rw [route_one hn, menu_one hn]
      exact ⟨m, hm, he⟩
    · rw [menu_split hn]
      have hfl := fails_menu lo (n / 2) hz hq
      have hfr := fails_menu (lo + n / 2) (n - n / 2) hz hq
      by_cases hlt : i < n / 2
      · rw [route_left hn hlt]
        obtain ⟨t₁, ht1, hh1⟩ := ih (n / 2) (by omega) lo i hlt hz hq hm he
        exact build_fork_left (menu_normal _ _) (menu_normal _ _) hz hfl hfr
          (uf_call μ (menu_pair _ _) hz) ht1 hh1
      · rw [route_right hn hlt]
        have e1 : lo + n / 2 + (i - n / 2) = lo + i := by omega
        obtain ⟨t₁, ht1, hh1⟩ := ih (n - n / 2) (by omega) (lo + n / 2) (i - n / 2)
          (by omega) hz hq (by rw [e1]; exact hm) he
        exact build_fork_right (menu_normal _ _) (menu_normal _ _) hz hfl hfr
          (uf_call μ (menu_pair _ _) hz) ht1 hh1

/-- The entry `Kᵢ·X`: the route `F₀ R L` to `X·Mᵢ(X)`; the unused arm is the untouched call
`X·[X]`. -/
theorem build_K (i : Nat) {X m : Tm} {e : Ex α} (hX : NPair X) (hs : isSealed X = true)
    (hfail : Fails (X ⬝ cellM i X)) (hm : IRed (X ⬝ cellM i X) m)
    (he : Cert μ cl Q m e) :
    ∃ t, IRed (K i ⬝ X) t ∧ Cert μ cl Q t (f0 (.R (.L e))) := by
  have hXn := hX.normal
  have hW : Normal (cellM i X) := cellM_normal i hXn
  have hbX : Normal (br X) := .one hXn
  have hbbX : Normal (br (br X)) := .one hbX
  have hI : Normal (br (br (tagI i))) := .one (.one (tagI_normal i))
  have f5 : Fails (pr X (br (br X)) ⬝ cellM i X) := fails_row5 hfail
  -- the L stage
  have rL : IRed (pr X (br (br X)) ⬝ cellM i X) (m ⬝ pr (br X) (cellM i X)) :=
    .head (.root hXn hbbX hW) (IRed.app hm .refl)
  have hL : Cert μ cl Q (m ⬝ pr (br X) (cellM i X)) (.L e) :=
    .L (hfail.ired hm) (.two hbX hW) he
  -- the R stage
  have rJ : IRed (J i ⬝ br X) (pr (br X) (cellM i X) ⬝ (m ⬝ pr (br X) (cellM i X))) := by
    refine .head (.root B_normal hI hbX) ?_
    refine .head (.left _ (.root (.one .leaf) .leaf hbX)) ?_
    refine .head (.left _ (.root .leaf hbX hbbX)) ?_
    exact .head (.root hbbX (.two hXn hbbX) hW) (IRed.app .refl rL)
  have hR : Cert μ cl Q (pr (br X) (cellM i X) ⬝ (m ⬝ pr (br X) (cellM i X))) (.R (.L e)) :=
    .R (.two hbX hW) (f5.ired rL) hL
  -- the fork
  obtain ⟨t, ht, hh⟩ := build_fork_left (μ := μ) (cl := cl) (J_normal i) hXn hbX
    (fails_J i hXn hs) (fails_self_br hXn hs) (uf_call μ hX hbX) rJ hR
  exact ⟨t, .head (.root (.one (J_normal i)) .leaf hXn) ht, hh⟩

/-- The tag test `Rʲ(F(e,u))` at `Iⱼ·Z`; at the terminal fork the right `G` call is left
untouched. -/
theorem build_tag (j : Nat) {Z m : Tm} {e : Ex α} (hZ : Normal Z) (hs : isSealed Z = true)
    (hm : IRed (G ⬝ Z) m) (he : Cert μ cl Q m e) :
    ∃ t, IRed (tagI j ⬝ Z) t ∧ Cert μ cl Q t (Rpow j (.F e .u)) := by
  induction j with
  | zero =>
    exact build_fork_left G_normal G_normal hZ (fails_G hZ hs) (fails_G hZ hs)
      (uf_call μ G_pair hZ) hm he
  | succ j ih =>
    obtain ⟨t₁, ht1, hh1⟩ := ih
    exact build_D (tagI_normal j) hZ
      (lemma1_sealed (tagI_normal j) hZ (tagI_sealed j) (sealed_inQ Z hs)) ht1 hh1

/-- A bare cell `Mⱼ(V)·T`: the untouched right child `T·⟨V,T⟩` must pass `v`. -/
theorem build_bare (j : Nat) {V T m : Tm} {e : Ex α} (hV : Normal V) (hT : Normal T)
    (hs : isSealed T = true) (hv : vf μ (T ⬝ pr V T) = true) (hm : IRed (G ⬝ pr V T) m)
    (he : Cert μ cl Q m e) :
    ∃ t, IRed (cellM j V ⬝ T) t ∧ Cert μ cl Q t (bareEx j e) := by
  have hZ : Normal (pr V T) := .two hV hT
  have hsZ : isSealed (pr V T) = true := by simp [hs]
  obtain ⟨t₁, ht1, hh1⟩ := build_tag (μ := μ) (cl := cl) j hZ hsZ hm he
  have hfl : Fails (tagI j ⬝ pr V T) :=
    lemma1_sealed (tagI_normal j) hZ (tagI_sealed j) (sealed_inQ _ hsZ)
  have hfr : Fails (T ⬝ pr V T) := lemma1_sealed hT hZ hs (sealed_inQ _ hsZ)
  refine ⟨t₁ ⬝ (T ⬝ pr V T), ?_, ?_⟩
  · exact .head (.root (.one (tagI_normal j)) (.one hV) hT)
      (.head (.root (tagI_normal j) hT hZ) (IRed.app ht1 .refl))
  · exact .F (hfl.ired ht1) hfr hh1 (.v hv)

/-- A stored cell `Dᵉ(Mⱼ(V))·T`. -/
theorem build_cell (b : Bool) (j : Nat) {V T m : Tm} {e : Ex α} (hV : Normal V)
    (hT : Normal T) (hs : isSealed T = true) (hv : vf μ (T ⬝ pr V T) = true)
    (hm : IRed (G ⬝ pr V T) m) (he : Cert μ cl Q m e) :
    ∃ t, IRed (wrapD b (cellM j V) ⬝ T) t ∧ Cert μ cl Q t (cellEx j e) := by
  obtain ⟨t₁, ht1, hh1⟩ := build_bare (μ := μ) (cl := cl) j hV hT hs hv hm he
  cases b with
  | false => exact ⟨t₁, ht1, .orL hh1⟩
  | true =>
    have hM := cellM_normal j hV
    obtain ⟨t₂, ht2, hh2⟩ := build_D (μ := μ) (cl := cl) hM hT
      (lemma1_sealed hM hT (cellM_sealed _ _) (sealed_inQ T hs)) ht1 hh1
    exact ⟨t₂, ht2, .orR hh2⟩

/-! ### Builders for a machine -/

theorem Side.opp_ne (s : Side) : s.opp ≠ s := by cases s <;> simp [Side.opp]

/-- The remaining pointer of a search result: `E` at the base, the tail pointer `b` at a
cell. -/
def Found.ptr : Found k → Ptr
  | .base => .E
  | .cell j _ => j.tail.toPtr

theorem Found.ptrOK_ptr (f : Found k) : f.ptrOK f.ptr := by cases f <;> rfl

variable (M : Machine k Qc)

/-- The unique menu entry `(w,t,a)` that can certify the crossing at control `q`, orientation
`o` and environment `X` (Section 5): `t` is opposite the popped side, the search fixes the
read symbol and the remaining pointer `a`, the transition fixes the write `w`. -/
def Machine.entry (q : Qc) (o : Side) (X : Env k) : Tag k :=
  ⟨(M.delta q ((X.find (M.d0 q o).toPtr).read M.blank)).1, (M.d0 q o).opp,
    (X.find (M.d0 q o).toPtr).ptr⟩

/-- `Back(q,o)` from an older environment `Y`: R then F₀ at every `D` case, down to the
boundary `P·X′`; each unused arm is an untouched stored-cell call. -/
theorem build_back {Q : Fl k Qc → Clause (Fl k Qc) → Tm → Prop} (hQ : BdOnly Q) (q : Qc)
    (o : Side) (X' : Env k) : ∀ (Y : Env k) {m : Tm},
    IRed (P (6 * k) ⬝ X'.tm) m → Cert μ M.clauses Q m (.flag (.back q o)) →
    ∃ t, IRed (Y.tm ⬝ X'.tm) t ∧ Cert μ M.clauses Q t (.flag (.back q o)) := by
  intro Y
  induction Y with
  | base =>
    intro m hm he
    exact ⟨m, hm, he⟩
  | cons U e j V ihU _ =>
    intro m hm he
    obtain ⟨t₁, ht1, hh1⟩ := ihU hm he
    have hC := Env.cellTm_normal e j V
    obtain ⟨t₂, ht2, hh2⟩ := build_fork_left (μ := μ) (cl := M.clauses) U.tm_normal hC
      X'.tm_normal (U.fails_call X'.tm_normal X'.tm_inQ)
      (lemma1_sealed hC X'.tm_normal (Env.cellTm_sealed e j V) X'.tm_inQ)
      (uf_call μ (wrapD_pair e (cellM_pair _ V.tm_normal)) X'.tm_normal) ht1 hh1
    obtain ⟨t₃, ht3, hh3⟩ := build_D (μ := μ) (cl := M.clauses) (.two U.tm_normal hC)
      X'.tm_normal
      (lemma1_sealed (.two U.tm_normal hC) X'.tm_normal (by simp [sealed_inQ _ U.tm_sealed])
        X'.tm_inQ) ht2 hh2
    exact ⟨t₃, ht3, .flag (c := .R (f0 (.flag (.back q o))))
      (List.mem_append_right _ (List.mem_singleton.mpr rfl)) (hQ _ _ _ (by simp)) hh3⟩

/-- `Next = R(f₀(Back(q′,o′)))` at `G·Z`, `Z = ⟨V,T⟩`: the exit from `G`, the fork `Z·D(Z)`
with the call `T·D(Z)` left untouched, then `Back` from `V` to the new boundary. -/
theorem build_next {Q : Fl k Qc → Clause (Fl k Qc) → Tm → Prop} (hQ : BdOnly Q) (q' : Qc)
    (o' : Side) (V X' : Env k) {T m : Tm} (hT : NPair T)
    (hs : isSealed T = true) (hX' : X'.tm = D (pr V.tm T))
    (hm : IRed (P (6 * k) ⬝ X'.tm) m)
    (he : Cert μ M.clauses Q m (.flag (.back q' o'))) :
    ∃ t, IRed (G ⬝ pr V.tm T) t ∧ Cert μ M.clauses Q t (.R (f0 (.flag (.back q' o')))) := by
  have hTn := hT.normal
  have hZ : Normal (pr V.tm T) := .two V.tm_normal hTn
  have hDZ : Normal (D (pr V.tm T)) := .two .leaf hZ
  obtain ⟨t₁, ht1, hh1⟩ := build_back (μ := μ) M hQ q' o' X' V hm he
  rw [hX'] at ht1
  obtain ⟨t₂, ht2, hh2⟩ := build_fork_left (μ := μ) (cl := M.clauses) V.tm_normal hTn hDZ
    (V.fails_call hDZ (by simp)) (lemma1_sealed hTn hDZ hs (by simp)) (uf_call μ hT hDZ)
    ht1 hh1
  exact build_G hZ (by simp) ht2 hh2

/-- **The search**, constructively: if the search result `Y.find d` passes the pointer and
write checks and `Back` of the successor control is certified at an innermost reduct of the
next boundary, then `Y·W` has an innermost reduct on which `Seekᵢ(d)` is certified. -/
theorem build_seek {Q : Fl k Qc → Clause (Fl k Qc) → Tm → Prop} (hQ : BdOnly Q) (q : Qc)
    (o : Side) (X : Env k) (i : Tag k) : ∀ (Y : Env k) (d : Ptr)
    {m : Tm}, (Y.find d).ptrOK i.other →
    (M.delta q ((Y.find d).read M.blank)).1 = i.sym →
    IRed (P (6 * k) ⬝ (X.cross i (Y.find d)).tm) m →
    Cert μ M.clauses Q m
      (.flag (.back (M.delta q ((Y.find d).read M.blank)).2 (M.pop q).opp)) →
    ∃ t, IRed (Y.tm ⬝ cellM i.idx X.tm) t ∧ Cert μ M.clauses Q t (.flag (.seek q o i d)) := by
  have hWp : NPair (cellM i.idx X.tm) := cellM_pair _ X.tm_normal
  have hW := hWp.normal
  have hDWp : NPair (D (cellM i.idx X.tm)) := D_pair hW
  intro Y
  induction Y with
  | base =>
    intro d m hptr hw hm he
    have hE : i.other = .E := hptr
    have hw' : (M.delta q M.blank).1 = i.sym := hw
    -- the restart from `G·⟨X,D(W)⟩`
    obtain ⟨t₁, ht1, hh1⟩ :=
      build_next (μ := μ) M hQ _ _ X (.cons X true i X) hDWp (by simp) rfl hm he
    -- the offered cell `W·D(W)`
    obtain ⟨t₂, ht2, hh2⟩ := build_cell (μ := μ) (cl := M.clauses) false i.idx X.tm_normal
      hDWp.normal (by simp) (vf_cell_arm μ X.tm_pair hDWp (.inl (first_pr .leaf hW))) ht1 hh1
    -- the empty exit `G·W`
    obtain ⟨t₃, ht3, hh3⟩ :=
      build_G (μ := μ) (cl := M.clauses) hW (cellM_sealed _ _) ht2 hh2
    -- the fork of `P·W`, the menu call left untouched
    obtain ⟨t₄, ht4, hh4⟩ := build_fork_left (μ := μ) (cl := M.clauses) G_normal
      (menu_normal _ _) hW (fails_G hW (cellM_sealed _ _)) (fails_menu 0 _ hW (cellM_inQ _ _))
      (uf_call μ (menu_pair _ _) hW) ht3 hh3
    refine ⟨t₄, ht4, .flag (c := .F (.R (cellEx i.idx (M.nextEx q M.blank))) .u) ?_
      (hQ _ _ _ (by simp)) hh4⟩
    simp [Machine.clauses, hE, hw']
  | cons U e j V ihU _ =>
    intro d m hptr hw hm he
    have hC := Env.cellTm_normal e j V
    have hCp : NPair (Env.cellTm e j V) := wrapD_pair e (cellM_pair _ V.tm_normal)
    have hfU : Fails (U.tm ⬝ cellM i.idx X.tm) := U.fails_call hW (cellM_inQ _ _)
    have hfC : Fails (Env.cellTm e j V ⬝ cellM i.idx X.tm) :=
      lemma1_sealed hC hW (Env.cellTm_sealed e j V) (cellM_inQ _ _)
    have hfA : Fails (pr U.tm (Env.cellTm e j V) ⬝ cellM i.idx X.tm) :=
      lemma1_sealed (.two U.tm_normal hC) hW (by simp [sealed_inQ _ U.tm_sealed])
        (cellM_inQ _ _)
    -- it suffices to build the fork `A·W` below the R of `D(A)·W`
    suffices hfork : ∃ t, IRed (pr U.tm (Env.cellTm e j V) ⬝ cellM i.idx X.tm) t ∧
        Cert μ M.clauses Q t (.flag (.fork q o i d)) by
      obtain ⟨t₁, ht1, hh1⟩ := hfork
      obtain ⟨t₂, ht2, hh2⟩ :=
        build_D (μ := μ) (cl := M.clauses) (.two U.tm_normal hC) hW hfA ht1 hh1
      exact ⟨t₂, ht2, .flag (c := .R (.flag (.fork q o i d))) (by simp [Machine.clauses])
        (hQ _ _ _ (by simp)) hh2⟩
    cases d with
    | E =>
      obtain ⟨t₁, ht1, hh1⟩ := ihU .E hptr hw hm he
      obtain ⟨t₂, ht2, hh2⟩ := build_fork_left (μ := μ) (cl := M.clauses) U.tm_normal hC hW
        hfU hfC (uf_call μ hCp hW) ht1 hh1
      exact ⟨t₂, ht2, .flag (c := .F (.flag (.seek q o i .E)) .u) (by simp [Machine.clauses])
        (hQ _ _ _ (by simp)) hh2⟩
    | L =>
      -- develop the left search, and independently the right tag test to its terminal fork
      obtain ⟨t₁, ht1, hh1⟩ := ihU j.other hptr hw hm he
      obtain ⟨t₂, ht2, hh2⟩ := build_cell (μ := μ) (cl := M.clauses) (Q := Q) (e := .u) e j.idx
        V.tm_normal hW (cellM_sealed _ _)
        (vf_cell_arm μ V.tm_pair hWp (.inr (first_cellM _ X.tm_normal))) .refl
        (.u (uf_call μ G_pair (.two V.tm_normal hW)))
      refine ⟨t₁ ⬝ t₂, .head (.root U.tm_normal hC hW) (IRed.app ht1 ht2),
        .flag (c := .F (.flag (.seek q o i j.other)) (cellEx j.idx .u)) ?_
          (hQ _ _ _ (by simp)) (.F (hfU.ired ht1) (hfC.ired ht2) hh1 hh2)⟩
      simp only [Machine.clauses, List.mem_map]
      exact ⟨j, mem_allTags j, rfl⟩
    | R =>
      obtain ⟨t₁, ht1, hh1⟩ := build_next (μ := μ) M hQ _ _ V (.cons V false i X) hWp
        (cellM_sealed _ _) rfl hm he
      obtain ⟨t₂, ht2, hh2⟩ := build_cell (μ := μ) (cl := M.clauses) e j.idx V.tm_normal hW
        (cellM_sealed _ _) (vf_cell_arm μ V.tm_pair hWp (.inr (first_cellM _ X.tm_normal)))
        ht1 hh1
      obtain ⟨t₃, ht3, hh3⟩ := build_fork_right (μ := μ) (cl := M.clauses) U.tm_normal hC hW
        hfU hfC (uf_call μ U.tm_pair hW) ht2 hh2
      refine ⟨t₃, ht3, .flag (c := .F .u (cellEx j.idx (M.nextEx q j.sym))) ?_
        (hQ _ _ _ (by simp [cellEx])) hh3⟩
      simp only [Machine.clauses, List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨j, ⟨mem_allTags j, hptr.symm, hw⟩, rfl⟩

/-- **One certified crossing**, constructively: from a certified `Back` of the successor
control at an innermost reduct of the next boundary `P·X′`, an innermost reduct of `P·X` on
which `Go(q,o)` is certified. -/
theorem build_cross {Q : Fl k Qc → Clause (Fl k Qc) → Tm → Prop} (hQ : BdOnly Q) (q : Qc)
    (o : Side) (X : Env k) (hq : M.halts q = false) {m : Tm}
    (hm : IRed (P (6 * k) ⬝ (X.cross (M.entry q o X) (X.find (M.d0 q o).toPtr)).tm) m)
    (he : Cert μ M.clauses Q m
      (.flag (.back (M.delta q ((X.find (M.d0 q o).toPtr).read M.blank)).2 (M.pop q).opp))) :
    ∃ t, IRed (P (6 * k) ⬝ X.tm) t ∧ Cert μ M.clauses Q t (.flag (.go q o)) := by
  have hi : (M.entry q o X).tail ≠ M.d0 q o := Side.opp_ne _
  have hptr : (X.find (M.d0 q o).toPtr).ptrOK (M.entry q o X).other := Found.ptrOK_ptr _
  have hw : (M.delta q ((X.find (M.d0 q o).toPtr).read M.blank)).1 = (M.entry q o X).sym :=
    rfl
  have hW : Normal (cellM (M.entry q o X).idx X.tm) := cellM_normal _ X.tm_normal
  obtain ⟨t₁, ht1, hh1⟩ :=
    build_seek (μ := μ) M hQ q o X (M.entry q o X) X (M.d0 q o).toPtr hptr hw hm he
  obtain ⟨t₂, ht2, hh2⟩ := build_K (μ := μ) (cl := M.clauses) (M.entry q o X).idx X.tm_pair
    X.tm_sealed (X.fails_call hW (cellM_inQ _ _)) ht1 hh1
  obtain ⟨t₃, ht3, hh3⟩ := build_menu (μ := μ) (cl := M.clauses) (6 * k) 0
    (M.entry q o X).idx (M.entry q o X).idx_lt X.tm_normal X.tm_inQ
    (by rw [Nat.zero_add]; exact ht2) hh2
  obtain ⟨t₄, ht4, hh4⟩ := build_fork_right (μ := μ) (cl := M.clauses) G_normal
    (menu_normal _ _) X.tm_normal (fails_G X.tm_normal X.tm_sealed)
    (fails_menu 0 _ X.tm_normal X.tm_inQ) (uf_call μ G_pair X.tm_normal) ht3 hh3
  refine ⟨t₄, ht4, .flag (c := .F .u (pathEx (route (6 * k) (M.entry q o X).idx)
    (f0 (.R (.L (.flag (.seek q o (M.entry q o X) (M.d0 q o).toPtr))))))) ?_
    (hQ _ _ _ (by simp [pathEx_f0_ne_u])) hh4⟩
  show _ ∈ M.goClauses q o
  simp only [Machine.goClauses, hq, Bool.false_eq_true, ite_false, List.mem_map,
    List.mem_filter, decide_eq_true_eq]
  exact ⟨M.entry q o X, ⟨mem_allTags _, hi⟩, rfl⟩

/-! ### Existence of witnesses -/

/-- **Existence of witnesses at a boundary** (Section 7.5), in both modes: if the machine
halts from the configuration represented by `q`, `o`, `X`, then `P·X` has an innermost reduct
on which `Go(q,o)` holds. -/
theorem complete_go (μ : Mode) {c : Cfg k Qc} (h : M.HaltsFrom c) : ∀ (q : Qc) (o : Side)
    (X : Env k), c = cfgOf q o X →
    ∃ t, IRed (P (6 * k) ⬝ X.tm) t ∧ Cert μ M.clauses NoQ t (.flag (.go q o)) := by
  induction h with
  | halt hq =>
    intro q o X hc
    subst hc
    rw [cfgOf_q] at hq
    -- at the last boundary contract `P·X` once and leave both arms unopened
    refine ⟨G ⬝ X.tm ⬝ (menu 0 (6 * k) ⬝ X.tm),
      .single (.root G_normal (menu_normal _ _) X.tm_normal),
      .flag (c := .F .u .u) ?_ trivial (.F (fails_G X.tm_normal X.tm_sealed)
        (fails_menu 0 _ X.tm_normal X.tm_inQ) (.u (uf_call μ G_pair X.tm_normal))
        (.u (uf_call μ (menu_pair _ _) X.tm_normal)))⟩
    show _ ∈ M.goClauses q o
    simp [Machine.goClauses, hq]
  | step hq _ ih =>
    intro q o X hc
    subst hc
    rw [cfgOf_q] at hq
    have hi : (M.entry q o X).tail ≠ M.d0 q o := Side.opp_ne _
    have hptr : (X.find (M.d0 q o).toPtr).ptrOK (M.entry q o X).other := Found.ptrOK_ptr _
    have hw : (M.delta q ((X.find (M.d0 q o).toPtr).read M.blank)).1 = (M.entry q o X).sym :=
      rfl
    obtain ⟨m, hm, he⟩ := ih _ _ _ (cross_cfg M q o X _ hi hptr hw).symm
    -- the certified `Go` of the successor control is also a certified `Back`
    have he' : Cert μ M.clauses NoQ m
        (.flag (.back (M.delta q ((X.find (M.d0 q o).toPtr).read M.blank)).2 (M.pop q).opp)) := by
      cases he with
      | flag hc _ hcl => exact .flag (List.mem_append_left _ hc) trivial hcl
    exact build_cross M bdOnly_noQ q o X hq hm he'

/-- **Existence of witnesses** (Section 7.5): if the machine halts on `w`, some finite
innermost reduct of the start term `E(w)` is accepted, by H (`μ = .plain`) and by H⁺
(`μ = .guarded`).  The witness is built by innermost contractions only, "including for a
machine initially halted". -/
theorem complete (μ : Mode) (q0 : Qc) (w : List (Fin k)) (h : M.HaltsFrom ⟨q0, [], w⟩) :
    ∃ t, IRed (encode w) t ∧ M.accepts μ q0 t = true := by
  obtain ⟨t, ht, hh⟩ := complete_go M μ h q0 .R (encodeEnv w) (cfgOf_encode q0 w).symm
  exact ⟨t, ht, hh.holds⟩

/-- The plain witness is permanent: every further innermost reduct of it is accepted by H
("every certified prefix survives further innermost steps", Section 5). -/
theorem complete_permanent (q0 : Qc) (w : List (Fin k)) (h : M.HaltsFrom ⟨q0, [], w⟩) :
    ∃ t, IRed (encode w) t ∧ ∀ t', IRed t t' → M.accepts .plain q0 t' = true := by
  obtain ⟨t, ht, hh⟩ := complete_go M .plain h q0 .R (encodeEnv w) (cfgOf_encode q0 w).symm
  exact ⟨t, ht, fun t' ht' => (hh.ired (fun _ _ _ _ h _ => h) ht').holds⟩

end STape
