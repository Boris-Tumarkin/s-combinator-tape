/-
Stage 5, part 2.  Where a successful path goes (Section 5, "Output": "On encoded innermost
snapshots all successful alternatives give the same crossing by Section 5").

Each lemma of Sound.lean is repeated here for derivations with recorded clause uses (`Der`),
and with the address of the node that is reached: if a route test is derived at a reduct `t` of
a known call, then the continuation test is derived at the subtree of `t` at a fixed address,
and that subtree is a reduct of the next call.  The address depends only on the call, not on
the derivation.  So every successful path through one crossing ends at the same node.

The addresses (`tagAddr`, `cellAddr`, `backAddr`, `nextAddr`, `seekAddr`, `crossAddr`) are
definitions of this formalization.  The proofs follow Sound.lean line by line.
-/
import STape.Path
import STape.Complete
namespace STape
open Tm

variable {k : Nat} {Qc : Type} {α : Type} {μ : Mode} {cl : α → List (Clause α)}
  {Q : α → Clause α → Tm → Prop}

/-! ### Addresses -/

/-- The child entered by a path instruction. -/
def Instr.dir : Instr → Bool
  | .F0 => false
  | .F1 => true
  | .R => true
  | .L => false

/-- The address reached by a path of instructions. -/
def addr (p : List Instr) : List Bool := p.map Instr.dir

theorem sub_addr_nil (t : Tm) : t.sub (addr []) = t := Tm.sub_nil t

theorem sub_addr_F0 (l r : Tm) (p : List Instr) : (l ⬝ r).sub (addr (.F0 :: p)) = l.sub (addr p) :=
  rfl

theorem sub_addr_F1 (l r : Tm) (p : List Instr) : (l ⬝ r).sub (addr (.F1 :: p)) = r.sub (addr p) :=
  rfl

/-- The address of the call `G·Z` below a tag test at `Iⱼ·Z`: `j` times right, then left. -/
def tagAddr : Nat → List Bool
  | 0 => [false]
  | j + 1 => true :: tagAddr j

/-- The address of `G·⟨V,T⟩` below a stored cell `Dᵉ(Mⱼ(V))·T`. -/
def cellAddr : Bool → Nat → List Bool
  | false, j => false :: tagAddr j
  | true, j => true :: false :: tagAddr j

/-- The address of the boundary `P·X′` below `Y·X′`: right then left at every `D` case. -/
def backAddr : Env k → List Bool
  | .base => []
  | .cons U _ _ _ => true :: false :: backAddr U

/-- The address of the boundary below the restart at `G·⟨V,T⟩`. -/
def nextAddr (V : Env k) : List Bool := true :: false :: backAddr V

/-- The address of the next boundary below the search at `Y·W`, `W = Mᵢ(X)`, for the
pointer `d`. -/
def seekAddr (i : Tag k) (X : Env k) : Env k → Ptr → List Bool
  | .base, _ => false :: true :: (cellAddr false i.idx ++ nextAddr X)
  | .cons U _ _ _, .E => true :: false :: seekAddr i X U .E
  | .cons U _ j _, .L => true :: false :: seekAddr i X U j.other
  | .cons _ e j V, .R => true :: true :: (cellAddr e j.idx ++ nextAddr V)

theorem seekAddr_base (i : Tag k) (X : Env k) (d : Ptr) :
    seekAddr i X .base d = false :: true :: (cellAddr false i.idx ++ nextAddr X) := by
  cases d <;> rfl

/-! ### The menu, the entry `Kᵢ`, tags and cells (any clause set) -/

/-- The menu path (rows 1 and 2), with the address reached. -/
theorem der_menu (n : Nat) : ∀ (lo i : Nat), i < n → ∀ {z t : Tm} {e : Ex α}, Normal z →
    inQ z = true → Rd μ (menu lo n ⬝ z) t → Der μ cl Q t (pathEx (route n i) e) →
    Rd μ (K (lo + i) ⬝ z) (t.sub (addr (route n i))) ∧
      Der μ cl Q (t.sub (addr (route n i))) e := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro lo i hi z t e hz hq ht hh
    by_cases hn : n ≤ 1
    · have hi0 : i = 0 := by omega
      subst hi0
      rw [route_one hn] at hh ⊢
      rw [menu_one hn] at ht
      rw [sub_addr_nil]
      exact ⟨ht, hh⟩
    · rcases row_menu hn hz hq ht with ⟨rfl, hd⟩ | hfs
      · by_cases hlt : i < n / 2
        · rw [route_left hn hlt] at hh
          exact absurd hh.F_label (by simp [hd])
        · rw [route_right hn hlt] at hh
          exact absurd hh.F_label (by simp [hd])
      · obtain ⟨_, u₁, u₂, rfl, _, hg⟩ := hfs
        by_cases hlt : i < n / 2
        · rw [route_left hn hlt] at hh ⊢
          obtain ⟨_, h1, h2⟩ := hh.F_app
          rw [sub_addr_F0]
          exact ih (n / 2) (by omega) lo i hlt hz hq (hg (.inr h2.u_inv)).1 h1
        · rw [route_right hn hlt] at hh ⊢
          obtain ⟨_, h1, h2⟩ := hh.F_app
          rw [sub_addr_F1]
          have e1 : lo + n / 2 + (i - n / 2) = lo + i := by omega
          have h3 := ih (n - n / 2) (by omega) (lo + n / 2) (i - n / 2) (by omega) hz hq
            (hg (.inl h1.u_inv)).2 h2
          rw [e1] at h3
          exact h3

/-- The entry `Kᵢ·X` (rows 3, 4, 5): the continuation is derived at the address left, right,
left, a reduct of `X·Mᵢ(X)`. -/
theorem der_K (i : Nat) {X t : Tm} {e : Ex α} (hX : Normal X) (hs : isSealed X = true)
    (hfail : Fails (X ⬝ cellM i X))
    (hpair : ∀ a b, Red (X ⬝ cellM i X) (S ⬝ a ⬝ b) → Fails b)
    (ht : Rd μ (K i ⬝ X) t) (hh : Der μ cl Q t (f0 (.R (.L e)))) :
    Rd μ (X ⬝ cellM i X) (t.sub [false, true, false]) ∧
      Der μ cl Q (t.sub [false, true, false]) e := by
  rcases row_K i hX hs ht with ⟨rfl, hd⟩ | ⟨rfl, hd⟩ | hfs
  · exact absurd hh.F_label (by simp [hd])
  · exact absurd hh.F_label (by simp [hd])
  · obtain ⟨_, u₁, u₂, rfl, _, hg⟩ := hfs
    obtain ⟨_, h1, h2⟩ := hh.F_app
    rcases row_J i hX hfail (hg (.inr h2.u_inv)).1 with ⟨rfl, hd⟩ | ⟨rfl, hd⟩ | ⟨rfl, hd⟩ |
        ⟨rfl, hd⟩ | ⟨_, hlast⟩
    · exact absurd h1.R_label (by simp [hd])
    · exact absurd h1.R_label (by simp [hd])
    · exact absurd h1.R_label (by simp [hd])
    · exact absurd h1.R_label (by simp [hd])
    · rcases hlast with ⟨w, rfl, hw, _⟩ | ⟨_, hb⟩
      · obtain ⟨_, h3⟩ := h1.R_app
        rcases row_L hX (cellM_normal i hX) hfail hpair hw with ⟨rfl, hd⟩ | ⟨_, hlast2⟩
        · exact absurd h3.L_label (by simp [hd])
        · rcases hlast2 with ⟨w₁, rfl, hw1, _⟩ | ⟨_, hrf⟩
          · obtain ⟨_, h4⟩ := h3.L_app
            exact ⟨hw1, h4⟩
          · exact absurd h3.L_label hrf.label_ne_L
      · exact absurd h1.R_label (by simp [hb.label])

/-- A complete tag test (rows 12, 13): the count is forced and the continuation is derived at
`tagAddr j`, a reduct of `G·Z`. -/
theorem der_tag (j : Nat) : ∀ (j' : Nat) {Z t : Tm} {e : Ex α}, Normal Z →
    isSealed Z = true → Rd μ (tagI j ⬝ Z) t → Der μ cl Q t (Rpow j' (.F e .u)) →
    j' = j ∧ Rd μ (G ⬝ Z) (t.sub (tagAddr j)) ∧ Der μ cl Q (t.sub (tagAddr j)) e := by
  induction j with
  | zero =>
    intro j' Z t e hZ hs ht hh
    rcases row_tag_zero hZ hs ht with ⟨rfl, hd⟩ | hfs
    · cases j' with
      | zero => exact absurd hh.F_label (by simp [hd])
      | succ m => exact absurd hh.R_label (by simp [hd])
    · obtain ⟨_, u₁, u₂, rfl, hlab, hg⟩ := hfs
      cases j' with
      | zero =>
        obtain ⟨_, h1, h2⟩ := hh.F_app
        exact ⟨rfl, (hg (.inr h2.u_inv)).1, h1⟩
      | succ m => exact absurd hh.R_label (by simp [hlab])
  | succ j ih =>
    intro j' Z t e hZ hs ht hh
    rcases row_tag_succ j hZ (sealed_inQ Z hs) ht with ⟨rfl, hd⟩ | hrs
    · cases j' with
      | zero => exact absurd hh.F_label (by simp [hd])
      | succ m => exact absurd hh.R_label (by simp [hd])
    · obtain ⟨_, u₂, rfl, hlab, h2⟩ := hrs
      cases j' with
      | zero => exact absurd hh.F_label (by simp [hlab])
      | succ m =>
        obtain ⟨_, h3⟩ := hh.R_app
        obtain ⟨rfl, hr, he⟩ := ih m hZ hs h2 h3
        exact ⟨rfl, hr, he⟩

/-- A bare cell `Mⱼ(V)·T` (rows 9, 11, 12, 13). -/
theorem der_bare (j j' : Nat) {V T t : Tm} {e : Ex α} (hV : Normal V) (hT : Normal T)
    (hs : isSealed T = true) (ht : Rd μ (cellM j V ⬝ T) t)
    (hh : Der μ cl Q t (bareEx j' e)) :
    j' = j ∧ Rd μ (G ⬝ pr V T) (t.sub (false :: tagAddr j)) ∧
      Der μ cl Q (t.sub (false :: tagAddr j)) e := by
  rcases row_cell j hV hT hs ht with ⟨rfl, hd⟩ | ⟨rfl, hd⟩ | hfs
  · exact absurd hh.F_label (by simp [hd])
  · exact absurd hh.F_label (by simp [hd])
  · obtain ⟨_, u₁, u₂, rfl, _, hg⟩ := hfs
    obtain ⟨_, h1, h2⟩ := hh.F_app
    exact der_tag j j' (.two hV hT) (by simp [hs]) (hg (.inr (vf_uf h2.v_inv))).1 h1

/-- A stored cell `Dᵉ(Mⱼ(V))·T` (rows 9, 10, 11). -/
theorem der_cell (b : Bool) (j j' : Nat) {V T t : Tm} {e : Ex α} (hV : Normal V)
    (hT : Normal T) (hs : isSealed T = true) (ht : Rd μ (wrapD b (cellM j V) ⬝ T) t)
    (hh : Der μ cl Q t (cellEx j' e)) :
    j' = j ∧ Rd μ (G ⬝ pr V T) (t.sub (cellAddr b j)) ∧
      Der μ cl Q (t.sub (cellAddr b j)) e := by
  cases b with
  | false =>
    rcases hh.or_inv with hb | hR
    · exact der_bare j j' hV hT hs ht hb
    · rcases row_cell j hV hT hs ht with ⟨rfl, hd⟩ | ⟨rfl, hd⟩ | ⟨_, u₁, u₂, rfl, hlab, _⟩
      · exact absurd hR.R_label (by simp [hd])
      · exact absurd hR.R_label (by simp [hd])
      · exact absurd hR.R_label (by simp [hlab])
  | true =>
    have hM := cellM_normal j hV
    rcases row_D hM hT (lemma1_sealed hM hT (cellM_sealed _ _) (sealed_inQ T hs)) ht with
        ⟨rfl, hd⟩ | hrs
    · rcases hh.or_inv with hb | hR
      · exact absurd hb.F_label (by simp [hd])
      · exact absurd hR.R_label (by simp [hd])
    · obtain ⟨_, u₂, rfl, hlab, h2⟩ := hrs
      rcases hh.or_inv with hb | hR
      · exact absurd hb.F_label (by simp [hlab])
      · obtain ⟨_, h3⟩ := hR.R_app
        exact der_bare j j' hV hT hs h2 h3

/-! ### The clauses of a machine -/

variable (M : Machine k Qc)

/-- The boundary event: the node `x` is a reduct of `P·X′`, and there the flag `Back(q,o)` is
derived by a clause of `Go(q,o)`, with the recorded fact. -/
def Machine.AtBd (μ : Mode) (Q : Fl k Qc → Clause (Fl k Qc) → Tm → Prop) (q : Qc) (o : Side)
    (X' : Env k) (x : Tm) : Prop :=
  Rd μ (P (6 * k) ⬝ X'.tm) x ∧
    ∃ c, c ∈ M.goClauses q o ∧ Q (.back q o) c x ∧ Der μ M.clauses Q x c.toEx

/-- `Back(q,o)` at a reduct of `Y·X′` (rows 17, 18, 19): the boundary is at `backAddr Y`. -/
theorem der_back {Q : Fl k Qc → Clause (Fl k Qc) → Tm → Prop} (q : Qc) (o : Side)
    (X' : Env k) : ∀ (Y : Env k) {t : Tm},
    Rd μ (Y.tm ⬝ X'.tm) t → Der μ M.clauses Q t (.flag (.back q o)) →
    M.AtBd μ Q q o X' (t.sub (backAddr Y)) := by
  intro Y
  induction Y with
  | base =>
    intro t ht hh
    obtain ⟨c, hc, hq, hcl⟩ := hh.flag_inv
    have hc' : c ∈ M.goClauses q o ++ [.R (f0 (.flag (.back q o)))] := hc
    rcases List.mem_append.mp hc' with hgo | hR
    · have e : t.sub (backAddr (Env.base : Env k)) = t := Tm.sub_nil t
      rw [e]
      exact ⟨ht, c, hgo, hq, hcl⟩
    · simp only [List.mem_singleton] at hR
      subst hR
      rcases row_P (6 * k) X'.tm_normal X'.tm_sealed ht with
          ⟨rfl, hd⟩ | ⟨_, u₁, u₂, rfl, hlab, _⟩
      · exact absurd hcl.R_label (by simp [hd])
      · exact absurd hcl.R_label (by simp [hlab])
  | cons U e j V ihU _ =>
    intro t ht hh
    obtain ⟨c, hc, hq, hcl⟩ := hh.flag_inv
    have hc' : c ∈ M.goClauses q o ++ [.R (f0 (.flag (.back q o)))] := hc
    rcases row_envD U V e j X'.tm_normal X'.tm_inQ ht with ⟨rfl, hd⟩ | hrs
    · rcases List.mem_append.mp hc' with hgo | hR
      · obtain ⟨p, r, rfl⟩ := M.goClause_F hgo
        exact absurd hcl.F_label (by simp [hd])
      · simp only [List.mem_singleton] at hR
        subst hR
        exact absurd hcl.R_label (by simp [hd])
    · obtain ⟨_, u₂, rfl, hlab, h2⟩ := hrs
      rcases List.mem_append.mp hc' with hgo | hR
      · obtain ⟨p, r, rfl⟩ := M.goClause_F hgo
        exact absurd hcl.F_label (by simp [hlab])
      · simp only [List.mem_singleton] at hR
        subst hR
        obtain ⟨_, h3⟩ := hcl.R_app
        rcases row_envFork U V e j X'.tm_normal X'.tm_inQ h2 with ⟨rfl, hd⟩ | hfs
        · exact absurd h3.F_label (by simp [hd])
        · obtain ⟨_, w₁, w₂, rfl, _, hg⟩ := hfs
          obtain ⟨_, h4, h5⟩ := h3.F_app
          exact ihU (hg (.inr h5.u_inv)).1 h4

/-- `Next = R(f₀(Back(q′,o′)))` at a reduct of `G·Z`, `Z = ⟨V,T⟩` (rows 15, 16): the boundary
is at `nextAddr V`. -/
theorem der_next {Q : Fl k Qc → Clause (Fl k Qc) → Tm → Prop} (q' : Qc) (o' : Side)
    (V X' : Env k) {T t : Tm} (hT : Normal T) (hs : isSealed T = true)
    (hX' : X'.tm = D (pr V.tm T)) (ht : Rd μ (G ⬝ pr V.tm T) t)
    (hh : Der μ M.clauses Q t (.R (f0 (.flag (.back q' o'))))) :
    M.AtBd μ Q q' o' X' (t.sub (nextAddr V)) := by
  rcases row15_restartG V hT ht with ⟨rfl, hd⟩ | ⟨rfl, hd⟩ | hrs
  · exact absurd hh.R_label (by simp [hd])
  · exact absurd hh.R_label (by simp [hd])
  · obtain ⟨_, u₂, rfl, _, h2⟩ := hrs
    obtain ⟨_, h3⟩ := hh.R_app
    rcases row16_restartFork V hT hs h2 with ⟨rfl, hd⟩ | hfs
    · exact absurd h3.F_label (by simp [hd])
    · obtain ⟨_, w₁, w₂, rfl, _, hg⟩ := hfs
      obtain ⟨_, h4, h5⟩ := h3.F_app
      have hr1 := (hg (.inr h5.u_inv)).1
      rw [← hX'] at hr1
      exact der_back M q' o' X' V hr1 h4

/-- **The search**, with the address of the next boundary.  A derived `Seekᵢ(d)` at a reduct
of `Y·W`, `W = Mᵢ(X)`, certifies the search result `Y.find d`, and the boundary event of the
successor control happens at `seekAddr i X Y d`, a reduct of `P·X′`. -/
theorem der_seek {Q : Fl k Qc → Clause (Fl k Qc) → Tm → Prop} (q : Qc) (o : Side)
    (X : Env k) (i : Tag k) : ∀ (Y : Env k) (d : Ptr) {t : Tm},
    Rd μ (Y.tm ⬝ cellM i.idx X.tm) t → Der μ M.clauses Q t (.flag (.seek q o i d)) →
    (Y.find d).ptrOK i.other ∧ (M.delta q ((Y.find d).read M.blank)).1 = i.sym ∧
    M.AtBd μ Q (M.delta q ((Y.find d).read M.blank)).2 (M.pop q).opp (X.cross i (Y.find d))
      (t.sub (seekAddr i X Y d)) := by
  have hW : Normal (cellM i.idx X.tm) := cellM_normal _ X.tm_normal
  have hDW : Normal (D (cellM i.idx X.tm)) := .two .leaf hW
  intro Y
  induction Y with
  | base =>
    intro d t ht hh
    obtain ⟨c, hc, _, hcl⟩ := hh.flag_inv
    rcases row_P (6 * k) hW (cellM_sealed _ _) ht with ⟨rfl, hd⟩ | hfs
    · rcases M.mem_seek hc with rfl | ⟨_, _, rfl⟩
      · exact absurd hcl.R_label (by simp [hd])
      · exact absurd hcl.F_label (by simp [hd])
    · obtain ⟨_, u₁, u₂, rfl, hlab, hg⟩ := hfs
      rcases M.mem_seek hc with rfl | ⟨hE, hw, rfl⟩
      · exact absurd hcl.R_label (by simp [hlab])
      · obtain ⟨_, h1, h2⟩ := hcl.F_app
        rcases row_G hW (cellM_sealed _ _) (hg (.inr h2.u_inv)).1 with
            ⟨rfl, hd⟩ | ⟨rfl, hd⟩ | hrs
        · exact absurd h1.R_label (by simp [hd])
        · exact absurd h1.R_label (by simp [hd])
        · obtain ⟨_, w, rfl, _, hw2⟩ := hrs
          obtain ⟨_, h3⟩ := h1.R_app
          obtain ⟨_, hr1, he1⟩ :=
            der_cell false i.idx i.idx X.tm_normal hDW (by simp) hw2 h3
          have h4 := der_next M _ _ X (.cons X true i X) hDW (by simp) rfl hr1 he1
          refine ⟨hE, hw, ?_⟩
          rw [seekAddr_base, Tm.sub_false, Tm.sub_true, Tm.sub_append]
          exact h4
  | cons U e j V ihU _ =>
    intro d t ht hh
    have hC := Env.cellTm_normal e j V
    obtain ⟨c, hc, _, hcl⟩ := hh.flag_inv
    rcases row_envD U V e j hW (cellM_inQ _ _) ht with ⟨rfl, hd⟩ | hrs
    · rcases M.mem_seek hc with rfl | ⟨_, _, rfl⟩
      · exact absurd hcl.R_label (by simp [hd])
      · exact absurd hcl.F_label (by simp [hd])
    · obtain ⟨_, u₂, rfl, hlab, h2⟩ := hrs
      rcases M.mem_seek hc with rfl | ⟨_, _, rfl⟩
      · obtain ⟨_, h3⟩ := hcl.R_app
        obtain ⟨c', hc', _, hcl'⟩ := h3.flag_inv
        -- the fork `A·W` below the R
        rcases rd_redex U.tm_normal hC hW h2 with rfl | h2'
        · have hd := label_redex U.tm_normal hC hW
          cases d with
          | E =>
            rw [M.mem_fork_E hc'] at hcl'
            exact absurd hcl'.F_label (by simp [hd])
          | L =>
            obtain ⟨j', rfl⟩ := M.mem_fork_L hc'
            exact absurd hcl'.F_label (by simp [hd])
          | R =>
            obtain ⟨j', _, _, rfl⟩ := M.mem_fork_R hc'
            exact absurd hcl'.F_label (by simp [hd])
        · have hfU : Fails (U.tm ⬝ cellM i.idx X.tm) := U.fails_call hW (cellM_inQ _ _)
          have hfC : Fails (Env.cellTm e j V ⬝ cellM i.idx X.tm) :=
            lemma1_sealed hC hW (Env.cellTm_sealed e j V) (cellM_inQ _ _)
          cases d with
          | E =>
            rw [M.mem_fork_E hc'] at hcl'
            obtain ⟨w₁, w₂, rfl, _, hg⟩ := pos_fork hfU hfC h2'
            obtain ⟨_, h4, h5⟩ := hcl'.F_app
            exact ihU .E (hg (.inr h5.u_inv)).1 h4
          | L =>
            obtain ⟨j', rfl⟩ := M.mem_fork_L hc'
            obtain ⟨w₁, w₂, rfl, hr1, hr2⟩ := fork2 U X V i.idx e j.idx h2' hcl'.to_holds
            obtain ⟨_, h4, h5⟩ := hcl'.F_app
            obtain ⟨hj, _⟩ :=
              der_cell e j.idx j'.idx V.tm_normal hW (cellM_sealed _ _) hr2 h5
            have hj' : j' = j := Tag.idx_inj hj
            subst hj'
            exact ihU j'.other hr1 h4
          | R =>
            obtain ⟨j', hb, hw, rfl⟩ := M.mem_fork_R hc'
            obtain ⟨w₁, w₂, rfl, _, hg⟩ := pos_fork hfU hfC h2'
            obtain ⟨_, h4, h5⟩ := hcl'.F_app
            obtain ⟨hj, hr1, he1⟩ :=
              der_cell e j.idx j'.idx V.tm_normal hW (cellM_sealed _ _) (hg (.inl h4.u_inv)).2 h5
            have hj' : j' = j := Tag.idx_inj hj
            subst hj'
            have h6 := der_next M _ _ V (.cons V false i X) hW (cellM_sealed _ _) rfl hr1 he1
            refine ⟨hb.symm, hw, ?_⟩
            have ea : seekAddr i X (.cons U e j' V) .R =
                true :: true :: (cellAddr e j'.idx ++ nextAddr V) := rfl
            rw [ea, Tm.sub_true, Tm.sub_true, Tm.sub_append]
            exact h6
      · exact absurd hcl.F_label (by simp [hlab])

/-! ### One crossing -/

theorem Found.ptr_of_ptrOK {a : Ptr} {f : Found k} (h : f.ptrOK a) : a = f.ptr := by
  cases f <;> exact h

/-- The menu entry that certifies a crossing is unique: it is `M.entry q o X`. -/
theorem Machine.entry_unique {q : Qc} {o : Side} {X : Env k} {i : Tag k}
    (hi : i.tail ≠ M.d0 q o) (hptr : (X.find (M.d0 q o).toPtr).ptrOK i.other)
    (hw : (M.delta q ((X.find (M.d0 q o).toPtr).read M.blank)).1 = i.sym) :
    i = M.entry q o X := by
  obtain ⟨s, tl, ot⟩ := i
  have h1 : tl = (M.d0 q o).opp := by
    revert hi
    cases tl <;> cases M.d0 q o <;> simp [Side.opp]
  have h2 : ot = (X.find (M.d0 q o).toPtr).ptr := Found.ptr_of_ptrOK hptr
  have h3 : (M.delta q ((X.find (M.d0 q o).toPtr).read M.blank)).1 = s := hw
  subst h1 h2 h3
  rfl

/-- The address of the next boundary below the boundary `P·X` at control `q` and
orientation `o`: into the menu, along the route of the entry, through `Kᵢ`, then the search. -/
def Machine.crossAddr (q : Qc) (o : Side) (X : Env k) : List Bool :=
  true :: (addr (route (6 * k) (M.entry q o X).idx) ++
    ([false, true, false] ++ seekAddr (M.entry q o X) X X (M.d0 q o).toPtr))

/-- **One crossing: every successful path ends at the same node.**  Let `t` be a reduct of
the boundary `P·X` and let `Go(q,o)` be derived at `t` for a nonhalting control `q`.  Then the
flag `Back(q′,o′)` of the machine's successor control is derived, by a clause of `Go(q′,o′)`,
at the subtree of `t` at the address `M.crossAddr q o X`, and that subtree is a reduct of the
next boundary `P·X′`, where `X′` is the environment of Lemma 3.  The address does not depend
on the derivation. -/
theorem der_cross {Q : Fl k Qc → Clause (Fl k Qc) → Tm → Prop} {q : Qc} {o : Side}
    {X : Env k} {t : Tm} (hq : M.halts q = false) (ht : Rd μ (P (6 * k) ⬝ X.tm) t)
    (hh : Der μ M.clauses Q t (.flag (.go q o))) :
    M.AtBd μ Q (M.delta q ((X.find (M.d0 q o).toPtr).read M.blank)).2 (M.pop q).opp
      (X.cross (M.entry q o X) (X.find (M.d0 q o).toPtr)) (t.sub (M.crossAddr q o X)) := by
  obtain ⟨c, hc, _, hcl⟩ := hh.flag_inv
  have hc' : c ∈ M.goClauses q o := hc
  simp only [Machine.goClauses, hq, Bool.false_eq_true, ite_false, List.mem_map,
    List.mem_filter, decide_eq_true_eq] at hc'
  obtain ⟨i, ⟨_, hi⟩, rfl⟩ := hc'
  have hW : Normal (cellM i.idx X.tm) := cellM_normal _ X.tm_normal
  rcases row01_boundary X ht with ⟨rfl, hd⟩ | hfs
  · exact absurd hcl.F_label (by simp [hd])
  · obtain ⟨_, u₁, u₂, rfl, _, hg⟩ := hfs
    obtain ⟨_, h1, h2⟩ := hcl.F_app
    obtain ⟨hr1, he1⟩ :=
      der_menu (6 * k) 0 i.idx i.idx_lt X.tm_normal X.tm_inQ (hg (.inl h1.u_inv)).2 h2
    rw [Nat.zero_add] at hr1
    obtain ⟨hr2, he2⟩ := der_K i.idx X.tm_normal X.tm_sealed
      (X.fails_call hW (cellM_inQ _ _)) (X.pair_fails hW (cellM_sealed _ _)) hr1 he1
    obtain ⟨hptr, hw, h3⟩ := der_seek M q o X i X (M.d0 q o).toPtr hr2 he2
    have hi' : i = M.entry q o X := M.entry_unique hi hptr hw
    subst hi'
    rw [Machine.crossAddr, Tm.sub_true, Tm.sub_append, Tm.sub_append]
    exact h3

end STape
