/-
Stage 3, part 3.  Soundness of both detectors (Section 5 for H on innermost reducts,
Section 7.4 for H⁺ on arbitrary reducts).

Every lemma is stated for both modes at once (`μ : Mode`): `Rd μ` is innermost reduction and
the guards `u`, `v` are void for `μ = .plain`; `Rd μ` is unrestricted reduction and the guards
are IR, IR+ for `μ = .guarded`.  The proof is the induction "down the finite derivation of
the flags" of Section 7.4: at each entered reader position the row of the stage table
(Rows.lean, Rows19.lean) says that the tested child is a reduct of the indicated call.
The two-branch fork of the logical L search uses Lemma 6 (`fork2`).
-/
import STape.Lemma6
import STape.Rows19
namespace STape
open Tm

variable {k : Nat} {Qc : Type} {α : Type} {μ : Mode} {cl : α → List (Clause α)}

/-! ### The menu, the entry `Kᵢ`, tags and cells (any clause set) -/

/-- The menu path: a successful `f_b₁(…f_bₕ(e)…)` at a reduct of `menu·z` puts `e` at a reduct
of `Kᵢ·z` (rows 1 and 2). -/
theorem sound_menu (n : Nat) : ∀ (lo i : Nat), i < n → ∀ {z t : Tm} {e : Ex α}, Normal z →
    inQ z = true → Rd μ (menu lo n ⬝ z) t → holds μ cl t (pathEx (route n i) e) = true →
    ∃ t', t'.size ≤ t.size ∧ Rd μ (K (lo + i) ⬝ z) t' ∧ holds μ cl t' e = true := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro lo i hi z t e hz hq ht hh
    by_cases hn : n ≤ 1
    · have hi0 : i = 0 := by omega
      subst hi0
      rw [route_one hn] at hh
      rw [menu_one hn] at ht
      exact ⟨t, Nat.le_refl _, ht, hh⟩
    · rcases row_menu hn hz hq ht with ⟨rfl, hd⟩ | hfs
      · by_cases hlt : i < n / 2
        · rw [route_left hn hlt] at hh
          exact absurd (holds_F_label hh) (by simp [hd])
        · rw [route_right hn hlt] at hh
          exact absurd (holds_F_label hh) (by simp [hd])
      · obtain ⟨_, u₁, u₂, rfl, _, hg⟩ := hfs
        by_cases hlt : i < n / 2
        · rw [route_left hn hlt] at hh
          obtain ⟨_, h1, h2⟩ := holds_F_app.mp hh
          rw [holds_u] at h2
          obtain ⟨t', hs, hr, he⟩ := ih (n / 2) (by omega) lo i hlt hz hq (hg (.inr h2)).1 h1
          exact ⟨t', by simp only [Tm.size]; omega, hr, he⟩
        · rw [route_right hn hlt] at hh
          obtain ⟨_, h1, h2⟩ := holds_F_app.mp hh
          rw [holds_u] at h1
          obtain ⟨t', hs, hr, he⟩ := ih (n - n / 2) (by omega) (lo + n / 2) (i - n / 2)
            (by omega) hz hq (hg (.inl h1)).2 h2
          have e1 : lo + n / 2 + (i - n / 2) = lo + i := by omega
          rw [e1] at hr
          exact ⟨t', by simp only [Tm.size]; omega, hr, he⟩

/-- The entry `Kᵢ·X`: a successful `f₀(R(L(e)))` puts `e` at a reduct of `X·Mᵢ(X)`
(rows 3, 4, 5). -/
theorem sound_K (i : Nat) {X t : Tm} {e : Ex α} (hX : Normal X) (hs : isSealed X = true)
    (hfail : Fails (X ⬝ cellM i X))
    (hpair : ∀ a b, Red (X ⬝ cellM i X) (S ⬝ a ⬝ b) → Fails b)
    (ht : Rd μ (K i ⬝ X) t) (hh : holds μ cl t (f0 (.R (.L e))) = true) :
    ∃ t', t'.size < t.size ∧ Rd μ (X ⬝ cellM i X) t' ∧ holds μ cl t' e = true := by
  rcases row_K i hX hs ht with ⟨rfl, hd⟩ | ⟨rfl, hd⟩ | hfs
  · exact absurd (holds_F_label hh) (by simp [hd])
  · exact absurd (holds_F_label hh) (by simp [hd])
  · obtain ⟨_, u₁, u₂, rfl, _, hg⟩ := hfs
    obtain ⟨_, h1, h2⟩ := holds_F_app.mp hh
    rw [holds_u] at h2
    rcases row_J i hX hfail (hg (.inr h2)).1 with ⟨rfl, hd⟩ | ⟨rfl, hd⟩ | ⟨rfl, hd⟩ |
        ⟨rfl, hd⟩ | ⟨_, hlast⟩
    · exact absurd (holds_R_label h1) (by simp [hd])
    · exact absurd (holds_R_label h1) (by simp [hd])
    · exact absurd (holds_R_label h1) (by simp [hd])
    · exact absurd (holds_R_label h1) (by simp [hd])
    · rcases hlast with ⟨w, rfl, hw, _⟩ | ⟨_, hb⟩
      · obtain ⟨_, h3⟩ := holds_R_app.mp h1
        rcases row_L hX (cellM_normal i hX) hfail hpair hw with ⟨rfl, hd⟩ | ⟨_, hlast2⟩
        · exact absurd (holds_L_label h3) (by simp [hd])
        · rcases hlast2 with ⟨w₁, rfl, hw1, _⟩ | ⟨_, hrf⟩
          · obtain ⟨_, h4⟩ := holds_L_app.mp h3
            exact ⟨w₁, by simp only [Tm.size]; omega, hw1, h4⟩
          · exact absurd (holds_L_label h3) hrf.label_ne_L
      · exact absurd (holds_R_label h1) (by simp [hb.label])

/-- A complete tag test has the unique count `j`: a successful `Rʲ′(F(e,u))` at a reduct of
`Iⱼ·Z` forces `j′ = j` and puts `e` at a reduct of `G·Z` (rows 12, 13). -/
theorem sound_tag (j : Nat) : ∀ (j' : Nat) {Z t : Tm} {e : Ex α}, Normal Z →
    isSealed Z = true → Rd μ (tagI j ⬝ Z) t → holds μ cl t (Rpow j' (.F e .u)) = true →
    j' = j ∧ ∃ t', t'.size < t.size ∧ Rd μ (G ⬝ Z) t' ∧ holds μ cl t' e = true := by
  induction j with
  | zero =>
    intro j' Z t e hZ hs ht hh
    rcases row_tag_zero hZ hs ht with ⟨rfl, hd⟩ | hfs
    · cases j' with
      | zero => exact absurd (holds_F_label hh) (by simp [hd])
      | succ m => exact absurd (holds_R_label hh) (by simp [hd])
    · obtain ⟨_, u₁, u₂, rfl, hlab, hg⟩ := hfs
      cases j' with
      | zero =>
        obtain ⟨_, h1, h2⟩ := holds_F_app.mp hh
        rw [holds_u] at h2
        exact ⟨rfl, u₁, by simp only [Tm.size]; omega, (hg (.inr h2)).1, h1⟩
      | succ m => exact absurd (holds_R_label hh) (by simp [hlab])
  | succ j ih =>
    intro j' Z t e hZ hs ht hh
    rcases row_tag_succ j hZ (sealed_inQ Z hs) ht with ⟨rfl, hd⟩ | hrs
    · cases j' with
      | zero => exact absurd (holds_F_label hh) (by simp [hd])
      | succ m => exact absurd (holds_R_label hh) (by simp [hd])
    · obtain ⟨_, u₂, rfl, hlab, h2⟩ := hrs
      cases j' with
      | zero => exact absurd (holds_F_label hh) (by simp [hlab])
      | succ m =>
        obtain ⟨_, h3⟩ := holds_R_app.mp hh
        obtain ⟨rfl, t', hsz, hr, he⟩ := ih m hZ hs h2 h3
        exact ⟨rfl, t', by simp only [Tm.size]; omega, hr, he⟩

/-- A bare cell `Mⱼ(V)·T` on a sealed argument: a successful `Bareⱼ′(e)` forces `j′ = j` and
puts `e` at a reduct of `G·⟨V,T⟩` (rows 9, 11, 12, 13). -/
theorem sound_bare (j j' : Nat) {V T t : Tm} {e : Ex α} (hV : Normal V) (hT : Normal T)
    (hs : isSealed T = true) (ht : Rd μ (cellM j V ⬝ T) t)
    (hh : holds μ cl t (bareEx j' e) = true) :
    j' = j ∧ ∃ t', t'.size < t.size ∧ Rd μ (G ⬝ pr V T) t' ∧ holds μ cl t' e = true := by
  rcases row_cell j hV hT hs ht with ⟨rfl, hd⟩ | ⟨rfl, hd⟩ | hfs
  · exact absurd (holds_F_label hh) (by simp [hd])
  · exact absurd (holds_F_label hh) (by simp [hd])
  · obtain ⟨_, u₁, u₂, rfl, _, hg⟩ := hfs
    obtain ⟨_, h1, h2⟩ := holds_F_app.mp hh
    rw [holds_v] at h2
    obtain ⟨rfl, t', hsz, hr, he⟩ :=
      sound_tag j j' (.two hV hT) (by simp [hs]) (hg (.inr (vf_uf h2))).1 h1
    exact ⟨rfl, t', by simp only [Tm.size]; omega, hr, he⟩

/-- A stored cell `Dᵉ(Mⱼ(V))·T`: a successful `Cellⱼ′(e)` forces `j′ = j` and puts `e` at a
reduct of `G·⟨V,T⟩` (rows 9, 10, 11). -/
theorem sound_cell (b : Bool) (j j' : Nat) {V T t : Tm} {e : Ex α} (hV : Normal V)
    (hT : Normal T) (hs : isSealed T = true) (ht : Rd μ (wrapD b (cellM j V) ⬝ T) t)
    (hh : holds μ cl t (cellEx j' e) = true) :
    j' = j ∧ ∃ t', t'.size < t.size ∧ Rd μ (G ⬝ pr V T) t' ∧ holds μ cl t' e = true := by
  simp only [cellEx] at hh
  cases b with
  | false =>
    rcases holds_or.mp hh with hb | hR
    · exact sound_bare j j' hV hT hs ht hb
    · rcases row_cell j hV hT hs ht with ⟨rfl, hd⟩ | ⟨rfl, hd⟩ | ⟨_, u₁, u₂, rfl, hlab, _⟩
      · exact absurd (holds_R_label hR) (by simp [hd])
      · exact absurd (holds_R_label hR) (by simp [hd])
      · exact absurd (holds_R_label hR) (by simp [hlab])
  | true =>
    have hM := cellM_normal j hV
    rcases row_D hM hT (lemma1_sealed hM hT (cellM_sealed _ _) (sealed_inQ T hs)) ht with
        ⟨rfl, hd⟩ | hrs
    · rcases holds_or.mp hh with hb | hR
      · exact absurd (holds_F_label hb) (by simp [hd])
      · exact absurd (holds_R_label hR) (by simp [hd])
    · obtain ⟨_, u₂, rfl, hlab, h2⟩ := hrs
      rcases holds_or.mp hh with hb | hR
      · exact absurd (holds_F_label hb) (by simp [hlab])
      · obtain ⟨_, h3⟩ := holds_R_app.mp hR
        obtain ⟨rfl, t', hsz, hr, he⟩ := sound_bare j j' hV hT hs h2 h3
        exact ⟨rfl, t', by simp only [Tm.size]; omega, hr, he⟩

/-! ### The clauses of a machine -/

namespace Machine
variable (M : Machine k Qc) {q : Qc} {o : Side} {i : Tag k} {d : Ptr} {c : Clause (Fl k Qc)}

/-- Every clause of `Go` starts with the label test F. -/
theorem goClause_F (hc : c ∈ M.goClauses q o) : ∃ p r, c = .F p r := by
  unfold Machine.goClauses at hc
  split at hc
  · simp only [List.mem_singleton] at hc
    exact ⟨_, _, hc⟩
  · simp only [List.mem_map] at hc
    obtain ⟨i, _, rfl⟩ := hc
    exact ⟨_, _, rfl⟩

theorem mem_seek (h : c ∈ M.clauses (.seek q o i d)) :
    c = .R (.flag (.fork q o i d)) ∨
    (i.other = .E ∧ (M.delta q M.blank).1 = i.sym ∧
      c = .F (.R (cellEx i.idx (M.nextEx q M.blank))) .u) := by
  simp only [Machine.clauses, List.mem_cons] at h
  rcases h with h | h
  · exact .inl h
  · split at h
    · rename_i hcond
      simp only [List.mem_singleton] at h
      exact .inr ⟨hcond.1, hcond.2, h⟩
    · cases h

theorem mem_fork_E (h : c ∈ M.clauses (.fork q o i .E)) :
    c = .F (.flag (.seek q o i .E)) .u := by
  simpa [Machine.clauses] using h

theorem mem_fork_L (h : c ∈ M.clauses (.fork q o i .L)) :
    ∃ j : Tag k, c = .F (.flag (.seek q o i j.other)) (cellEx j.idx .u) := by
  simp only [Machine.clauses, List.mem_map] at h
  obtain ⟨j, _, rfl⟩ := h
  exact ⟨j, rfl⟩

theorem mem_fork_R (h : c ∈ M.clauses (.fork q o i .R)) :
    ∃ j : Tag k, j.tail.toPtr = i.other ∧ (M.delta q j.sym).1 = i.sym ∧
      c = .F .u (cellEx j.idx (M.nextEx q j.sym)) := by
  simp only [Machine.clauses, List.mem_map, List.mem_filter, decide_eq_true_eq] at h
  obtain ⟨j, ⟨_, h1, h2⟩, rfl⟩ := h
  exact ⟨j, h1, h2, rfl⟩

end Machine

variable (M : Machine k Qc)

/-! ### Restart -/

/-- `Back(q,o)` at a reduct of `Y·X′`, for an older environment `Y`: the search goes through R
followed by F₀ at every `D` case and stops precisely at the F of `P` (rows 17, 18, 19). -/
theorem sound_back (q : Qc) (o : Side) (X' : Env k) : ∀ (Y : Env k) {t : Tm},
    Rd μ (Y.tm ⬝ X'.tm) t → holds μ M.clauses t (.flag (.back q o)) = true →
    ∃ t', t'.size ≤ t.size ∧ Rd μ (P (6 * k) ⬝ X'.tm) t' ∧
      holds μ M.clauses t' (.flag (.go q o)) = true := by
  intro Y
  induction Y with
  | base =>
    intro t ht hh
    obtain ⟨c, hc, hcl⟩ := holds_flag.mp hh
    have hc' : c ∈ M.goClauses q o ++ [.R (f0 (.flag (.back q o)))] := hc
    rcases List.mem_append.mp hc' with hgo | hR
    · exact ⟨t, Nat.le_refl _, ht, holds_flag.mpr ⟨c, hgo, hcl⟩⟩
    · simp only [List.mem_singleton] at hR
      subst hR
      rcases row_P (6 * k) X'.tm_normal X'.tm_sealed ht with ⟨rfl, hd⟩ | ⟨_, u₁, u₂, rfl, hlab, _⟩
      · exact absurd (holds_R_label hcl) (by simp [hd])
      · exact absurd (holds_R_label hcl) (by simp [hlab])
  | cons U e j V ihU _ =>
    intro t ht hh
    obtain ⟨c, hc, hcl⟩ := holds_flag.mp hh
    have hc' : c ∈ M.goClauses q o ++ [.R (f0 (.flag (.back q o)))] := hc
    rcases row_envD U V e j X'.tm_normal X'.tm_inQ ht with ⟨rfl, hd⟩ | hrs
    · rcases List.mem_append.mp hc' with hgo | hR
      · obtain ⟨p, r, rfl⟩ := M.goClause_F hgo
        exact absurd (holds_F_label hcl) (by simp [hd])
      · simp only [List.mem_singleton] at hR
        subst hR
        exact absurd (holds_R_label hcl) (by simp [hd])
    · obtain ⟨_, u₂, rfl, hlab, h2⟩ := hrs
      rcases List.mem_append.mp hc' with hgo | hR
      · obtain ⟨p, r, rfl⟩ := M.goClause_F hgo
        exact absurd (holds_F_label hcl) (by simp [hlab])
      · simp only [List.mem_singleton] at hR
        subst hR
        obtain ⟨_, h3⟩ := holds_R_app.mp hcl
        rcases row_envFork U V e j X'.tm_normal X'.tm_inQ h2 with ⟨rfl, hd⟩ | hfs
        · exact absurd (holds_F_label h3) (by simp [hd])
        · obtain ⟨_, w₁, w₂, rfl, _, hg⟩ := hfs
          obtain ⟨_, h4, h5⟩ := holds_F_app.mp h3
          rw [holds_u] at h5
          obtain ⟨t', hsz, hr, hgo⟩ := ihU (hg (.inr h5)).1 h4
          exact ⟨t', by simp only [Tm.size]; omega, hr, hgo⟩

/-- `Next = R(f₀(Back(q′,o′)))` at a reduct of `G·Z`, `Z = ⟨V,T⟩`: the R is the exit from `G`,
followed by the new environment fork; `Back` then finds the boundary `P·X′` with
`X′ = D(Z)` (rows 15, 16, then `sound_back`). -/
theorem sound_next (q' : Qc) (o' : Side) (V X' : Env k) {T t : Tm} (hT : Normal T)
    (hs : isSealed T = true) (hX' : X'.tm = D (pr V.tm T)) (ht : Rd μ (G ⬝ pr V.tm T) t)
    (hh : holds μ M.clauses t (.R (f0 (.flag (.back q' o')))) = true) :
    ∃ t', t'.size < t.size ∧ Rd μ (P (6 * k) ⬝ X'.tm) t' ∧
      holds μ M.clauses t' (.flag (.go q' o')) = true := by
  rcases row15_restartG V hT ht with ⟨rfl, hd⟩ | ⟨rfl, hd⟩ | hrs
  · exact absurd (holds_R_label hh) (by simp [hd])
  · exact absurd (holds_R_label hh) (by simp [hd])
  · obtain ⟨_, u₂, rfl, _, h2⟩ := hrs
    obtain ⟨_, h3⟩ := holds_R_app.mp hh
    rcases row16_restartFork V hT hs h2 with ⟨rfl, hd⟩ | hfs
    · exact absurd (holds_F_label h3) (by simp [hd])
    · obtain ⟨_, w₁, w₂, rfl, _, hg⟩ := hfs
      obtain ⟨_, h4, h5⟩ := holds_F_app.mp h3
      rw [holds_u] at h5
      have hr1 := (hg (.inr h5)).1
      rw [← hX'] at hr1
      obtain ⟨t', hsz, hr, hgo⟩ := sound_back M q' o' X' V hr1 h4
      exact ⟨t', by simp only [Tm.size]; omega, hr, hgo⟩

/-! ### The search -/

/-- **The search** (Section 5, "Induct on Y to verify the search at a finite snapshot").
A successful `Seekᵢ(d)` at a reduct of `Y·W`, `W = Mᵢ(X)`, certifies the search result
`Y.find d`: the pointer check and the write check hold for it, and the next boundary test
`Go(q′,o′)` holds at a reduct of `P·X′`, where `X′` is the environment of Lemma 3. -/
theorem sound_seek (q : Qc) (o : Side) (X : Env k) (i : Tag k) : ∀ (Y : Env k) (d : Ptr)
    {t : Tm}, Rd μ (Y.tm ⬝ cellM i.idx X.tm) t →
    holds μ M.clauses t (.flag (.seek q o i d)) = true →
    (Y.find d).ptrOK i.other ∧ (M.delta q ((Y.find d).read M.blank)).1 = i.sym ∧
    ∃ t', t'.size < t.size ∧ Rd μ (P (6 * k) ⬝ (X.cross i (Y.find d)).tm) t' ∧
      holds μ M.clauses t'
        (.flag (.go (M.delta q ((Y.find d).read M.blank)).2 (M.pop q).opp)) = true := by
  have hW : Normal (cellM i.idx X.tm) := cellM_normal _ X.tm_normal
  have hDW : Normal (D (cellM i.idx X.tm)) := .two .leaf hW
  intro Y
  induction Y with
  | base =>
    intro d t ht hh
    obtain ⟨c, hc, hcl⟩ := holds_flag.mp hh
    rcases row_P (6 * k) hW (cellM_sealed _ _) ht with ⟨rfl, hd⟩ | hfs
    · rcases M.mem_seek hc with rfl | ⟨_, _, rfl⟩
      · exact absurd (holds_R_label hcl) (by simp [hd])
      · exact absurd (holds_F_label hcl) (by simp [hd])
    · obtain ⟨_, u₁, u₂, rfl, hlab, hg⟩ := hfs
      rcases M.mem_seek hc with rfl | ⟨hE, hw, rfl⟩
      · exact absurd (holds_R_label hcl) (by simp [hlab])
      · -- the empty exit opens the offered cell and forces the blank and E result
        obtain ⟨_, h1, h2⟩ := holds_F_app.mp hcl
        rw [holds_u] at h2
        rcases row_G hW (cellM_sealed _ _) (hg (.inr h2)).1 with ⟨rfl, hd⟩ | ⟨rfl, hd⟩ | hrs
        · exact absurd (holds_R_label h1) (by simp [hd])
        · exact absurd (holds_R_label h1) (by simp [hd])
        · obtain ⟨_, w, rfl, _, hw2⟩ := hrs
          obtain ⟨_, h3⟩ := holds_R_app.mp h1
          obtain ⟨_, t₁, hs1, hr1, he1⟩ :=
            sound_cell false i.idx i.idx X.tm_normal hDW (by simp) hw2 h3
          obtain ⟨t₂, hs2, hr2, he2⟩ := sound_next M _ _ X (.cons X true i X) hDW (by simp)
            rfl hr1 he1
          exact ⟨hE, hw, t₂, by simp only [Tm.size]; omega, hr2, he2⟩
  | cons U e j V ihU _ =>
    intro d t ht hh
    have hC := Env.cellTm_normal e j V
    obtain ⟨c, hc, hcl⟩ := holds_flag.mp hh
    rcases row_envD U V e j hW (cellM_inQ _ _) ht with ⟨rfl, hd⟩ | hrs
    · rcases M.mem_seek hc with rfl | ⟨_, _, rfl⟩
      · exact absurd (holds_R_label hcl) (by simp [hd])
      · exact absurd (holds_F_label hcl) (by simp [hd])
    · obtain ⟨_, u₂, rfl, hlab, h2⟩ := hrs
      rcases M.mem_seek hc with rfl | ⟨_, _, rfl⟩
      · obtain ⟨_, h3⟩ := holds_R_app.mp hcl
        obtain ⟨c', hc', hcl'⟩ := holds_flag.mp h3
        -- the fork `A·W` below the R
        rcases rd_redex U.tm_normal hC hW h2 with rfl | h2'
        · have hd := label_redex U.tm_normal hC hW
          cases d with
          | E =>
            rw [M.mem_fork_E hc'] at hcl'
            exact absurd (holds_F_label hcl') (by simp [hd])
          | L =>
            obtain ⟨j', rfl⟩ := M.mem_fork_L hc'
            exact absurd (holds_F_label hcl') (by simp [hd])
          | R =>
            obtain ⟨j', _, _, rfl⟩ := M.mem_fork_R hc'
            exact absurd (holds_F_label hcl') (by simp [hd])
        · have hfU : Fails (U.tm ⬝ cellM i.idx X.tm) := U.fails_call hW (cellM_inQ _ _)
          have hfC : Fails (Env.cellTm e j V ⬝ cellM i.idx X.tm) :=
            lemma1_sealed hC hW (Env.cellTm_sealed e j V) (cellM_inQ _ _)
          cases d with
          | E =>
            -- for E the induction hypothesis applies directly to the left child
            rw [M.mem_fork_E hc'] at hcl'
            obtain ⟨w₁, w₂, rfl, _, hg⟩ := pos_fork hfU hfC h2'
            obtain ⟨_, h4, h5⟩ := holds_F_app.mp hcl'
            rw [holds_u] at h5
            obtain ⟨hp, hw, t', hsz, hr, hgo⟩ := ihU .E (hg (.inr h5)).1 h4
            exact ⟨hp, hw, t', by simp only [Tm.size]; omega, hr, hgo⟩
          | L =>
            -- for L the right tag test fixes the pointer for the induction hypothesis
            obtain ⟨j', rfl⟩ := M.mem_fork_L hc'
            obtain ⟨w₁, w₂, rfl, hr1, hr2⟩ := fork2 U X V i.idx e j.idx h2' hcl'
            obtain ⟨_, h4, h5⟩ := holds_F_app.mp hcl'
            obtain ⟨hj, _⟩ := sound_cell e j.idx j'.idx V.tm_normal hW (cellM_sealed _ _) hr2 h5
            have hj' : j' = j := Tag.idx_inj hj
            subst hj'
            obtain ⟨hp, hw, t', hsz, hr, hgo⟩ := ihU j'.other hr1 h4
            exact ⟨hp, hw, t', by simp only [Tm.size]; omega, hr, hgo⟩
          | R =>
            -- for R the complete right tag test determines the answer
            obtain ⟨j', hb, hw, rfl⟩ := M.mem_fork_R hc'
            obtain ⟨w₁, w₂, rfl, _, hg⟩ := pos_fork hfU hfC h2'
            obtain ⟨_, h4, h5⟩ := holds_F_app.mp hcl'
            rw [holds_u] at h4
            obtain ⟨hj, t₁, hs1, hr1, he1⟩ :=
              sound_cell e j.idx j'.idx V.tm_normal hW (cellM_sealed _ _) (hg (.inl h4)).2 h5
            have hj' : j' = j := Tag.idx_inj hj
            subst hj'
            obtain ⟨t₂, hs2, hr2, he2⟩ := sound_next M _ _ V (.cons V false i X) hW
              (cellM_sealed _ _) rfl hr1 he1
            exact ⟨hb.symm, hw, t₂, by simp only [Tm.size]; omega, hr2, he2⟩
      · exact absurd (holds_F_label hcl) (by simp [hlab])

/-! ### Soundness -/

/-- **Soundness at a boundary**, in both modes: if `Go(q,o)` holds at a reduct of `P·X`, then
the machine halts from the configuration represented by `q`, `o`, `X`.  The induction is on
the size of the snapshot: every certified crossing ends at a strictly smaller subtree. -/
theorem sound_go (μ : Mode) : ∀ (n : Nat) (t : Tm), t.size ≤ n → ∀ (q : Qc) (o : Side)
    (X : Env k), Rd μ (P (6 * k) ⬝ X.tm) t →
    holds μ M.clauses t (.flag (.go q o)) = true → M.HaltsFrom (cfgOf q o X) := by
  intro n
  induction n with
  | zero => intro t ht; have := t.size_pos; omega
  | succ n ih =>
    intro t hsz q o X ht hh
    cases hq : M.halts q with
    | true => exact .halt (by simpa using hq)
    | false =>
      refine .step (by simpa using hq) ?_
      obtain ⟨c, hc, hcl⟩ := holds_flag.mp hh
      have hc' : c ∈ M.goClauses q o := hc
      simp only [Machine.goClauses, hq, Bool.false_eq_true, ite_false, List.mem_map,
        List.mem_filter, decide_eq_true_eq] at hc'
      obtain ⟨i, ⟨_, hi⟩, rfl⟩ := hc'
      have hW : Normal (cellM i.idx X.tm) := cellM_normal _ X.tm_normal
      rcases row01_boundary X ht with ⟨rfl, hd⟩ | hfs
      · exact absurd (holds_F_label hcl) (by simp [hd])
      · obtain ⟨_, u₁, u₂, rfl, _, hg⟩ := hfs
        obtain ⟨_, h1, h2⟩ := holds_F_app.mp hcl
        rw [holds_u] at h1
        obtain ⟨t₁, hs1, hr1, he1⟩ :=
          sound_menu (6 * k) 0 i.idx i.idx_lt X.tm_normal X.tm_inQ (hg (.inl h1)).2 h2
        rw [Nat.zero_add] at hr1
        obtain ⟨t₂, hs2, hr2, he2⟩ := sound_K i.idx X.tm_normal X.tm_sealed
          (X.fails_call hW (cellM_inQ _ _)) (X.pair_fails hW (cellM_sealed _ _)) hr1 he1
        obtain ⟨hptr, hw, t₃, hs3, hr3, he3⟩ := sound_seek M q o X i X (M.d0 q o).toPtr hr2 he2
        have hfin := ih t₃ (by simp only [Tm.size] at hsz; omega) _ _ _ hr3 he3
        rw [cross_cfg M q o X i hi hptr hw] at hfin
        exact hfin

/-- **Soundness of the plain detector H on innermost reducts** (Theorem 1, the direction
"accepted snapshot ⇒ the machine halts").  If some finite innermost reduct of the start term
`E(w)` is accepted by H, the machine halts on `w`. -/
theorem sound_plain (q0 : Qc) (w : List (Fin k)) {t : Tm} (h : IRed (encode w) t)
    (ha : M.accepts .plain q0 t = true) : M.HaltsFrom ⟨q0, [], w⟩ := by
  have := sound_go M .plain t.size t (Nat.le_refl _) q0 .R (encodeEnv w) h ha
  rwa [cfgOf_encode] at this

/-- **Soundness of the guarded detector H⁺ under arbitrary reduction** (Theorem 2, the
direction "E(w) →* t ∈ H⁺ ⇒ the machine halts"; Section 7.4).  The S rule may be used at
any address with arbitrary operands. -/
theorem sound_guarded (q0 : Qc) (w : List (Fin k)) {t : Tm} (h : Red (encode w) t)
    (ha : M.accepts .guarded q0 t = true) : M.HaltsFrom ⟨q0, [], w⟩ := by
  have := sound_go M .guarded t.size t (Nat.le_refl _) q0 .R (encodeEnv w) h ha
  rwa [cfgOf_encode] at this

end STape
