/-
Stage 5, part 6.  Monotonicity of the decoded trace, and the output reading stated for a
crossing machine with word-valued output.

Monotonicity: if `E(w) →ᵢ* t →ᵢ* t′` then the trace decoded on `t` is an initial segment of
the trace decoded on `t′`.  The paper's Section 5 says "each successful test is permanent";
Reader.lean proved this only for the certificates built by the completeness proof.  Here it
is proved for every successful test on an encoded innermost reduct: a derivation of a route
test at a reduct of a known call is a certificate (`Cert`), because at every node it uses the
row lemmas leave only the last stage, in which the children are reducts of failing calls or
are normal.

Part 1 repeats each lemma of PathSound.lean once more, now with a certificate as the
conclusion.  Each lemma takes the certificate for the rest of the path as an argument.
Part 2 is the reader.  Part 3 states prefix, monotonicity, eventual visibility and the whole
output on halting for a crossing machine, and for a Turing machine, with an output word for
every transition.
-/
import STape.Output
namespace STape
open Tm

variable {k : Nat} {Qc : Type} {α : Type} {μ : Mode} {cl : α → List (Clause α)}
  {Q Q' : α → Clause α → Tm → Prop}

/-! ### Part 1.  A successful route test is a certificate -/

/-- The menu path (rows 1 and 2). -/
theorem lift_menu (n : Nat) : ∀ (lo i : Nat), i < n → ∀ {z t : Tm} {e : Ex α}, Normal z →
    inQ z = true → Rd μ (menu lo n ⬝ z) t → Der μ cl Q t (pathEx (route n i) e) →
    (∀ t', Rd μ (K (lo + i) ⬝ z) t' → Der μ cl Q t' e → Cert μ cl Q' t' e) →
    Cert μ cl Q' t (pathEx (route n i) e) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro lo i hi z t e hz hq ht hh hk
    by_cases hn : n ≤ 1
    · have hi0 : i = 0 := by omega
      subst hi0
      rw [route_one hn] at hh ⊢
      rw [menu_one hn] at ht
      exact hk t ht hh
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
          have hr := hg (.inr h2.u_inv)
          exact .F (hr.1.fails (fails_menu _ _ hz hq)) (hr.2.fails (fails_menu _ _ hz hq))
            (ih (n / 2) (by omega) lo i hlt hz hq hr.1 h1 hk) (.u h2.u_inv)
        · rw [route_right hn hlt] at hh ⊢
          obtain ⟨_, h1, h2⟩ := hh.F_app
          have hr := hg (.inl h1.u_inv)
          have e1 : lo + n / 2 + (i - n / 2) = lo + i := by omega
          exact .F (hr.1.fails (fails_menu _ _ hz hq)) (hr.2.fails (fails_menu _ _ hz hq))
            (.u h1.u_inv)
            (ih (n - n / 2) (by omega) (lo + n / 2) (i - n / 2) (by omega) hz hq hr.2 h2
              (fun t' ht' he' => hk t' (by rw [← e1]; exact ht') he'))

/-- The entry `Kᵢ·X` (rows 3, 4, 5). -/
theorem lift_K (i : Nat) {X t : Tm} {e : Ex α} (hX : Normal X) (hs : isSealed X = true)
    (hfail : Fails (X ⬝ cellM i X))
    (hpair : ∀ a b, Red (X ⬝ cellM i X) (S ⬝ a ⬝ b) → Fails b)
    (ht : Rd μ (K i ⬝ X) t) (hh : Der μ cl Q t (f0 (.R (.L e))))
    (hk : ∀ t', Rd μ (X ⬝ cellM i X) t' → Der μ cl Q t' e → Cert μ cl Q' t' e) :
    Cert μ cl Q' t (f0 (.R (.L e))) := by
  have hW : Normal (cellM i X) := cellM_normal i hX
  rcases row_K i hX hs ht with ⟨rfl, hd⟩ | ⟨rfl, hd⟩ | hfs
  · exact absurd hh.F_label (by simp [hd])
  · exact absurd hh.F_label (by simp [hd])
  · obtain ⟨_, u₁, u₂, rfl, _, hg⟩ := hfs
    obtain ⟨_, h1, h2⟩ := hh.F_app
    have hr := hg (.inr h2.u_inv)
    refine .F (hr.1.fails (fails_J i hX hs)) (hr.2.fails (fails_self_br hX hs)) ?_
      (.u h2.u_inv)
    rcases row_J i hX hfail hr.1 with ⟨rfl, hd⟩ | ⟨rfl, hd⟩ | ⟨rfl, hd⟩ | ⟨rfl, hd⟩ |
        ⟨_, hlast⟩
    · exact absurd h1.R_label (by simp [hd])
    · exact absurd h1.R_label (by simp [hd])
    · exact absurd h1.R_label (by simp [hd])
    · exact absurd h1.R_label (by simp [hd])
    · rcases hlast with ⟨w, rfl, hw, _⟩ | ⟨_, hb⟩
      · obtain ⟨_, h3⟩ := h1.R_app
        refine .R (.two (.one hX) hW) (hw.fails (fails_row5 hfail)) ?_
        rcases row_L hX hW hfail hpair hw with ⟨rfl, hd⟩ | ⟨_, hlast2⟩
        · exact absurd h3.L_label (by simp [hd])
        · rcases hlast2 with ⟨w₁, rfl, hw1, _⟩ | ⟨_, hrf⟩
          · obtain ⟨_, h4⟩ := h3.L_app
            exact .L (hw1.fails hfail) (.two (.one hX) hW) (hk _ hw1 h4)
          · exact absurd h3.L_label hrf.label_ne_L
      · exact absurd h1.R_label (by simp [hb.label])

/-- A complete tag test (rows 12, 13). -/
theorem lift_tag (j : Nat) : ∀ (j' : Nat) {Z t : Tm} {e : Ex α}, Normal Z →
    isSealed Z = true → Rd μ (tagI j ⬝ Z) t → Der μ cl Q t (Rpow j' (.F e .u)) →
    (∀ t', Rd μ (G ⬝ Z) t' → Der μ cl Q t' e → Cert μ cl Q' t' e) →
    Cert μ cl Q' t (Rpow j' (.F e .u)) := by
  induction j with
  | zero =>
    intro j' Z t e hZ hs ht hh hk
    rcases row_tag_zero hZ hs ht with ⟨rfl, hd⟩ | hfs
    · cases j' with
      | zero => exact absurd hh.F_label (by simp [hd])
      | succ m => exact absurd hh.R_label (by simp [hd])
    · obtain ⟨_, u₁, u₂, rfl, hlab, hg⟩ := hfs
      cases j' with
      | zero =>
        obtain ⟨_, h1, h2⟩ := hh.F_app
        have hr := hg (.inr h2.u_inv)
        exact .F (hr.1.fails (fails_G hZ hs)) (hr.2.fails (fails_G hZ hs)) (hk _ hr.1 h1)
          (.u h2.u_inv)
      | succ m => exact absurd hh.R_label (by simp [hlab])
  | succ j ih =>
    intro j' Z t e hZ hs ht hh hk
    rcases row_tag_succ j hZ (sealed_inQ Z hs) ht with ⟨rfl, hd⟩ | hrs
    · cases j' with
      | zero => exact absurd hh.F_label (by simp [hd])
      | succ m => exact absurd hh.R_label (by simp [hd])
    · obtain ⟨_, u₂, rfl, hlab, h2⟩ := hrs
      cases j' with
      | zero => exact absurd hh.F_label (by simp [hlab])
      | succ m =>
        obtain ⟨_, h3⟩ := hh.R_app
        exact .R (.one hZ)
          (h2.fails (lemma1_sealed (tagI_normal j) hZ (tagI_sealed j) (sealed_inQ Z hs)))
          (ih m hZ hs h2 h3 hk)

/-- A bare cell `Mⱼ(V)·T` (rows 9, 11, 12, 13). -/
theorem lift_bare (j j' : Nat) {V T t : Tm} {e : Ex α} (hV : Normal V) (hT : Normal T)
    (hs : isSealed T = true) (ht : Rd μ (cellM j V ⬝ T) t)
    (hh : Der μ cl Q t (bareEx j' e))
    (hk : ∀ t', Rd μ (G ⬝ pr V T) t' → Der μ cl Q t' e → Cert μ cl Q' t' e) :
    Cert μ cl Q' t (bareEx j' e) := by
  have hZ : Normal (pr V T) := .two hV hT
  have hsZ : isSealed (pr V T) = true := by simp [hs]
  rcases row_cell j hV hT hs ht with ⟨rfl, hd⟩ | ⟨rfl, hd⟩ | hfs
  · exact absurd hh.F_label (by simp [hd])
  · exact absurd hh.F_label (by simp [hd])
  · obtain ⟨_, u₁, u₂, rfl, _, hg⟩ := hfs
    obtain ⟨_, h1, h2⟩ := hh.F_app
    have hr := hg (.inr (vf_uf h2.v_inv))
    exact .F
      (hr.1.fails (lemma1_sealed (tagI_normal j) hZ (tagI_sealed j) (sealed_inQ _ hsZ)))
      (hr.2.fails (lemma1_sealed hT hZ hs (sealed_inQ _ hsZ)))
      (lift_tag j j' hZ hsZ hr.1 h1 hk) (.v h2.v_inv)

/-- A stored cell `Dᵉ(Mⱼ(V))·T` (rows 9, 10, 11). -/
theorem lift_cell (b : Bool) (j j' : Nat) {V T t : Tm} {e : Ex α} (hV : Normal V)
    (hT : Normal T) (hs : isSealed T = true) (ht : Rd μ (wrapD b (cellM j V) ⬝ T) t)
    (hh : Der μ cl Q t (cellEx j' e))
    (hk : ∀ t', Rd μ (G ⬝ pr V T) t' → Der μ cl Q t' e → Cert μ cl Q' t' e) :
    Cert μ cl Q' t (cellEx j' e) := by
  cases b with
  | false =>
    rcases hh.or_inv with hb | hR
    · exact .orL (lift_bare j j' hV hT hs ht hb hk)
    · rcases row_cell j hV hT hs ht with ⟨rfl, hd⟩ | ⟨rfl, hd⟩ | ⟨_, u₁, u₂, rfl, hlab, _⟩
      · exact absurd hR.R_label (by simp [hd])
      · exact absurd hR.R_label (by simp [hd])
      · exact absurd hR.R_label (by simp [hlab])
  | true =>
    have hM := cellM_normal j hV
    have hfM : Fails (cellM j V ⬝ T) :=
      lemma1_sealed hM hT (cellM_sealed _ _) (sealed_inQ T hs)
    rcases row_D hM hT hfM ht with ⟨rfl, hd⟩ | hrs
    · rcases hh.or_inv with hb | hR
      · exact absurd hb.F_label (by simp [hd])
      · exact absurd hR.R_label (by simp [hd])
    · obtain ⟨_, u₂, rfl, hlab, h2⟩ := hrs
      rcases hh.or_inv with hb | hR
      · exact absurd hb.F_label (by simp [hlab])
      · obtain ⟨_, h3⟩ := hR.R_app
        exact .orR (.R (.one hT) (h2.fails hfM) (lift_bare j j' hV hT hs h2 h3 hk))

/-! ### The clauses of a machine -/

variable (M : Machine k Qc)

/-- `Back(q,o)` at a reduct of `Y·X′` (rows 17, 18, 19).  The argument `hk` certifies `Back`
at the boundary where the path ends. -/
theorem lift_back {Q Q' : Fl k Qc → Clause (Fl k Qc) → Tm → Prop} (hQ' : BdOnly Q') (q : Qc)
    (o : Side) (X' : Env k) : ∀ (Y : Env k) {t : Tm},
    Rd μ (Y.tm ⬝ X'.tm) t → Der μ M.clauses Q t (.flag (.back q o)) →
    (∀ x, M.AtBd μ Q q o X' x → Cert μ M.clauses Q' x (.flag (.back q o))) →
    Cert μ M.clauses Q' t (.flag (.back q o)) := by
  intro Y
  induction Y with
  | base =>
    intro t ht hh hk
    obtain ⟨c, hc, hq, hcl⟩ := hh.flag_inv
    have hc' : c ∈ M.goClauses q o ++ [.R (f0 (.flag (.back q o)))] := hc
    rcases List.mem_append.mp hc' with hgo | hR
    · exact hk t ⟨ht, c, hgo, hq, hcl⟩
    · simp only [List.mem_singleton] at hR
      subst hR
      rcases row_P (6 * k) X'.tm_normal X'.tm_sealed ht with
          ⟨rfl, hd⟩ | ⟨_, u₁, u₂, rfl, hlab, _⟩
      · exact absurd hcl.R_label (by simp [hd])
      · exact absurd hcl.R_label (by simp [hlab])
  | cons U e j V ihU _ =>
    intro t ht hh hk
    have hC := Env.cellTm_normal e j V
    obtain ⟨c, hc, _, hcl⟩ := hh.flag_inv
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
          have hr := hg (.inr h5.u_inv)
          exact .flag hc (hQ' _ _ _ (by simp))
            (.R (.one X'.tm_normal)
              (h2.fails (lemma1_sealed (.two U.tm_normal hC) X'.tm_normal
                (by simp [sealed_inQ _ U.tm_sealed]) X'.tm_inQ))
              (.F (hr.1.fails (U.fails_call X'.tm_normal X'.tm_inQ))
                (hr.2.fails (lemma1_sealed hC X'.tm_normal (Env.cellTm_sealed e j V)
                  X'.tm_inQ))
                (ihU hr.1 h4 hk) (.u h5.u_inv)))

/-- `Next = R(f₀(Back(q′,o′)))` at a reduct of `G·Z`, `Z = ⟨V,T⟩` (rows 15, 16). -/
theorem lift_next {Q Q' : Fl k Qc → Clause (Fl k Qc) → Tm → Prop} (hQ' : BdOnly Q') (q' : Qc)
    (o' : Side) (V X' : Env k) {T t : Tm} (hT : Normal T) (hs : isSealed T = true)
    (hX' : X'.tm = D (pr V.tm T)) (ht : Rd μ (G ⬝ pr V.tm T) t)
    (hh : Der μ M.clauses Q t (.R (f0 (.flag (.back q' o')))))
    (hk : ∀ x, M.AtBd μ Q q' o' X' x → Cert μ M.clauses Q' x (.flag (.back q' o'))) :
    Cert μ M.clauses Q' t (.R (f0 (.flag (.back q' o')))) := by
  have hZ : Normal (pr V.tm T) := .two V.tm_normal hT
  have hDZ : Normal (D (pr V.tm T)) := .two .leaf hZ
  rcases row15_restartG V hT ht with ⟨rfl, hd⟩ | ⟨rfl, hd⟩ | hrs
  · exact absurd hh.R_label (by simp [hd])
  · exact absurd hh.R_label (by simp [hd])
  · obtain ⟨_, u₂, rfl, _, h2⟩ := hrs
    obtain ⟨_, h3⟩ := hh.R_app
    rcases row16_restartFork V hT hs h2 with ⟨rfl, hd⟩ | hfs
    · exact absurd h3.F_label (by simp [hd])
    · obtain ⟨_, w₁, w₂, rfl, _, hg⟩ := hfs
      obtain ⟨_, h4, h5⟩ := h3.F_app
      have hr := hg (.inr h5.u_inv)
      have hr1 := hr.1
      rw [← hX'] at hr1
      exact .R (.one hDZ) (h2.fails (fails_self_D hZ (by simp)))
        (.F (hr.1.fails (V.fails_call hDZ (by simp)))
          (hr.2.fails (lemma1_sealed hT hDZ hs (by simp)))
          (lift_back M hQ' q' o' X' V hr1 h4 hk) (.u h5.u_inv))

/-- **The search.**  A derived `Seekᵢ(d)` at a reduct of `Y·W`, `W = Mᵢ(X)`, is a
certificate, given a certificate of `Back` at the boundary where the path ends. -/
theorem lift_seek {Q Q' : Fl k Qc → Clause (Fl k Qc) → Tm → Prop} (hQ' : BdOnly Q') (q : Qc)
    (o : Side) (X : Env k) (i : Tag k) : ∀ (Y : Env k) (d : Ptr) {t : Tm},
    Rd μ (Y.tm ⬝ cellM i.idx X.tm) t → Der μ M.clauses Q t (.flag (.seek q o i d)) →
    (∀ x, M.AtBd μ Q (M.delta q ((Y.find d).read M.blank)).2 (M.pop q).opp
        (X.cross i (Y.find d)) x →
      Cert μ M.clauses Q' x
        (.flag (.back (M.delta q ((Y.find d).read M.blank)).2 (M.pop q).opp))) →
    Cert μ M.clauses Q' t (.flag (.seek q o i d)) := by
  have hW : Normal (cellM i.idx X.tm) := cellM_normal _ X.tm_normal
  have hDW : Normal (D (cellM i.idx X.tm)) := .two .leaf hW
  intro Y
  induction Y with
  | base =>
    intro d t ht hh hk
    obtain ⟨c, hc, _, hcl⟩ := hh.flag_inv
    rcases row_P (6 * k) hW (cellM_sealed _ _) ht with ⟨rfl, hd⟩ | hfs
    · rcases M.mem_seek hc with rfl | ⟨_, _, rfl⟩
      · exact absurd hcl.R_label (by simp [hd])
      · exact absurd hcl.F_label (by simp [hd])
    · obtain ⟨_, u₁, u₂, rfl, hlab, hg⟩ := hfs
      rcases M.mem_seek hc with rfl | ⟨hE, hw, rfl⟩
      · exact absurd hcl.R_label (by simp [hlab])
      · obtain ⟨_, h1, h2⟩ := hcl.F_app
        have hr := hg (.inr h2.u_inv)
        rcases row_G hW (cellM_sealed _ _) hr.1 with ⟨rfl, hd⟩ | ⟨rfl, hd⟩ | hrs
        · exact absurd h1.R_label (by simp [hd])
        · exact absurd h1.R_label (by simp [hd])
        · obtain ⟨_, w, rfl, _, hw2⟩ := hrs
          obtain ⟨_, h3⟩ := h1.R_app
          refine .flag hc (hQ' _ _ _ (by simp))
            (.F (hr.1.fails (fails_G hW (cellM_sealed _ _)))
              (hr.2.fails (fails_menu 0 _ hW (cellM_inQ _ _)))
              (.R (.one hDW) (hw2.fails (fails_self_D hW (cellM_sealed _ _))) ?_)
              (.u h2.u_inv))
          refine lift_cell false i.idx i.idx X.tm_normal hDW (by simp) hw2 h3
            (fun t' ht' he' => ?_)
          exact lift_next M hQ' _ _ X (.cons X true i X) hDW (by simp) rfl ht' he'
            (fun x hx => hk x hx)
  | cons U e j V ihU _ =>
    intro d t ht hh hk
    have hC := Env.cellTm_normal e j V
    have hfU : Fails (U.tm ⬝ cellM i.idx X.tm) := U.fails_call hW (cellM_inQ _ _)
    have hfC : Fails (Env.cellTm e j V ⬝ cellM i.idx X.tm) :=
      lemma1_sealed hC hW (Env.cellTm_sealed e j V) (cellM_inQ _ _)
    have hfA : Fails (pr U.tm (Env.cellTm e j V) ⬝ cellM i.idx X.tm) :=
      lemma1_sealed (.two U.tm_normal hC) hW (by simp [sealed_inQ _ U.tm_sealed])
        (cellM_inQ _ _)
    obtain ⟨c, hc, _, hcl⟩ := hh.flag_inv
    rcases row_envD U V e j hW (cellM_inQ _ _) ht with ⟨rfl, hd⟩ | hrs
    · rcases M.mem_seek hc with rfl | ⟨_, _, rfl⟩
      · exact absurd hcl.R_label (by simp [hd])
      · exact absurd hcl.F_label (by simp [hd])
    · obtain ⟨_, u₂, rfl, hlab, h2⟩ := hrs
      rcases M.mem_seek hc with rfl | ⟨_, _, rfl⟩
      · obtain ⟨_, h3⟩ := hcl.R_app
        refine .flag hc (hQ' _ _ _ (by simp)) (.R (.one hW) (h2.fails hfA) ?_)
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
        · cases d with
          | E =>
            have ec := M.mem_fork_E hc'
            subst ec
            obtain ⟨w₁, w₂, rfl, _, hg⟩ := pos_fork hfU hfC h2'
            obtain ⟨_, h4, h5⟩ := hcl'.F_app
            have hr := hg (.inr h5.u_inv)
            exact .flag hc' (hQ' _ _ _ (by simp))
              (.F (hr.1.fails hfU) (hr.2.fails hfC) (ihU .E hr.1 h4 hk) (.u h5.u_inv))
          | L =>
            obtain ⟨j', rfl⟩ := M.mem_fork_L hc'
            obtain ⟨w₁, w₂, rfl, hr1, hr2⟩ := fork2 U X V i.idx e j.idx h2' hcl'.to_holds
            obtain ⟨_, h4, h5⟩ := hcl'.F_app
            obtain ⟨hj, _⟩ :=
              der_cell e j.idx j'.idx V.tm_normal hW (cellM_sealed _ _) hr2 h5
            have hj' : j' = j := Tag.idx_inj hj
            subst hj'
            exact .flag hc' (hQ' _ _ _ (by simp))
              (.F (hr1.fails hfU) (hr2.fails hfC) (ihU j'.other hr1 h4 hk)
                (lift_cell e j'.idx j'.idx V.tm_normal hW (cellM_sealed _ _) hr2 h5
                  (fun _ _ he' => .u he'.u_inv)))
          | R =>
            obtain ⟨j', hb, hw, rfl⟩ := M.mem_fork_R hc'
            obtain ⟨w₁, w₂, rfl, _, hg⟩ := pos_fork hfU hfC h2'
            obtain ⟨_, h4, h5⟩ := hcl'.F_app
            have hr := hg (.inl h4.u_inv)
            obtain ⟨hj, _⟩ :=
              der_cell e j.idx j'.idx V.tm_normal hW (cellM_sealed _ _) hr.2 h5
            have hj' : j' = j := Tag.idx_inj hj
            subst hj'
            refine .flag hc' (hQ' _ _ _ (by simp [cellEx]))
              (.F (hr.1.fails hfU) (hr.2.fails hfC) (.u h4.u_inv) ?_)
            refine lift_cell e j'.idx j'.idx V.tm_normal hW (cellM_sealed _ _) hr.2 h5
              (fun t' ht' he' => ?_)
            exact lift_next M hQ' _ _ V (.cons V false i X) hW (cellM_sealed _ _) rfl ht' he'
              (fun x hx => hk x hx)
      · exact absurd hcl.F_label (by simp [hlab])

/-- **One crossing: a successful `Go` is a certificate.**  Let `t` be a reduct of the
boundary `P·X` and let `Go(q,o)` be derived at `t` for a nonhalting control `q`.  Then `Go`
is certified at `t`, given a certificate of `Back` of the successor control at the boundary
where the path ends. -/
theorem lift_cross {Q Q' : Fl k Qc → Clause (Fl k Qc) → Tm → Prop} (hQ' : BdOnly Q') {q : Qc}
    {o : Side} {X : Env k} {t : Tm} (hq : M.halts q = false)
    (ht : Rd μ (P (6 * k) ⬝ X.tm) t) (hh : Der μ M.clauses Q t (.flag (.go q o)))
    (hk : ∀ x, M.AtBd μ Q (M.delta q ((X.find (M.d0 q o).toPtr).read M.blank)).2
        (M.pop q).opp (X.cross (M.entry q o X) (X.find (M.d0 q o).toPtr)) x →
      Cert μ M.clauses Q' x
        (.flag (.back (M.delta q ((X.find (M.d0 q o).toPtr).read M.blank)).2 (M.pop q).opp))) :
    Cert μ M.clauses Q' t (.flag (.go q o)) := by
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
    have hr := hg (.inl h1.u_inv)
    -- the entry is the machine's entry (as in `der_cross`)
    obtain ⟨hr1, he1⟩ :=
      der_menu (6 * k) 0 i.idx i.idx_lt X.tm_normal X.tm_inQ hr.2 h2
    rw [Nat.zero_add] at hr1
    obtain ⟨hr2, he2⟩ := der_K i.idx X.tm_normal X.tm_sealed
      (X.fails_call hW (cellM_inQ _ _)) (X.pair_fails hW (cellM_sealed _ _)) hr1 he1
    obtain ⟨hptr, hw, _⟩ := der_seek M q o X i X (M.d0 q o).toPtr hr2 he2
    have hi' : i = M.entry q o X := M.entry_unique hi hptr hw
    subst hi'
    refine .flag hc (hQ' _ _ _ (by simp [pathEx_f0_ne_u]))
      (.F (hr.1.fails (fails_G X.tm_normal X.tm_sealed))
        (hr.2.fails (fails_menu 0 _ X.tm_normal X.tm_inQ)) (.u h1.u_inv) ?_)
    refine lift_menu (6 * k) 0 (M.entry q o X).idx (M.entry q o X).idx_lt X.tm_normal
      X.tm_inQ hr.2 h2 (fun t' ht' he' => ?_)
    rw [Nat.zero_add] at ht'
    refine lift_K (M.entry q o X).idx X.tm_normal X.tm_sealed
      (X.fails_call hW (cellM_inQ _ _)) (X.pair_fails hW (cellM_sealed _ _)) ht' he'
      (fun t'' ht'' he'' => ?_)
    exact lift_seek M hQ' q o X (M.entry q o X) X (M.d0 q o).toPtr ht'' he'' hk

/-! ### Part 2.  The reader -/

namespace Machine

/-- An innermost reduct of a boundary whose label is F is an opened boundary. -/
theorem bd_of_label {X : Env k} {x : Tm} (hx : IRed (P (6 * k) ⬝ X.tm) x)
    (hl : label x = .F) : Bd x := by
  rcases row01_boundary (μ := .plain) X hx with ⟨_, hd⟩ | hfs
  · rw [hd] at hl
    cases hl
  · obtain ⟨u₁, u₂, rfl, _, h1, h2⟩ := hfs.plain
    exact ⟨u₁, u₂, rfl, (fails_G X.tm_normal X.tm_sealed).ired h1,
      (fails_menu 0 _ X.tm_normal X.tm_inQ).ired h2⟩

/-- A reduct of a boundary at which `Go` holds is an opened boundary. -/
theorem bd_of_go {q : Qc} {o : Side} {X : Env k} {t : Tm} (ht : IRed (P (6 * k) ⬝ X.tm) t)
    (hh : holds .plain M.clauses t (.flag (.go q o)) = true) : Bd t := by
  obtain ⟨c, hc, hcl⟩ := holds_flag.mp hh
  obtain ⟨p, r, rfl⟩ := M.goClause_F hc
  exact bd_of_label ht (holds_F_label hcl)

/-- The node where the one-crossing path ends is an opened boundary. -/
theorem once_bd {Q : Fl k (Qc × Option (Fin k)) → Clause (Fl k (Qc × Option (Fin k))) →
    Tm → Prop} {q : Qc} {o : Side} {X : Env k} {t : Tm} (hq : M.halts q = false)
    (ht : IRed (P (6 * k) ⬝ X.tm) t)
    (hh : Der .plain M.once.clauses Q t (.flag (.go (q, none) o))) :
    Bd (t.sub (M.crossAddr q o X)) := by
  obtain ⟨hr, c, hc, _, hd⟩ :=
    der_cross M.once (μ := .plain) (show M.once.halts (q, none) = false from hq) ht hh
  have hc' : c = .F .u .u := by
    have h1 : c ∈ M.once.goClauses (M.succ q o X, some (M.sym q o X)) (M.pop q).opp := hc
    simpa [Machine.goClauses, Machine.once] using h1
  subst hc'
  have hlab : label (t.sub (M.crossAddr q o X)) = .F :=
    Der.F_label (p := .u) (q := .u) hd
  exact bd_of_label (X := M.succEnv q o X) hr hlab

/-- `Back` of a successor control is certified at an opened boundary. -/
theorem cert_back_bd {Q' : Fl k (Qc × Option (Fin k)) → Clause (Fl k (Qc × Option (Fin k))) →
    Tm → Prop} {q' : Qc} {s : Fin k} {o' : Side} {x : Tm} (hb : Bd x)
    (hq : Q' (.back (q', some s) o') (.F .u .u) x) :
    Cert .plain M.once.clauses Q' x (.flag (.back (q', some s) o')) := by
  obtain ⟨l, r, rfl, hl, hr⟩ := hb
  exact .flag (c := .F .u .u) (by simp [Machine.clauses, Machine.goClauses, Machine.once]) hq
    (.F hl hr (.u rfl) (.u rfl))

/-- **Whatever the reader decodes is certified.**  At an opened innermost reduct `t` of a
boundary `P·X` the reader decodes some initial segment of the machine's trace, and `t` is
good for that many crossings: every test the reader used is permanent. -/
theorem readFrom_certified : ∀ (fuel : Nat) (q : Qc) (o : Side) (X : Env k) (t : Tm),
    IRed (P (6 * k) ⬝ X.tm) t → Bd t →
    ∃ n, M.readFrom fuel q o t = M.trace n (cfgOf q o X) ∧ M.Good n q o X t := by
  intro fuel
  induction fuel with
  | zero => intro q o X t ht hb; exact ⟨0, rfl, ht, hb⟩
  | succ fuel ih =>
    intro q o X t ht hb
    cases hq : M.halts q with
    | true => exact ⟨0, by simp [readFrom_succ, hq, Machine.trace], ht, hb⟩
    | false =>
      cases hw : walk .plain M.once.clauses t (.flag (.go (q, none) o)) with
      | none => exact ⟨0, by rw [readFrom_succ, hw]; simp [hq, Machine.trace], ht, hb⟩
      | some r =>
        obtain ⟨hr, hi, _⟩ := M.walk_cross hq ht hw
        have hh := holds_of_walk_flag hw
        have hd := walk_der M.once.clauses_pathy t _ rfl hh r hw
        have hbd := M.once_bd hq ht hd
        obtain ⟨n, hn, hg⟩ := ih (M.succ q o X) (M.pop q).opp (M.succEnv q o X) _ hi hbd
        refine ⟨n + 1, ?_, ht, hb, fun _ => ?_⟩
        · rw [M.readFrom_of_holds hq ht hh, hn, M.trace_cfgOf hq]
        · have hQ' : BdOnly (fun (_ : Fl k (Qc × Option (Fin k)))
              (c : Clause (Fl k (Qc × Option (Fin k)))) (y : Tm) => c = .F .u .u →
                M.Good n (M.succ q o X) (M.pop q).opp (M.succEnv q o X) y) :=
            fun _ c _ hne hc => absurd hc hne
          refine lift_cross M.once hQ' (show M.once.halts (q, none) = false from hq) ht hd
            (fun x hx => ?_)
          obtain ⟨_, c, hc, hqx, _⟩ := hx
          have hc' : c = .F .u .u := by
            have h1 : c ∈ M.once.goClauses (M.succ q o X, some (M.sym q o X)) (M.pop q).opp :=
              hc
            simpa [Machine.goClauses, Machine.once] using h1
          subst hc'
          have ex : x = t.sub (M.crossAddr q o X) := by
            have h2 := hqx rfl
            rw [hr] at h2
            exact (Prod.mk.inj h2).2
          subst ex
          exact M.cert_back_bd hbd (fun _ => hg)

/-- Monotonicity at a boundary. -/
theorem readFrom_mono {q : Qc} {o : Side} {X : Env k} {t t' : Tm} (fuel : Nat) {fuel' : Nat}
    (ht : IRed (P (6 * k) ⬝ X.tm) t) (hs : IRed t t') (hf' : t'.size ≤ fuel') :
    M.readFrom fuel q o t <+: M.readFrom fuel' q o t' := by
  cases fuel with
  | zero => exact List.nil_prefix
  | succ fuel =>
    cases hw : walk .plain M.once.clauses t (.flag (.go (q, none) o)) with
    | none =>
      have e : M.readFrom (fuel + 1) q o t = [] := by
        rw [readFrom_succ, hw]
        split <;> rfl
      rw [e]
      exact List.nil_prefix
    | some r =>
      have hb : Bd t := M.once.bd_of_go ht (holds_of_walk_flag hw)
      obtain ⟨n, hn, hg⟩ := M.readFrom_certified (fuel + 1) q o X t ht hb
      rw [hn]
      exact M.readFrom_good n q o X t' fuel' (hg.stable hs) hf'

/-- **Output, monotonicity.**  If `E(w) →ᵢ* t →ᵢ* t′`, the trace decoded on `t` is an
initial segment of the trace decoded on `t′`.  No fairness is assumed. -/
theorem read_mono (q0 : Qc) (w : List (Fin k)) {t t' : Tm} (ht : IRed (encode w) t)
    (hs : IRed t t') : M.read q0 t <+: M.read q0 t' :=
  M.readFrom_mono (X := encodeEnv w) t.size ht hs (Nat.le_refl _)

/-! ### Part 3.  The four assertions for a crossing machine -/

/-- The traces of increasing length are initial segments of one another. -/
theorem trace_prefix : ∀ (n m : Nat) (c : Cfg k Qc), n ≤ m → M.trace n c <+: M.trace m c
  | 0, _, _, _ => List.nil_prefix
  | n + 1, m, c, h => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    cases hq : M.halts c.q with
    | true => rw [M.trace_halted hq, M.trace_halted hq]; exact List.prefix_refl _
    | false =>
      obtain ⟨r, hr⟩ := trace_prefix n m (M.next c) (by omega)
      rw [M.trace_step hq, M.trace_step hq]
      exact ⟨r, by rw [List.cons_append, hr]⟩

/-- A halting computation has a last trace. -/
theorem trace_stable {c : Cfg k Qc} (h : M.HaltsFrom c) :
    ∃ n0, ∀ n, n0 ≤ n → M.trace n c = M.trace n0 c := by
  induction h with
  | halt hq => exact ⟨0, fun n _ => M.trace_halted hq n⟩
  | step hq _ ih =>
    obtain ⟨n0, h0⟩ := ih
    refine ⟨n0 + 1, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [M.trace_step hq, M.trace_step hq, h0 n (by omega)]

/-- **Eventual visibility, fair schedules.**  On every fair innermost schedule from `E(w)`
every finite initial segment of the machine's trace is decoded from some step on. -/
theorem read_fair (q0 : Qc) (w : List (Fin k)) (r : IRun) (h0 : r.tree 0 = encode w)
    (hf : r.Fair) (n : Nat) :
    ∃ N, ∀ m, N ≤ m → M.trace n ⟨q0, [], w⟩ <+: M.read q0 (r.tree m) := by
  obtain ⟨t0, ht0, hstay⟩ := M.read_complete q0 w n
  obtain ⟨N, hN⟩ := r.cofinal hf (by rw [h0]; exact ht0)
  exact ⟨N, fun m hm => hstay _ (hN.trans (r.ired_le hm))⟩

/-- **Eventual visibility, parallel ticks.** -/
theorem read_ticks (q0 : Qc) (w : List (Fin k)) (n : Nat) :
    ∃ N, ∀ m, N ≤ m → M.trace n ⟨q0, [], w⟩ <+: M.read q0 (ticks m (encode w)) := by
  obtain ⟨t0, ht0, hstay⟩ := M.read_complete q0 w n
  obtain ⟨N, hN⟩ := ticks_cofinal ht0
  exact ⟨N, fun m hm => hstay _ (hN.trans (ired_ticks_le hm _))⟩

/-- On an innermost reduct on which the last trace is decoded, exactly it is decoded. -/
theorem read_eq_full (q0 : Qc) (w : List (Fin k)) {n0 : Nat}
    (hfull : ∀ n, n0 ≤ n → M.trace n ⟨q0, [], w⟩ = M.trace n0 ⟨q0, [], w⟩) {t : Tm}
    (ht : IRed (encode w) t) (hp : M.trace n0 ⟨q0, [], w⟩ <+: M.read q0 t) :
    M.read q0 t = M.trace n0 ⟨q0, [], w⟩ := by
  obtain ⟨n', hn'⟩ := M.read_prefix q0 w ht
  rw [hn'] at hp ⊢
  by_cases h : n0 ≤ n'
  · exact hfull n' h
  · exact prefix_antisymm (M.trace_prefix n' n0 _ (by omega)) hp

/-- **The whole trace on halting.**  If the machine halts on `w`, its trace is finite, and on
every fair innermost schedule from `E(w)` and on the parallel ticks, from some step on the
decoded trace is exactly the whole trace. -/
theorem read_halting (q0 : Qc) (w : List (Fin k)) (h : M.HaltsFrom ⟨q0, [], w⟩) :
    ∃ full : List (Qc × Fin k), (∀ n, M.trace n ⟨q0, [], w⟩ <+: full) ∧
      (∀ r : IRun, r.tree 0 = encode w → r.Fair →
        ∃ N, ∀ m, N ≤ m → M.read q0 (r.tree m) = full) ∧
      (∃ N, ∀ m, N ≤ m → M.read q0 (ticks m (encode w)) = full) := by
  obtain ⟨n0, hfull⟩ := M.trace_stable h
  refine ⟨M.trace n0 ⟨q0, [], w⟩, fun n => ?_, fun r h0 hf => ?_, ?_⟩
  · by_cases hn : n0 ≤ n
    · rw [hfull n hn]; exact List.prefix_refl _
    · exact M.trace_prefix n n0 _ (by omega)
  · obtain ⟨N, hN⟩ := M.read_fair q0 w r h0 hf n0
    refine ⟨N, fun m hm => ?_⟩
    have hred : IRed (encode w) (r.tree m) := by
      have := r.ired_le (Nat.zero_le m)
      rwa [h0] at this
    exact M.read_eq_full q0 w hfull hred (hN m hm)
  · obtain ⟨N, hN⟩ := M.read_ticks q0 w n0
    exact ⟨N, fun m hm => M.read_eq_full q0 w hfull (ired_ticks m _) (hN m hm)⟩

end Machine

theorem flatMap_prefix {α β : Type} (f : α → List β) {l₁ l₂ : List α} (h : l₁ <+: l₂) :
    l₁.flatMap f <+: l₂.flatMap f := by
  obtain ⟨r, rfl⟩ := h
  exact ⟨r.flatMap f, by simp⟩

namespace Machine

/-- **The output reading for a crossing machine, in one statement.**  Let every transition,
given by the control `q` before the crossing and the symbol `s` read, issue the finite word
`lam (q, s)`; the output of a list of transitions is the concatenation of their words.  For
every input word `w`:
(1) prefix: on every finite innermost reduct of `E(w)` the decoded trace is an initial
segment of the machine's trace;
(2) monotonicity: if `E(w) →ᵢ* t →ᵢ* t′`, the trace decoded on `t` is an initial segment of
the trace decoded on `t′`, and so is the decoded output;
(3) eventual visibility: on every fair innermost schedule from `E(w)`, and on the parallel
ticks, every finite initial segment of the machine's trace is decoded from some step on;
(4) output: if the machine halts on `w`, then from some step on the decoded output is the
whole output of the machine. -/
theorem output_assertions {β : Type} (lam : Qc × Fin k → List β) (q0 : Qc)
    (w : List (Fin k)) :
    (∀ t, IRed (encode w) t → ∃ n, M.read q0 t = M.trace n ⟨q0, [], w⟩) ∧
    (∀ t t', IRed (encode w) t → IRed t t' →
      M.read q0 t <+: M.read q0 t' ∧
        (M.read q0 t).flatMap lam <+: (M.read q0 t').flatMap lam) ∧
    (∀ r : IRun, r.tree 0 = encode w → r.Fair → ∀ n,
      ∃ N, ∀ m, N ≤ m → M.trace n ⟨q0, [], w⟩ <+: M.read q0 (r.tree m)) ∧
    (∀ n, ∃ N, ∀ m, N ≤ m → M.trace n ⟨q0, [], w⟩ <+: M.read q0 (ticks m (encode w))) ∧
    (M.HaltsFrom ⟨q0, [], w⟩ →
      ∃ full : List (Qc × Fin k), (∀ n, M.trace n ⟨q0, [], w⟩ <+: full) ∧
        (∀ r : IRun, r.tree 0 = encode w → r.Fair → ∃ N, ∀ m, N ≤ m →
          (M.read q0 (r.tree m)).flatMap lam = full.flatMap lam) ∧
        (∃ N, ∀ m, N ≤ m →
          (M.read q0 (ticks m (encode w))).flatMap lam = full.flatMap lam)) := by
  refine ⟨fun _ ht => M.read_prefix q0 w ht, fun t t' ht hs => ?_,
    fun r h0 hf n => M.read_fair q0 w r h0 hf n, fun n => M.read_ticks q0 w n, fun h => ?_⟩
  · have hm := M.read_mono q0 w ht hs
    exact ⟨hm, flatMap_prefix lam hm⟩
  · obtain ⟨full, h1, h2, h3⟩ := M.read_halting q0 w h
    refine ⟨full, h1, fun r h0 hf => ?_, ?_⟩
    · obtain ⟨N, hN⟩ := h2 r h0 hf
      exact ⟨N, fun m hm => by rw [hN m hm]⟩
    · obtain ⟨N, hN⟩ := h3
      exact ⟨N, fun m hm => by rw [hN m hm]⟩

end Machine

/-! ### The same for a Turing machine -/

namespace TM
variable {Q : Type} (T : TM k Q)

/-- **Theorem 1, output, monotonicity.**  If `E(w) →ᵢ* t →ᵢ* t′`, the trace decoded on `t`
is an initial segment of the trace decoded on `t′`. -/
theorem decode_mono (q0 : Q) (w : List (Fin k)) {t t' : Tm} (ht : IRed (encode w) t)
    (hs : IRed t t') : T.decode q0 t <+: T.decode q0 t' :=
  firsts_prefix (T.toCrossing.read_mono (q0, 0) w ht hs)

/-- Keeping the first crossings is the output function that issues the transition at phase 0
and the empty word at the two copy phases. -/
theorem firsts_eq_flatMap (l : List ((Q × Fin 3) × Fin k)) :
    firsts l = l.flatMap fun e => if e.1.2.val = 0 then [(e.1.1, e.2)] else [] := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨⟨q, j⟩, s⟩ := e
    by_cases hj : j.val = 0
    · have hj' : j = 0 := Fin.ext hj
      subst hj'
      rw [firsts_cons0, ih]
      simp [List.flatMap_cons]
    · have hj' : j ≠ 0 := fun h => hj (by rw [h]; rfl)
      rw [firsts_cons_pos q j hj, ih]
      simp [List.flatMap_cons, hj']

/-- **Theorem 1, output part, with monotonicity and an output word for every transition.**
Let the transition taken in the state `q` on the scanned symbol `s` issue the finite word
`lam (q, s)`.  For every input word `w`: (1) prefix, (2) monotonicity of the decoded trace
and of the decoded output, (3) eventual visibility on fair innermost schedules and on the
parallel ticks, (4) if the machine halts on `w`, from some step on the decoded output is the
whole output of the machine. -/
theorem output_assertions {β : Type} (lam : Q × Fin k → List β) (q0 : Q) (w : List (Fin k)) :
    (∀ t, IRed (encode w) t → ∃ n, T.decode q0 t = T.trace n ⟨q0, [], w⟩) ∧
    (∀ t t', IRed (encode w) t → IRed t t' →
      T.decode q0 t <+: T.decode q0 t' ∧
        (T.decode q0 t).flatMap lam <+: (T.decode q0 t').flatMap lam) ∧
    (∀ r : IRun, r.tree 0 = encode w → r.Fair → ∀ n,
      ∃ N, ∀ m, N ≤ m → T.trace n ⟨q0, [], w⟩ <+: T.decode q0 (r.tree m)) ∧
    (∀ n, ∃ N, ∀ m, N ≤ m → T.trace n ⟨q0, [], w⟩ <+: T.decode q0 (ticks m (encode w))) ∧
    (T.HaltsOn q0 w →
      ∃ full : List (Q × Fin k), (∀ n, T.trace n ⟨q0, [], w⟩ <+: full) ∧
        (∀ r : IRun, r.tree 0 = encode w → r.Fair → ∃ N, ∀ m, N ≤ m →
          (T.decode q0 (r.tree m)).flatMap lam = full.flatMap lam) ∧
        (∃ N, ∀ m, N ≤ m →
          (T.decode q0 (ticks m (encode w))).flatMap lam = full.flatMap lam)) := by
  refine ⟨fun _ ht => T.output_prefix q0 w ht, fun t t' ht hs => ?_,
    fun r h0 hf n => T.output_fair q0 w r h0 hf n, fun n => T.output_ticks q0 w n,
    fun h => ?_⟩
  · have hm := T.decode_mono q0 w ht hs
    exact ⟨hm, flatMap_prefix lam hm⟩
  · obtain ⟨full, h1, h2, h3⟩ := T.output_halting q0 w h
    refine ⟨full, h1, fun r h0 hf => ?_, ?_⟩
    · obtain ⟨N, hN⟩ := h2 r h0 hf
      exact ⟨N, fun m hm => by rw [(hN m hm).1]⟩
    · obtain ⟨N, hN⟩ := h3
      exact ⟨N, fun m hm => by rw [(hN m hm).1]⟩

end TM
end STape
