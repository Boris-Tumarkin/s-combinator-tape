/-
Stage 5, part 5.  On every innermost reduct accepted by H the decoded trace is the whole
trace of the machine ("The entire output on halting is then available", Theorem 1).

Where the detector's `Go` holds, the `Go` of the one-crossing version holds too: its clauses
are the detector's clauses with the controls renamed, except that `Back` of a successor
control is cut down to `F(u,u)`, and in plain mode `u` holds at every node.
-/
import STape.Output
namespace STape
open Tm

variable {k : Nat} {Q Qc : Type} {α β : Type}

/-- `Weak ρ e e′`: the test `e′` is the test `e` with its named flags renamed along `ρ` and
some parts replaced by `u` or `v`. -/
inductive Weak (ρ : α → β → Prop) : Ex α → Ex β → Prop
  | u {e : Ex α} : Weak ρ e .u
  | v {e : Ex α} : Weak ρ e .v
  | flag {n : α} {n' : β} : ρ n n' → Weak ρ (.flag n) (.flag n')
  | F {p q : Ex α} {p' q' : Ex β} : Weak ρ p p' → Weak ρ q q' → Weak ρ (.F p q) (.F p' q')
  | R {p : Ex α} {p' : Ex β} : Weak ρ p p' → Weak ρ (.R p) (.R p')
  | L {p : Ex α} {p' : Ex β} : Weak ρ p p' → Weak ρ (.L p) (.L p')
  | or {p q : Ex α} {p' q' : Ex β} : Weak ρ p p' → Weak ρ q q' → Weak ρ (.or p q) (.or p' q')

section weak
variable {ρ : α → β → Prop} {e : Ex α} {e' : Ex β}

theorem weak_f0 (h : Weak ρ e e') : Weak ρ (f0 e) (f0 e') := .F h .u

theorem weak_Rpow (j : Nat) (h : Weak ρ e e') : Weak ρ (Rpow j e) (Rpow j e') := by
  induction j with
  | zero => exact h
  | succ j ih => exact .R ih

theorem weak_cellEx (j : Nat) (h : Weak ρ e e') : Weak ρ (cellEx j e) (cellEx j e') :=
  .or (.F (weak_Rpow j (.F h .u)) .v) (.R (.F (weak_Rpow j (.F h .u)) .v))

theorem weak_pathEx (p : List Instr) (h : Weak ρ e e') : Weak ρ (pathEx p e) (pathEx p e') := by
  induction p with
  | nil => exact h
  | cons i p ih =>
    cases i with
    | F0 => exact .F ih .u
    | F1 => exact .F .u ih
    | R => exact .R ih
    | L => exact .L ih

/-- In plain mode a weaker test holds wherever the stronger one does, if every clause of a
flag has a weaker clause of the renamed flag. -/
theorem weak_holds {cl : α → List (Clause α)} {cl' : β → List (Clause β)}
    (hcl : ∀ n n', ρ n n' → ∀ c, c ∈ cl n → ∃ c', c' ∈ cl' n' ∧ Weak ρ c.toEx c'.toEx) :
    ∀ (t : Tm) {e : Ex α} {e' : Ex β}, Weak ρ e e' →
      holds .plain cl t e = true → holds .plain cl' t e' = true := by
  intro t
  induction t with
  | S =>
    intro e e' hw
    induction hw with
    | u => intro _; rw [holds_u]; rfl
    | v => intro _; rw [holds_v]; rfl
    | flag _ =>
      intro h
      obtain ⟨c, _, hh⟩ := holds_flag.mp h
      cases c with
      | F p q => obtain ⟨_, _, heq, _⟩ := holds_F.mp hh; cases heq
      | R p => obtain ⟨_, _, heq, _⟩ := holds_R.mp hh; cases heq
      | L p => obtain ⟨_, _, heq, _⟩ := holds_L.mp hh; cases heq
    | F _ _ _ _ => intro h; obtain ⟨_, _, heq, _⟩ := holds_F.mp h; cases heq
    | R _ _ => intro h; obtain ⟨_, _, heq, _⟩ := holds_R.mp h; cases heq
    | L _ _ => intro h; obtain ⟨_, _, heq, _⟩ := holds_L.mp h; cases heq
    | or _ _ ihp ihq =>
      intro h
      rcases holds_or.mp h with h1 | h2
      · exact holds_or.mpr (.inl (ihp h1))
      · exact holds_or.mpr (.inr (ihq h2))
  | app l r ihl ihr =>
    have hform : ∀ {e : Ex α} {e' : Ex β}, Weak ρ e e' → (∃ c : Clause α, e = c.toEx) →
        holds .plain cl (l ⬝ r) e = true → holds .plain cl' (l ⬝ r) e' = true := by
      intro e e' hw hc h
      cases hw with
      | u => rw [holds_u]; rfl
      | v => rw [holds_v]; rfl
      | flag _ => obtain ⟨c, hc⟩ := hc; cases c <;> cases hc
      | F hp hq =>
        obtain ⟨hlab, h1, h2⟩ := holds_F_app.mp h
        exact holds_F_app.mpr ⟨hlab, ihl hp h1, ihr hq h2⟩
      | R hp =>
        obtain ⟨hlab, h1⟩ := holds_R_app.mp h
        exact holds_R_app.mpr ⟨hlab, ihr hp h1⟩
      | L hp =>
        obtain ⟨hlab, h1⟩ := holds_L_app.mp h
        exact holds_L_app.mpr ⟨hlab, ihl hp h1⟩
      | or _ _ => obtain ⟨c, hc⟩ := hc; cases c <;> cases hc
    intro e e' hw
    induction hw with
    | u => intro _; rw [holds_u]; rfl
    | v => intro _; rw [holds_v]; rfl
    | flag hρ =>
      intro h
      obtain ⟨c, hc, hh⟩ := holds_flag.mp h
      obtain ⟨c', hc', hw'⟩ := hcl _ _ hρ c hc
      exact holds_flag.mpr ⟨c', hc', hform hw' ⟨c, rfl⟩ hh⟩
    | F hp hq _ _ => intro h; exact hform (.F hp hq) ⟨.F _ _, rfl⟩ h
    | R hp _ => intro h; exact hform (.R hp) ⟨.R _, rfl⟩ h
    | L hp _ => intro h; exact hform (.L hp) ⟨.L _, rfl⟩ h
    | or _ _ ihp ihq =>
      intro h
      rcases holds_or.mp h with h1 | h2
      · exact holds_or.mpr (.inl (ihp h1))
      · exact holds_or.mpr (.inr (ihq h2))

end weak

namespace Machine
variable (M : Machine k Qc)

/-- Forget the symbol remembered in a control of the one-crossing version. -/
def forget : Fl k (Qc × Option (Fin k)) → Fl k Qc
  | .go c o => .go c.1 o
  | .back c o => .back c.1 o
  | .seek c o i d => .seek c.1 o i d
  | .fork c o i d => .fork c.1 o i d

theorem weak_next (q : Qc) (tag : Option (Fin k)) (s : Fin k) :
    Weak (fun a b => a = forget b) (M.nextEx q s) (M.once.nextEx (q, tag) s) :=
  .R (weak_f0 (.flag rfl))

/-- Every clause of the detector has a weaker clause of the one-crossing version. -/
theorem once_weak : ∀ (n : Fl k Qc) (n' : Fl k (Qc × Option (Fin k))), n = forget n' →
    ∀ c, c ∈ M.clauses n →
      ∃ c', c' ∈ M.once.clauses n' ∧ Weak (fun a b => a = forget b) c.toEx c'.toEx := by
  have hgo : ∀ (q : Qc) (tag : Option (Fin k)) (o : Side) (c : Clause (Fl k Qc)),
      c ∈ M.goClauses q o → ∃ c', c' ∈ M.once.goClauses (q, tag) o ∧
        Weak (fun a b => a = forget b) c.toEx c'.toEx := by
    intro q tag o c hc
    cases hh : M.once.halts (q, tag) with
    | true =>
      obtain ⟨p, r, rfl⟩ := M.goClause_F hc
      exact ⟨.F .u .u, by simp [Machine.goClauses, hh], .F .u .u⟩
    | false =>
      cases tag with
      | some s => exact absurd hh (by simp [Machine.once])
      | none =>
        have hq : M.halts q = false := by simpa [Machine.once] using hh
        simp only [Machine.goClauses, hq, Bool.false_eq_true, ite_false, List.mem_map,
          List.mem_filter, decide_eq_true_eq] at hc
        obtain ⟨i, ⟨_, hi⟩, rfl⟩ := hc
        refine ⟨.F .u (pathEx (route (6 * k) i.idx)
          (f0 (.R (.L (.flag (.seek (q, none) o i (M.d0 q o).toPtr)))))), ?_,
          .F .u (weak_pathEx _ (weak_f0 (.R (.L (.flag rfl)))))⟩
        show _ ∈ M.once.goClauses (q, none) o
        simp only [Machine.goClauses, hh, Bool.false_eq_true, ite_false, List.mem_map,
          List.mem_filter, decide_eq_true_eq]
        exact ⟨i, ⟨mem_allTags i, hi⟩, rfl⟩
  intro n n' hn c hc
  subst hn
  cases n' with
  | go c0 o =>
    obtain ⟨q, tag⟩ := c0
    exact hgo q tag o c hc
  | back c0 o =>
    obtain ⟨q, tag⟩ := c0
    have hc' : c ∈ M.goClauses q o ++ [.R (f0 (.flag (.back q o)))] := hc
    rcases List.mem_append.mp hc' with h | h
    · obtain ⟨c', h1, h2⟩ := hgo q tag o c h
      exact ⟨c', List.mem_append_left _ h1, h2⟩
    · simp only [List.mem_singleton] at h
      subst h
      exact ⟨.R (f0 (.flag (.back (q, tag) o))),
        List.mem_append_right _ (List.mem_singleton.mpr rfl), .R (weak_f0 (.flag rfl))⟩
  | seek c0 o i d =>
    obtain ⟨q, tag⟩ := c0
    rcases M.mem_seek hc with rfl | ⟨h1, h2, rfl⟩
    · exact ⟨.R (.flag (.fork (q, tag) o i d)), by simp [Machine.clauses], .R (.flag rfl)⟩
    · have h2' : (M.once.delta (q, tag) M.once.blank).1 = i.sym := h2
      refine ⟨.F (.R (cellEx i.idx (M.once.nextEx (q, tag) M.once.blank))) .u, ?_,
        .F (.R (weak_cellEx _ (M.weak_next q tag M.blank))) .u⟩
      simp [Machine.clauses, h1, h2']
  | fork c0 o i d =>
    obtain ⟨q, tag⟩ := c0
    cases d with
    | E =>
      obtain rfl := M.mem_fork_E hc
      exact ⟨.F (.flag (.seek (q, tag) o i .E)) .u, by simp [Machine.clauses],
        .F (.flag rfl) .u⟩
    | L =>
      obtain ⟨j, rfl⟩ := M.mem_fork_L hc
      refine ⟨.F (.flag (.seek (q, tag) o i j.other)) (cellEx j.idx .u), ?_,
        .F (.flag rfl) (weak_cellEx _ .u)⟩
      simp only [Machine.clauses, List.mem_map]
      exact ⟨j, mem_allTags j, rfl⟩
    | R =>
      obtain ⟨j, h1, h2, rfl⟩ := M.mem_fork_R hc
      refine ⟨.F .u (cellEx j.idx (M.once.nextEx (q, tag) j.sym)), ?_,
        .F .u (weak_cellEx _ (M.weak_next q tag j.sym))⟩
      simp only [Machine.clauses, List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨j, ⟨mem_allTags j, h1, h2⟩, rfl⟩

/-- Where the detector's `Go` holds, the `Go` of the one-crossing version holds. -/
theorem once_of_holds {q : Qc} {o : Side} {t : Tm}
    (h : holds .plain M.clauses t (.flag (.go q o)) = true) :
    holds .plain M.once.clauses t (.flag (.go (q, none) o)) = true :=
  weak_holds M.once_weak t (.flag rfl) h

/-- At an innermost reduct of a boundary at which the detector's `Go` holds, the reader
decodes every finite prefix of the machine's trace. -/
theorem readFrom_whole : ∀ (n : Nat) (q : Qc) (o : Side) (X : Env k) (t : Tm) (fuel : Nat),
    IRed (P (6 * k) ⬝ X.tm) t → holds .plain M.clauses t (.flag (.go q o)) = true →
    t.size ≤ fuel → M.trace n (cfgOf q o X) <+: M.readFrom fuel q o t
  | 0, _, _, _, _, _, _, _, _ => List.nil_prefix
  | n + 1, q, o, X, t, fuel, ht, hh, hf => by
    cases hq : M.halts q with
    | true =>
      rw [M.trace_halted (by rw [cfgOf_q]; exact hq)]
      exact List.nil_prefix
    | false =>
      have hh1 := M.once_of_holds hh
      obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by have := t.size_pos; omega⟩
      -- the next boundary and its size
      obtain ⟨r1, hw1⟩ := walk_flag_some hh1
      obtain ⟨_, hred, hsz⟩ := M.walk_cross hq ht hw1
      -- the detector's `Go` of the successor control holds there
      obtain ⟨r, hw⟩ := walk_flag_some hh
      have hd := walk_der M.clauses_pathy t _ rfl hh r hw
      obtain ⟨_, c, hc, _, hdc⟩ := der_cross M (μ := .plain) hq ht hd
      have hgo : holds .plain M.clauses (t.sub (M.crossAddr q o X))
          (.flag (.go (M.succ q o X) (M.pop q).opp)) = true :=
        holds_flag.mpr ⟨c, hc, hdc.to_holds⟩
      obtain ⟨rest, hrest⟩ := readFrom_whole n _ _ _ _ fuel hred hgo (by omega)
      rw [M.readFrom_of_holds hq ht hh1, M.trace_cfgOf hq]
      exact ⟨rest, by rw [List.cons_append, hrest]⟩

/-- On every finite innermost reduct of `E(w)` accepted by H, every finite prefix of the
machine's trace is decoded. -/
theorem read_whole (q0 : Qc) (w : List (Fin k)) {t : Tm} (ht : IRed (encode w) t)
    (h : M.accepts .plain q0 t = true) (n : Nat) :
    M.trace n ⟨q0, [], w⟩ <+: M.read q0 t := by
  have h1 := M.readFrom_whole n q0 .R (encodeEnv w) t t.size ht h (Nat.le_refl _)
  rwa [cfgOf_encode] at h1

/-- Every flag of the one-crossing version, the only thing the reader consults, is a regular
tree language, for a machine with finitely many controls. -/
theorem once_flag_regular {states : List Qc} (hall : ∀ q, q ∈ states)
    (n : Fl k (Qc × Option (Fin k))) :
    Regular (fun t => holds .plain M.once.clauses t (.flag n) = true) := by
  refine regular_holds .plain M.once.clauses
    (all := allFl k (states.flatMap fun q => (q, none) :: (List.finRange k).map fun s =>
      (q, some s))) (mem_allFl ?_) n
  rintro ⟨q, tag⟩
  refine List.mem_flatMap.mpr ⟨q, hall q, ?_⟩
  cases tag with
  | none => exact .head _
  | some s => exact .tail _ (List.mem_map.mpr ⟨s, List.mem_finRange s, rfl⟩)

end Machine

namespace TM
variable (T : TM k Q)

/-- **Theorem 1, the entire output on halting.**  On every finite innermost reduct of `E(w)`
that is in `H`, the machine's trace is finite and the decoded trace is the whole of it.  No
fairness is assumed. -/
theorem output_at_halt (q0 : Q) (w : List (Fin k)) {t : Tm} (ht : IRed (encode w) t)
    (h : T.H q0 t) :
    ∃ n0, (∀ n, n0 ≤ n → T.trace n ⟨q0, [], w⟩ = T.trace n0 ⟨q0, [], w⟩) ∧
      T.decode q0 t = T.trace n0 ⟨q0, [], w⟩ := by
  obtain ⟨n0, hfull⟩ := T.trace_stable (T.theorem1_sound q0 w ht h)
  refine ⟨n0, hfull, T.decode_eq_full q0 w hfull ht ?_⟩
  obtain ⟨m, hm⟩ := T.trace_firsts n0 ⟨(q0, 0), [], w⟩
  have e : T.trace n0 ⟨q0, [], w⟩ = firsts (T.toCrossing.trace m ⟨(q0, 0), [], w⟩) := hm
  rw [e]
  exact firsts_prefix (T.toCrossing.read_whole (q0, 0) w ht h m)

end TM
end STape
