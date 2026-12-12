/-
Stage 5, part 7.  The bound on the number of crossings in `Machine.read` is harmless.

`Machine.read q0 t` runs the reader `Machine.readFrom` with the size of `t` as a bound on the
number of crossings.  On every tree, not only on reducts of `E(w)`, a walk from `Go` that
ends at a `Back` flag ends at a strictly smaller node, so every bound that is at least the
size of the tree gives the same reading.  The reader is therefore one function of the tree.

The proofs were written by the independent review of Stage 5 and are included unchanged in
substance.
-/
import STape.Reader
namespace STape
open Tm

variable {k : Nat} {Qc : Type} {α : Type} {μ : Mode} {cl : α → List (Clause α)}

/-- The end of a walk is a node of the tree walked; below a label test at an application it is
a node of a child. -/
theorem walk_size : ∀ (t : Tm),
    (∀ (c : Clause α) (r : α × Tm), walk μ cl t c.toEx = some r → r.2.size < t.size) ∧
    (∀ (e : Ex α) (r : α × Tm), walk μ cl t e = some r → r.2.size ≤ t.size) := by
  intro t
  induction t with
  | S =>
    have hform : ∀ (c : Clause α) (r : α × Tm), walk μ cl S c.toEx = some r →
        r.2.size < S.size := by
      intro c r hw
      cases c <;> simp [Clause.toEx, walk, Ex.walkNode] at hw
    refine ⟨hform, ?_⟩
    intro e
    induction e with
    | u => intro r h; rw [walk_u] at h; cases h
    | v => intro r h; rw [walk_v] at h; cases h
    | flag n =>
      intro r h
      rw [walk_flag] at h
      obtain ⟨c, _, hf⟩ := mem_of_findSome h
      split at hf
      · cases hw : walk μ cl S c.toEx with
        | some r' =>
          rw [hw] at hf
          have e1 : r' = r := by simpa using hf
          subst e1
          exact Nat.le_of_lt (hform c r' hw)
        | none =>
          rw [hw] at hf
          have e1 : (n, S) = r := by simpa using hf
          subst e1
          exact Nat.le_refl _
      · cases hf
    | F p q _ _ => intro r h; exact Nat.le_of_lt (hform (.F p q) r h)
    | R p _ => intro r h; exact Nat.le_of_lt (hform (.R p) r h)
    | L p _ => intro r h; exact Nat.le_of_lt (hform (.L p) r h)
    | or p q ihp ihq =>
      intro r h
      rw [walk_or] at h
      split at h
      · exact ihp r h
      · exact ihq r h
  | app l r ihl ihr =>
    have hform : ∀ (c : Clause α) (x : α × Tm), walk μ cl (l ⬝ r) c.toEx = some x →
        x.2.size < (l ⬝ r).size := by
      intro c x hw
      cases c with
      | F p q =>
        have hw' : (walk μ cl l p).or (walk μ cl r q) = some x := hw
        cases hwl : walk μ cl l p with
        | some x' =>
          rw [hwl] at hw'
          have e1 : x' = x := by simpa using hw'
          subst e1
          have := ihl.2 p x' hwl
          simp only [Tm.size]
          omega
        | none =>
          rw [hwl] at hw'
          have hw'' : walk μ cl r q = some x := hw'
          have := ihr.2 q x hw''
          simp only [Tm.size]
          omega
      | R p =>
        have hw' : walk μ cl r p = some x := hw
        have := ihr.2 p x hw'
        simp only [Tm.size]
        omega
      | L p =>
        have hw' : walk μ cl l p = some x := hw
        have := ihl.2 p x hw'
        simp only [Tm.size]
        omega
    refine ⟨hform, ?_⟩
    intro e
    induction e with
    | u => intro x h; rw [walk_u] at h; cases h
    | v => intro x h; rw [walk_v] at h; cases h
    | flag n =>
      intro x h
      rw [walk_flag] at h
      obtain ⟨c, _, hf⟩ := mem_of_findSome h
      split at hf
      · cases hw : walk μ cl (l ⬝ r) c.toEx with
        | some x' =>
          rw [hw] at hf
          have e1 : x' = x := by simpa using hf
          subst e1
          exact Nat.le_of_lt (hform c x' hw)
        | none =>
          rw [hw] at hf
          have e1 : (n, l ⬝ r) = x := by simpa using hf
          subst e1
          exact Nat.le_refl _
      · cases hf
    | F p q _ _ => intro x h; exact Nat.le_of_lt (hform (.F p q) x h)
    | R p _ => intro x h; exact Nat.le_of_lt (hform (.R p) x h)
    | L p _ => intro x h; exact Nat.le_of_lt (hform (.L p) x h)
    | or p q ihp ihq =>
      intro x h
      rw [walk_or] at h
      split at h
      · exact ihp x h
      · exact ihq x h

namespace Machine
variable (M : Machine k Qc)

/-- A walk from `Go` that ends at a `Back` flag ends at a strictly smaller node (any tree, any
machine). -/
theorem walk_go_back_size {q c : Qc} {o o' : Side} {t x : Tm}
    (hw : walk .plain M.clauses t (.flag (.go q o)) = some (.back c o', x)) :
    x.size < t.size := by
  rw [walk_flag] at hw
  obtain ⟨cl', hc, hf⟩ := mem_of_findSome hw
  split at hf
  · cases hw2 : walk .plain M.clauses t cl'.toEx with
    | some r' =>
      rw [hw2] at hf
      have e1 : r' = (.back c o', x) := by simpa using hf
      subst e1
      exact (walk_size t).1 cl' _ hw2
    | none =>
      rw [hw2] at hf
      simp at hf
  · cases hf

/-- **The fuel is harmless.**  On every tree, every fuel that is at least the size of the tree
gives the same reading. -/
theorem readFrom_fuel : ∀ (f1 f2 : Nat) (q : Qc) (o : Side) (t : Tm),
    t.size ≤ f1 → t.size ≤ f2 → M.readFrom f1 q o t = M.readFrom f2 q o t := by
  intro f1
  induction f1 with
  | zero => intro f2 q o t h; have := t.size_pos; omega
  | succ f1 ih =>
    intro f2 q o t h1 h2
    obtain ⟨f2, rfl⟩ : ∃ f, f2 = f + 1 := ⟨f2 - 1, by have := t.size_pos; omega⟩
    rw [readFrom_succ, readFrom_succ]
    cases hq : M.halts q with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      cases hw : walk .plain M.once.clauses t (.flag (.go (q, none) o)) with
      | none => rfl
      | some r =>
        obtain ⟨n, x⟩ := r
        cases n with
        | go _ _ => rfl
        | seek _ _ _ _ => rfl
        | fork _ _ _ _ => rfl
        | back c o' =>
          obtain ⟨q', os⟩ := c
          cases os with
          | none => rfl
          | some s =>
            have hsz := M.once.walk_go_back_size hw
            show (q, s) :: M.readFrom f1 q' o' x = (q, s) :: M.readFrom f2 q' o' x
            rw [ih f2 q' o' x (by omega) (by omega)]

/-- `Machine.read` is the reading with any larger fuel. -/
theorem read_eq_fuel (q0 : Qc) (t : Tm) (f : Nat) (hf : t.size ≤ f) :
    M.read q0 t = M.readFrom f q0 .R t :=
  M.readFrom_fuel t.size f q0 .R t (Nat.le_refl _) hf

end Machine
end STape
