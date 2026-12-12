/-
Stage 4, part 1.  A deterministic Turing machine and its compilation into a crossing machine
by the tape convention of Section 1.

The tape is two stacks around a gap placed immediately before the scanned square, each with
its nearest symbol on top and infinitely many blank squares beyond its finite part (popping
an empty stack returns blank and leaves it empty).  The scanned square is the top of the
right stack.
-/
import STape.Machine
namespace STape

variable {k : Nat} {Q : Type}

/-- A deterministic one-tape Turing machine over the alphabet `{0,…,k-1}`: the blank, the set
of halting states, and for a state and a scanned symbol the symbol written, the direction
(`true` = left) and the next state. -/
structure TM (k : Nat) (Q : Type) where
  blank : Fin k
  halts : Q → Bool
  delta : Q → Fin k → Fin k × Bool × Q

namespace TM
variable (T : TM k Q)

/-- One machine step on a configuration `(state, left stack, right stack)`: read the scanned
square (the top of the right stack), write, and move the head right or left. -/
def step (c : Cfg k Q) : Cfg k Q :=
  let s := (popStack T.blank c.right).1
  let r := (popStack T.blank c.right).2
  match T.delta c.q s with
  | (w, false, q') => ⟨q', w :: c.left, r⟩
  | (w, true, q') => ⟨q', (popStack T.blank c.left).2, (popStack T.blank c.left).1 :: w :: r⟩

/-- The machine reaches a halting state from the configuration `c`. -/
inductive HaltsFrom : Cfg k Q → Prop
  | halt {c : Cfg k Q} : T.halts c.q = true → HaltsFrom c
  | step {c : Cfg k Q} : T.halts c.q = false → HaltsFrom (T.step c) → HaltsFrom c

/-- The machine halts on the input word `w`, started in state `q0` with the head on the first
symbol of `w` and blanks elsewhere. -/
def HaltsOn (q0 : Q) (w : List (Fin k)) : Prop := T.HaltsFrom ⟨q0, [], w⟩

/-- **The tape convention** (Section 1).  A control is a state with a phase in `{0,1,2}`.
Phase 0 pops the right stack and applies the transition; an ordinary right move is that one
crossing with the prescribed write.  For a left move the same written crossing is followed by
two crossings to the left (phases 2 and 1), each writing back exactly the symbol read.  A
halting control is a halting state in phase 0. -/
def toCrossing : Machine k (Q × Fin 3) where
  blank := T.blank
  halts := fun c => c.2.val == 0 && T.halts c.1
  pop := fun c => if c.2.val = 0 then .R else .L
  delta := fun c s =>
    if c.2.val = 0 then
      match T.delta c.1 s with
      | (w, false, q') => (w, (q', 0))
      | (w, true, q') => (w, (q', 2))
    else (s, (c.1, ⟨c.2.val - 1, by omega⟩))

/-- A crossing to the left that writes back the symbol read. -/
def shiftL (blank : Fin k) (p : List (Fin k) × List (Fin k)) : List (Fin k) × List (Fin k) :=
  ((popStack blank p.1).2, (popStack blank p.1).1 :: p.2)

/-- The two stacks after the remaining `j` extra crossings of a left move. -/
def settle (blank : Fin k) : Nat → List (Fin k) × List (Fin k) → List (Fin k) × List (Fin k)
  | 0, p => p
  | j + 1, p => settle blank j (shiftL blank p)

/-- The machine configuration that a crossing configuration is on its way to. -/
def ahead (c : Cfg k (Q × Fin 3)) : Cfg k Q :=
  ⟨c.q.1, (settle T.blank c.q.2.val (c.left, c.right)).1,
    (settle T.blank c.q.2.val (c.left, c.right)).2⟩

theorem step_eq (q : Q) (l r : List (Fin k)) :
    T.step ⟨q, l, r⟩ =
      match T.delta q (popStack T.blank r).1 with
      | (w, false, q') => ⟨q', w :: l, (popStack T.blank r).2⟩
      | (w, true, q') =>
        ⟨q', (popStack T.blank l).2,
          (popStack T.blank l).1 :: w :: (popStack T.blank r).2⟩ := rfl

theorem next_phase0 (q : Q) (l r : List (Fin k)) :
    T.toCrossing.next ⟨(q, 0), l, r⟩ =
      match T.delta q (popStack T.blank r).1 with
      | (w, false, q') => ⟨(q', 0), w :: l, (popStack T.blank r).2⟩
      | (w, true, q') => ⟨(q', 2), w :: l, (popStack T.blank r).2⟩ := by
  simp only [Machine.next, toCrossing]
  rcases hd : T.delta q (popStack T.blank r).1 with ⟨w, b, q'⟩
  cases b <;> simp

theorem next_phase_pos (q : Q) (j : Fin 3) (hj : j.val ≠ 0) (l r : List (Fin k)) :
    T.toCrossing.next ⟨(q, j), l, r⟩ =
      ⟨(q, ⟨j.val - 1, by omega⟩), (shiftL T.blank (l, r)).1, (shiftL T.blank (l, r)).2⟩ := by
  have hj' : j ≠ 0 := fun h => hj (by rw [h]; rfl)
  simp [Machine.next, toCrossing, shiftL, hj']

/-- Backward simulation: if the crossing machine halts from `c`, the Turing machine halts
from the configuration `c` is on its way to. -/
theorem halts_of_crossing {c : Cfg k (Q × Fin 3)} (h : T.toCrossing.HaltsFrom c) :
    T.HaltsFrom (T.ahead c) := by
  induction h with
  | @halt c hq =>
    obtain ⟨⟨q, j⟩, l, r⟩ := c
    simp only [toCrossing, Bool.and_eq_true, beq_iff_eq] at hq
    obtain ⟨hj, hq⟩ := hq
    have hj' : j = 0 := Fin.ext hj
    subst hj'
    exact .halt hq
  | @step c hq _ ih =>
    obtain ⟨⟨q, ⟨j, hj⟩⟩, l, r⟩ := c
    cases j with
    | zero =>
      have hq' : T.halts q = false := by simpa [toCrossing] using hq
      refine .step hq' ?_
      show T.HaltsFrom (T.step ⟨q, l, r⟩)
      have e : T.toCrossing.next ⟨(q, ⟨0, hj⟩), l, r⟩ = _ := T.next_phase0 q l r
      rw [e] at ih
      rw [T.step_eq]
      rcases hd : T.delta q (popStack T.blank r).1 with ⟨w, b, q'⟩
      rw [hd] at ih
      cases b with
      | false => exact ih
      | true => exact ih
    | succ j =>
      have e := T.next_phase_pos q ⟨j + 1, hj⟩ (by simp) l r
      rw [e] at ih
      exact ih

/-- Forward simulation: one machine step is one crossing (right move) or three crossings
(left move). -/
theorem crossing_of_halts {c : Cfg k Q} (h : T.HaltsFrom c) :
    T.toCrossing.HaltsFrom ⟨(c.q, 0), c.left, c.right⟩ := by
  induction h with
  | @halt c hq => exact .halt (by simpa [toCrossing] using hq)
  | @step c hq _ ih =>
    obtain ⟨q, l, r⟩ := c
    have hq0 : T.toCrossing.halts (q, (0 : Fin 3)) = false := by simpa [toCrossing] using hq
    refine .step hq0 ?_
    rw [T.next_phase0 q l r]
    rw [T.step_eq] at ih
    rcases hd : T.delta q (popStack T.blank r).1 with ⟨w, b, q'⟩
    rw [hd] at ih
    cases b with
    | false => exact ih
    | true =>
      have h2 : T.toCrossing.halts (q', (2 : Fin 3)) = false := by simp [toCrossing]
      have h1 : T.toCrossing.halts (q', (1 : Fin 3)) = false := by simp [toCrossing]
      refine .step h2 ?_
      show T.toCrossing.HaltsFrom
        (T.toCrossing.next ⟨(q', 2), w :: l, (popStack T.blank r).2⟩)
      rw [T.next_phase_pos q' 2 (by decide)]
      refine .step h1 ?_
      show T.toCrossing.HaltsFrom
        (T.toCrossing.next ⟨(q', 1), l, w :: (popStack T.blank r).2⟩)
      rw [T.next_phase_pos q' 1 (by decide)]
      exact ih

/-- **The Turing machine halts on `w` exactly if its crossing machine does.** -/
theorem halts_iff (q0 : Q) (w : List (Fin k)) :
    T.HaltsOn q0 w ↔ T.toCrossing.HaltsFrom ⟨(q0, 0), [], w⟩ :=
  ⟨fun h => T.crossing_of_halts h, fun h => T.halts_of_crossing h⟩

end TM
end STape