/-
Stage 2, part 5.  Lemma 3 (Section 4): one crossing pops the old top and pushes the written
symbol.  This file is the part of Lemma 3 about the *meaning* of the new environment: the
search result of Section 5, the environment `X'` built by the restart, and its two stacks.
That the reader's path really ends at `P·X'` is proved with the detectors (Sound.lean).
-/
import STape.Library
namespace STape

variable {k : Nat}

/-- Popping a stack with infinitely many blanks beyond its finite part: an empty stack
returns blank and stays empty. -/
def popStack (blank : Fin k) : List (Fin k) → Fin k × List (Fin k)
  | [] => (blank, [])
  | s :: r => (s, r)

/-- The result of the search of Section 5: the base `P` or the stored cell reached. -/
inductive Found (k : Nat) where
  | base : Found k
  | cell (j : Tag k) (V : Env k) : Found k

/-- The search: at `P` the result is the base.  At `D(⟨U,Dᵉ(Mⱼ(V))⟩)` with `j = (s,b,c)`, the
R result is that cell, the L result is the result for `U, c`, the E result is the result
for `U, E`. -/
def Env.find : Env k → Ptr → Found k
  | .base, _ => .base
  | .cons _ _ j V, .R => .cell j V
  | .cons U _ j _, .L => U.find j.other
  | .cons U _ _ _, .E => U.find .E

@[simp] theorem Env.stack_E (X : Env k) : X.stack .E = [] := by cases X <;> rfl

theorem Env.find_E : ∀ (X : Env k), X.find .E = .base
  | .base => rfl
  | .cons U _ _ _ => by simp [Env.find, Env.find_E U]

/-- The search computes the requested stack: empty at the base, and at a cell with tag
`j = (s,b,c)` and tail environment `V` the top is `s` and the rest is `V.b`. -/
theorem Env.stack_find : ∀ (Y : Env k) (d : Ptr),
    Y.stack d = match Y.find d with
      | .base => []
      | .cell j V => j.sym :: V.stack j.tail.toPtr
  | .base, d => by cases d <;> rfl
  | .cons U e j V, .E => by simp [Env.find, Env.find_E U]
  | .cons U e j V, .L => by
    simp only [Env.stack, Env.find]
    exact Env.stack_find U j.other
  | .cons U e j V, .R => rfl

/-- The symbol read by a search result. -/
def Found.read (blank : Fin k) : Found k → Fin k
  | .base => blank
  | .cell j _ => j.sym

/-- The pointer check of a crossing: the menu entry's third component `a` must equal the
tail pointer `b` of the cell reached, or `E` at the base ("require a = b", "require a = E"). -/
def Found.ptrOK (a : Ptr) : Found k → Prop
  | .base => a = .E
  | .cell j _ => a = j.tail.toPtr

/-- The environment `X' = D(A')` after a crossing from `X` with menu entry `i`, when the
search for the popped side returned `f`: `A' = ⟨X, D(W)⟩` at the base (empty pop) and
`A' = ⟨V, W⟩` at a cell with tail environment `V`, where `W = Mᵢ(X)`. -/
def Env.cross (X : Env k) (i : Tag k) : Found k → Env k
  | .base => .cons X true i X
  | .cell _ V => .cons V false i X

/-- **Lemma 3.**  The crossing from `X` with entry `i = (w,t,a)` that pops the logical side
`d` removes exactly the old top of `X.d`, returning blank when necessary: the symbol read is
the top (or blank) and `X'.L` is the rest of `X.d`.  It pushes exactly the written symbol on
the other stack: `X'.R` is `w` followed by `X.t`.  (In a crossing `t` is the side opposite
`d`, so `X.t` is the opposite stack.) -/
theorem lemma3 (blank : Fin k) (X : Env k) (i : Tag k) (d : Ptr)
    (hptr : (X.find d).ptrOK i.other) :
    (X.find d).read blank = (popStack blank (X.stack d)).1 ∧
    (X.cross i (X.find d)).stack .L = (popStack blank (X.stack d)).2 ∧
    (X.cross i (X.find d)).stack .R = i.sym :: X.stack i.tail.toPtr := by
  rw [Env.stack_find X d]
  cases hf : X.find d with
  | base =>
    rw [hf] at hptr
    simp only [Found.ptrOK] at hptr
    simp [Found.read, popStack, Env.cross, Env.stack, hptr]
  | cell j V =>
    rw [hf] at hptr
    simp only [Found.ptrOK] at hptr
    simp [Found.read, popStack, Env.cross, Env.stack, hptr]

end STape
