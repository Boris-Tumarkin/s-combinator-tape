/-
The crossing machine of the tape convention (Section 1) as a transition system on two
stacks, and the configuration represented by an environment and an orientation (Section 4).
-/
import STape.Detector
import STape.Lemma3
namespace STape

variable {k : Nat} {Qc : Type}

/-- A configuration: the control and the two physical stacks on the two sides of the gap,
each with its nearest symbol on top (and infinitely many blanks beyond its finite part). -/
structure Cfg (k : Nat) (Qc : Type) where
  q : Qc
  left : List (Fin k)
  right : List (Fin k)

namespace Machine
variable (M : Machine k Qc)

/-- One crossing: pop the physical side `p(q)` (blank if empty), read its symbol `s`, push
the written symbol on the opposite side, and change control, by `δ(q,s) = (w,q′)`. -/
def next (c : Cfg k Qc) : Cfg k Qc :=
  match M.pop c.q with
  | .L =>
    ⟨(M.delta c.q (popStack M.blank c.left).1).2, (popStack M.blank c.left).2,
      (M.delta c.q (popStack M.blank c.left).1).1 :: c.right⟩
  | .R =>
    ⟨(M.delta c.q (popStack M.blank c.right).1).2,
      (M.delta c.q (popStack M.blank c.right).1).1 :: c.left, (popStack M.blank c.right).2⟩

/-- The machine reaches a halting control from the configuration `c`. -/
inductive HaltsFrom : Cfg k Qc → Prop
  | halt {c : Cfg k Qc} : M.halts c.q = true → HaltsFrom c
  | step {c : Cfg k Qc} : M.halts c.q = false → HaltsFrom (M.next c) → HaltsFrom c

end Machine

/-- The configuration represented by control `q`, orientation `o` (the physical side
currently represented by logical R) and environment `X`. -/
def cfgOf (q : Qc) (o : Side) (X : Env k) : Cfg k Qc :=
  match o with
  | .R => ⟨q, X.stack .L, X.stack .R⟩
  | .L => ⟨q, X.stack .R, X.stack .L⟩

@[simp] theorem cfgOf_q (q : Qc) (o : Side) (X : Env k) : (cfgOf q o X).q = q := by
  cases o <;> rfl

/-- The initial configuration: control `q₀`, the input word on the right, orientation R. -/
theorem cfgOf_encode (q0 : Qc) (w : List (Fin k)) :
    cfgOf q0 .R (encodeEnv w) = ⟨q0, [], w⟩ := by
  simp [cfgOf, encodeEnv_stack_L, encodeEnv_stack_R]

/-- **Lemma 3 at the level of configurations.**  Let `d₀` be the logical pop side at control
`q` and orientation `o`, let the search of `X` on `d₀` return `f`, and let `i = (w,t,a)` be a
menu entry with `t` opposite `d₀`, pointer `a` passing the check, and `w` the write of the
machine on the symbol read.  Then the configuration represented after the restart, by the
successor control, the orientation opposite `p(q)` and `X' = cross X i f`, is exactly the
machine's next configuration. -/
theorem cross_cfg (M : Machine k Qc) (q : Qc) (o : Side) (X : Env k) (i : Tag k)
    (hi : i.tail ≠ M.d0 q o) (hptr : (X.find (M.d0 q o).toPtr).ptrOK i.other)
    (hw : (M.delta q ((X.find (M.d0 q o).toPtr).read M.blank)).1 = i.sym) :
    cfgOf (M.delta q ((X.find (M.d0 q o).toPtr).read M.blank)).2 (M.pop q).opp
        (X.cross i (X.find (M.d0 q o).toPtr)) = M.next (cfgOf q o X) := by
  obtain ⟨h1, h2, h3⟩ := lemma3 M.blank X i (M.d0 q o).toPtr hptr
  rw [h1] at hw ⊢
  cases hp : M.pop q <;> cases o <;>
    simp only [Machine.d0, hp, ite_true, ite_false, reduceCtorEq, Side.toPtr] at hi h2 h3 hw ⊢ <;>
    cases ht : i.tail <;> simp only [ht, ne_eq, not_true_eq_false, reduceCtorEq] at hi <;>
    simp only [ht] at h3 <;>
    simp [cfgOf, Machine.next, hp, Side.opp, h2, h3, hw]

end STape
