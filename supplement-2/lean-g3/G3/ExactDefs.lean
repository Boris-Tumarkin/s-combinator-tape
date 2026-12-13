import G3.EveryBranch

/-!
The exclusion obligations with the left tail of a forbidden event fixed.
At the terminal argument, only a positive whose tail can represent the
specified tree is excluded.
-/
namespace G3.ExactLow
open STape STape.Tm Supply Exclude

def Allowed (c : Config) (i : Nat) (u : Tm) (C : Data → Prop) (q : Data) : Data → Prop
  | .plus j t => (j = some i → q = .stop → ¬ Rep c u t) ∧ C (.union t q)
  | .h => C (.union .passive q) ∧ Printed C c.stock (.union .passive q)
  | .wr g => C (.union g q) ∧ Written c C (.union g q)
  | _ => True

def Can (c : Config) (i : Nat) (u : Tm) (C : Data → Prop) (p q : Data) :=
  ∀ a, Part a p → Allowed c i u C q a

def Requested (c : Config) (i : Nat) (u : Tm) (C : Data → Prop) (p : Data) : Data → Prop
  | .plus _ t => C t
  | .h => C .passive ∧ Printed C c.stock .passive
  | .wr g => C g ∧ Written c C g
  | .minus t => C t ∧ Can c i u C p t
  | _ => True

structure Closed (c : Config) (i : Nat) (u : Tm) (C : Data → Prop) : Prop where
  ordinary : ∀ p, C p → Can c i u C p p
  ask : ∀ p, C p → ∀ a, Part a p → Requested c i u C p a

end G3.ExactLow
