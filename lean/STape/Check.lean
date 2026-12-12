/-
Cross-checks of the executable Lean definitions against the reference programs
(star.py, tape.py, automaton.py), by `#eval` on concrete values.  Alphabet `0`, `1`, `_`
(k = 3 symbols, 18 tags).  Expected values are those of wolfram/selftest-output.txt.
-/
import STape.Library
namespace STape
open Tm

/-- The symbols `0`, `1`, `_` as indices 0, 1, 2. -/
def w101 : List (Fin 3) := [1, 0, 1]

/-- info: 707 -/
#guard_msgs in #eval (P 18).leaves
/-- info: 1414 -/
#guard_msgs in #eval (encode ([] : List (Fin 3))).leaves
/-- info: 3628 -/
#guard_msgs in #eval (encode w101).leaves

end STape
