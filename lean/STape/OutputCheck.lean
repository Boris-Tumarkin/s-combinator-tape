/-
Run-time checks of the output reader on parallel-tick snapshots (compare Count.lean: the
one-crossing machine `one` is first accepted by H at parallel tick 20).

These are evaluations, not proofs; the theorems are in Reader.lean and Output.lean.
-/
import STape.Output
import STape.Count
namespace STape
namespace Count

/- The crossing machine `one`, started in the control `false`: nothing is decoded at tick 19;
the one crossing (control `false`, symbol read `0` = blank) is decoded at ticks 20, 21, 22. -/
/-- info: [[], [(false, 0)], [(false, 0)], [(false, 0)]] -/
#guard_msgs in
#eval (List.range 4).map fun n => one.read false (ticks (19 + n) start1)

/- Started in the halting control nothing is decoded. -/
/-- info: [[], [], []] -/
#guard_msgs in
#eval (List.range 3).map fun n => one.read true (ticks n start1)

/-- A Turing machine over the alphabet {blank}: the state `false` moves right and enters the
halting state `true`. -/
def oneTM : TM 1 Bool where
  blank := 0
  halts := fun q => q
  delta := fun _ s => (s, false, true)

/- Its trace on the empty word is the single transition `(false, 0)`; the decoded trace is
empty at tick 19 and is that transition at ticks 20 and 21, where H accepts. -/
/-- info: ([(false, 0)], [([], false), ([(false, 0)], true), ([(false, 0)], true)]) -/
#guard_msgs in
#eval (oneTM.trace 5 ⟨false, [], []⟩,
  (List.range 3).map fun n =>
    (oneTM.decode false (ticks (19 + n) start1),
      oneTM.toCrossing.accepts .plain (false, 0) (ticks (19 + n) start1)))

/-- A Turing machine over the alphabet {blank}: the state `false` moves left and enters the
halting state `true` (three crossings). -/
def leftTM : TM 1 Bool where
  blank := 0
  halts := fun q => q
  delta := fun _ s => (s, true, true)

/- Its trace on the empty word is the single transition `(false, 0)`.  The transition is issued
at its first crossing, so the whole trace is decoded at ticks 20 and 21, where H does not
accept yet: membership in H is sufficient for the whole trace (`TM.output_at_halt`), not
necessary. -/
/-- info: ([(false, 0)], [([], false), ([(false, 0)], false), ([(false, 0)], false)]) -/
#guard_msgs in
#eval (leftTM.trace 5 ⟨false, [], []⟩,
  (List.range 3).map fun n =>
    (leftTM.decode false (ticks (19 + n) start1),
      leftTM.toCrossing.accepts .plain (false, 0) (ticks (19 + n) start1)))

end Count
end STape
