import G3.Certificate
open G3.Certificate

#eval show IO Unit from do
  let n := addresses.length
  unless n == 35238 do throw (IO.userError "wrong window count")
  unless checked do throw (IO.userError "repeated 128-bit factor")
  unless addresses.all notPeriodic do throw (IO.userError "period two")
  IO.println s!"Lean evaluation: {n} distinct, non-period-two factors of length 128"
