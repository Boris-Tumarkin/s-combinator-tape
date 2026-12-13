import G3.Compiler

namespace G3.Encoding
open Orbit (Machine)
open PacketRows (Packet)
open Vertical (Label slotsB)
variable {m n : Nat}

/-- Residual of either grant at a B cell, up to the outgoing r run. -/
def piece (first : Bool) (B : Label m n) : Supply.Word :=
  plain (Seams.suffix (k m n) first (Seams.outB (k m n) (slotsB B) []))

def InsideGrant (M : Machine m n) (p : Packet m n) (s : Supply.Word) : Prop :=
  (∃ first : Bool, s = piece first (p.2.1.B M) ++ finish M p) ∨
  (∃ h, p.2.2 = some h ∧
    s = piece false (h.B M) ++ tail (k m n) (Vertical.color h.kind) [])

end G3.Encoding

