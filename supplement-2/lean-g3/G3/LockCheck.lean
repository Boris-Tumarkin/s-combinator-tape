import G3.Connect
import G3.Decoder

/-!
# Kernel certificate for the six generated locks

For each 128-bit key, two table lookups return a proposed address number.
We check the left inverse identity, which implies uniqueness without reducing
a large hash set in the kernel. The table generator is outside the proof.
-/
namespace G3.Certificate.Finite
open Reading

def addBit (n : Nat) (b : Bool) : Nat := 2*n + if b then 1 else 0

def pack (w : Word) : Nat := w.foldl addBit 0

def verify (base bits : Nat) : Nat → Bool
  | 0 => true
  | n+1 =>
    let k := (bits >>> (5872 - n)) % 2^128
    (decodeKey k == base + n) && ((k >>> 2) != k % 2^126) && verify base bits n

-- Check one word at a time to bound peak memory.
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

theorem verify0 : verify 0 (pack (lock 1)) 5873 := by decide +kernel
theorem verify1 : verify 5873 (pack (lock 2)) 5873 := by decide +kernel
theorem verify2 : verify 11746 (pack (lock 3)) 5873 := by decide +kernel
theorem verify3 : verify 17619 (pack (bar (lock 1))) 5873 := by decide +kernel
theorem verify4 : verify 23492 (pack (bar (lock 2))) 5873 := by decide +kernel
theorem verify5 : verify 29365 (pack (bar (lock 3))) 5873 := by decide +kernel

end G3.Certificate.Finite

