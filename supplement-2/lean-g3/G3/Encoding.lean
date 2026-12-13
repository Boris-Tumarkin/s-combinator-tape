import G3.PacketHistory
import G3.SeamsSuffix
import G3.Extension
import G3.WordShape

/-!
The signed packet alphabet. Erasing numerical event tags recovers the
two-reader words exactly. Only outA can introduce a tagged positive.
-/
namespace G3.Encoding
open Supply
open Certificate (lock)
open Reading (bar slots run P N)
open Vertical (Label slotsA slotsB color)
open Orbit (Machine Config)

variable {m n : Nat}

def sign : Bool → Sign
  | true => .plus none
  | false => .minus

def plain (w : Reading.Word) : Word := w.map sign

def mark (a : Label m n) : Option Nat :=
  a.datum.marked.map (fun sym => match a.datum.old with
    | .inl q => Machine.tag q sym
    | .inr _ => 10)

def stamp (a : Label m n) : Word := (mark a).toList.map (fun j => .plus (some j))

def outA (k : Nat) (a : Label m n) (x : Word) : Word :=
  plain (Reading.preA (k-1) false) ++ stamp a ++
    plain (lock 1 ++ slots (lock 2) (slotsA a) ++ run (k-2) N) ++ x

def outB (k : Nat) (b : Label m n) (x : Word) : Word :=
  plain (Seams.outB k (slotsB b) []) ++ x

def grant (k : Nat) (x : Word) : Word := plain (Seams.grant k []) ++ x
def grants (k : Nat) (x : Word) : Word := plain (Seams.grants k []) ++ x
def tail (k : Nat) (c : Bool) (x : Word) : Word := plain (Seams.tail k c []) ++ x
def decorated (k : Nat) (c : Bool) (x : Word) : Word := plain (Seams.decorated k c []) ++ x
def core (k : Nat) : Word := plain (Seams.uCore k)
def dFront (k r : Nat) : Word := plain (Seams.dFront k r)
def qFront (k r : Nat) : Word := plain (Seams.qFront k r)

@[simp] theorem bit_sign (b : Bool) : bit (sign b) = b := by cases b <;> rfl

@[simp] theorem bit_plain (w : Reading.Word) : (plain w).map bit = w := by
  induction w <;> simp_all [plain]

@[simp] theorem bit_stamp (a : Label m n) :
    (stamp a).map bit = if a.datum.marked.isSome then [P] else [] := by
  unfold stamp mark
  cases a.datum.marked <;> rfl

@[simp] theorem bit_outA (k : Nat) (a : Label m n) (x : Word) :
    (outA k a x).map bit =
    Seams.outA k a.datum.marked.isSome (slotsA a) (x.map bit) := by
  simp [outA,Seams.outA,Reading.preA,Reading.lead,List.append_assoc]

@[simp] theorem bit_outB (k : Nat) (b : Label m n) (x : Word) :
    (outB k b x).map bit = Seams.outB k (slotsB b) (x.map bit) := by
  simp [outB,Seams.outB]

@[simp] theorem bit_grant (k : Nat) (x : Word) :
    (grant k x).map bit = Seams.grant k (x.map bit) := by simp [grant,Seams.grant]

@[simp] theorem bit_grants (k : Nat) (x : Word) :
    (grants k x).map bit = Seams.grants k (x.map bit) := by
  simp [grants,Seams.grants,Seams.sepB,Seams.grant]

@[simp] theorem bit_tail (k : Nat) (c : Bool) (x : Word) :
    (tail k c x).map bit = Seams.tail k c (x.map bit) := by
  cases c <;> simp [tail,Seams.tail,Seams.sepA]

@[simp] theorem bit_decorated (k : Nat) (c : Bool) (x : Word) :
    (decorated k c x).map bit = Seams.decorated k c (x.map bit) := by
  cases c <;> simp [decorated,Seams.decorated,Seams.sepA]

@[simp] theorem bit_core (k : Nat) : (core k).map bit = Seams.uCore k := bit_plain _
@[simp] theorem bit_dFront (k r : Nat) : (dFront k r).map bit = Seams.dFront k r := bit_plain _
@[simp] theorem bit_qFront (k r : Nat) : (qFront k r).map bit = Seams.qFront k r := bit_plain _

end G3.Encoding
