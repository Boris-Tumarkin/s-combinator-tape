import G3.RowWords

/-!
Canonical grouping by physical B-last packets. Nothing about the data
checked on either visit enters this grouping.
-/
namespace G3.Encoding.Parse
open Supply PacketRows
open Orbit (Machine Config)
open Horizontal (ControlState)
variable {m n : Nat} {M : Machine m n}

structure Chunk (m n : Nat) where
  pairs : List (Packet m n)
  endPair : Option (Packet m n)
  rest : List (Packet m n)

/-- The fixed terminal packet is used if there is no variable last B. -/
def split (_M : Machine m n) : List (Packet m n) → Chunk m n
  | [] => ⟨[],none,[]⟩
  | p::xs =>
    if p.2.1.shape = .last then ⟨[],some p,xs⟩ else
      let c := split _M xs
      ⟨p::c.pairs,c.endPair,c.rest⟩

def ValidList (M : Machine m n) (xs : List (Packet m n)) :=
  ∀ p ∈ xs, Allowed M p

structure Chunk.Valid (M : Machine m n) (c : Chunk m n) : Prop where
  ordinary : ∀ p ∈ c.pairs, Allowed M p ∧ p.2.1.shape ≠ .last ∧ p.2.2 = none
  last : ∀ p, c.endPair = some p → Allowed M p ∧ p.2.1.shape = .last
  done : c.endPair = none → c.rest = []
  rest : ValidList M c.rest

def HeaderOK (M : Machine m n) : Option (Token m n) → Prop
  | none => True
  | some a => a.legal M ∧ a.role = false ∧ a.shape = .header

def fixed (m n : Nat) : Packet m n :=
  let s : ControlState n := ⟨0,0,false,.first .hold,.first .hold⟩
  let a : Token m n := ⟨⟨.F,0,none,0⟩,.pen,⟨none,none,none,none⟩,
    s,s,false,fun _ => none⟩
  (a,{a with shape := .last},none)

def endStrip (o : Option (Packet m n)) : Strip m n :=
  let p := o.getD (fixed m n)
  ⟨2,fun i => if i = 0 then p.1 else p.2.1⟩

def prepend (p : Packet m n) (z : Strip m n) : Strip m n :=
  ⟨z.width+2,fun i => match i with
    | 0 => p.1
    | 1 => p.2.1
    | j+2 => z.atPos j⟩

def addHead (h : Token m n) (z : Strip m n) : Strip m n :=
  ⟨z.width+1,fun i => match i with
    | 0 => h
    | j+1 => z.atPos j⟩

def Chunk.base (c : Chunk m n) : Strip m n :=
  c.pairs.foldr prepend (endStrip c.endPair)

def Chunk.strip (c : Chunk m n) : Option (Token m n) → Strip m n
  | none => c.base
  | some h => addHead h c.base

def Chunk.list (c : Chunk m n) := c.pairs ++ c.endPair.toList ++ c.rest

theorem split_list (M : Machine m n) (xs : List (Packet m n)) :
    (split M xs).list = xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rw [split]
    split
    · rfl
    · exact congrArg (List.cons p) ih

theorem split_valid {xs : List (Packet m n)} (h : ValidList M xs) :
    (split M xs).Valid M := by
  induction xs with
  | nil => exact ⟨by simp [split],by simp [split],fun _ => rfl,by simp [split,ValidList]⟩
  | cons p xs ih =>
    have a := h p (.head _)
    have b : ValidList M xs := fun q t => h q (.tail _ t)
    rw [split]
    split
    next e =>
      refine ⟨by simp,?_,by simp,b⟩
      intro q k
      cases k
      exact ⟨a,e⟩
    next e =>
      have c := ih b
      refine ⟨?_,c.last,c.done,c.rest⟩
      intro q k
      rcases List.mem_cons.mp k with rfl|k
      · have z := a.2.2.2.2.2.2.2
        simp [e] at z
        exact ⟨a,e,z⟩
      · exact c.ordinary q k

theorem split_smaller {xs : List (Packet m n)} {p : Packet m n}
    (h : (split M xs).endPair = some p) : (split M xs).rest.length < xs.length := by
  have e := congrArg List.length (split_list M xs)
  simp only [Chunk.list,List.length_append,h,Option.toList,List.length_cons,List.length_nil] at e
  omega

end G3.Encoding.Parse
