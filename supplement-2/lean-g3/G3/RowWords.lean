import G3.Compiler
import G3.SeamsHistory

/-! Literal spellings of the packets of a row. The terminal pair is
separated from the variable list and is inserted exactly once. -/
namespace G3.Encoding
open Supply PacketRows
open Packets (front)
open Orbit (Machine Config)
open Vertical (Label slotsA slotsB color)
variable {m n : Nat} {M : Machine m n} {a : Strip m n}

def blocks (M : Machine m n) (xs : List (Packet m n)) : Word :=
  xs.flatMap (fun p => front (k m n) (packet M p))

theorem blocks_append (M : Machine m n) (xs ys : List (Packet m n)) :
    blocks M (xs ++ ys) = blocks M xs ++ blocks M ys := List.flatMap_append

theorem pair_append (a b : Label m n) (x y : Word) :
    pair a b x ++ y = pair a b (x ++ y) := by
  simp only [pair,decorated,outA,outB,grants,List.append_assoc]

theorem front_append (j : Nat) (x y : Word) :
    front j x ++ y = front j (x ++ y) := List.append_assoc ..

namespace RowWord

def pick (a : Strip m n) (i : Nat) : Option (Packet m n) :=
  if (a.atPos i).role then some (a.atPos i,a.atPos (i+1),none) else none

def interior (a : Strip m n) (i : Nat) : List (Packet m n) :=
  (List.range' i (a.width-2-i)).filterMap (pick a)

def pen (a : Strip m n) := a.atPos (a.width-2)
def last (a : Strip m n) := a.atPos (a.width-1)

theorem roles (p : Packed M a) : 2 ≤ a.width ∧ (pen a).role = true ∧
    (last a).role = false := by
  have := p.pos
  have w : 2 ≤ a.width := by
    apply Decidable.byContradiction
    intro h
    have k := (p.head 0 p.pos).mpr rfl
    have t := (p.last 0 p.pos).mpr (by omega)
    rw [k] at t
    contradiction
  have r : (a.atPos (a.width-1)).role = false := p.last_role (by omega)
  have e := p.flip (a.width-2) (by omega)
  rw [show a.width-2+1 = a.width-1 by omega,r] at e
  exact ⟨w,by simpa [pen] using e.symm,r⟩

private theorem select (p : Packed M a) (o : Option (Token m n)) (t : Bool) :
    items a o t = interior a 0 ++ if t then [] else [(pen a,last a,o)] := by
  obtain ⟨w,l,r⟩ := roles p
  let f (i : Nat) : Option (Packet m n) :=
    if i+1 < a.width ∧ (a.atPos i).role = true ∧ (t = true → i+2 ≠ a.width) then
      some (a.atPos i,a.atPos (i+1),if i+2 = a.width then o else none)
    else none
  change (List.range a.width).filterMap f = _
  have e : List.range a.width = List.range (a.width-2) ++ [a.width-2,a.width-1] := by
    conv => lhs; rw [show a.width = a.width-2+1+1 by omega,List.range_succ,List.range_succ]
    rw [show a.width-2+1 = a.width-1 by omega]
    simp
  have r₁ : (List.range (a.width-2)).filterMap f = interior a 0 := by
    simp only [interior,Nat.sub_zero,← List.range_eq_range']
    suffices ∀ xs : List Nat, (∀ i ∈ xs, i < a.width-2) →
        xs.filterMap f = xs.filterMap (pick a) from
      this _ (fun _ h => List.mem_range.mp h)
    intro xs h
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      have hi := h i (.head _)
      have u : f i = pick a i := by
        simp [f,pick,show i+1 < a.width by omega,show i+2 ≠ a.width by omega]
      rw [List.filterMap_cons,List.filterMap_cons,u,ih (fun j y => h j (.tail _ y))]
  rw [e,List.filterMap_append,r₁]
  unfold pen last at *
  have y : a.width-2+1 = a.width-1 := by omega
  have z : a.width-2+2 = a.width := by omega
  have x : a.width-1+1 = a.width := by omega
  have d : a.width-1 < a.width := by omega
  cases t <;> simp [f,y,z,x,d,l]

theorem items_trim (p : Packed M a) : items a none true = interior a 0 := by
  rw [select p]
  simp

/-- All unconsumed A,B pairs starting at i, with x immediately after
the final B body and its r positives. -/
def suffix (M : Machine m n) (a : Strip m n) (i : Nat) (x : Word) : Word :=
  blocks M (interior a i) ++ front (k m n) (pair (pen a).A ((last a).B M) x)

theorem suffix_append (M : Machine m n) (a : Strip m n) (i : Nat) (x y : Word) :
    suffix M a i x ++ y = suffix M a i (x ++ y) := by
  rw [suffix,suffix,List.append_assoc,front_append,pair_append]

theorem blocks_row (p : Packed M a) (o : Option (Token m n)) :
    blocks M (items a o false) = suffix M a 0 (finish M (pen a,last a,o)) := by
  rw [select p,blocks_append]
  simp [blocks,suffix,packet]

theorem skip_header (_p : Packed M a) (h : (a.atPos 0).role = false) (x : Word) :
    suffix M a 0 x = suffix M a 1 x := by
  have e : interior a 0 = interior a 1 := by
    unfold interior
    cases a.width-2 with
    | zero => rfl
    | succ j => simp [List.range'_succ,pick,h]
  rw [suffix,suffix,e]

set_option maxRecDepth 4000 in
theorem lead_pair (p : Packed M a) (i : Nat) (hi : i < a.width)
    (u : (a.atPos i).role = true) (x : Word) :
    suffix M a i x = front (k m n)
      (pair (a.atPos i).A ((a.atPos (i+1)).B M)
        (if i+2 = a.width then x else
          tail (k m n) (color (a.atPos (i+1)).kind) (suffix M a (i+2) x))) := by
  have w : i+1 < a.width := by
    have t : i+1 ≠ a.width := fun e => by rw [p.last_role e] at u; contradiction
    omega
  by_cases j : i+2 = a.width
  · rw [ite_eq_left j]
    unfold suffix interior pen last
    rw [show a.width-2-i = 0 by omega,show a.width-2 = i by omega,
      show a.width-1 = i+1 by omega]
    rfl
  · rw [ite_eq_right j]
    have t : i+2 < a.width := by omega
    have v : (a.atPos (i+1)).role = false := by rw [p.flip i w,u]; rfl
    have l : (a.atPos (i+2)).role = true := by rw [p.flip _ t,v]; rfl
    have r : i+3 ≠ a.width := fun e => by rw [p.last_role e] at l; contradiction
    have e : interior a i =
        (a.atPos i,a.atPos (i+1),none) :: interior a (i+2) := by
      rw [interior,interior,show a.width-2-i = (a.width-2-(i+2))+1+1 by omega]
      rw [List.range'_succ,List.range'_succ]
      simp only [List.filterMap_cons,pick,u,v,↓reduceIte,Bool.false_eq_true]
    have no : (a.atPos (i+1)).shape ≠ .last := fun e => j ((p.last _ w).mp e)
    have q : finish M (a.atPos i,a.atPos (i+1),none) =
        tail (k m n) (color (a.atPos (i+1)).kind) [] := by simp [finish,no]
    rw [suffix,e,blocks,List.flatMap_cons,List.append_assoc,packet,q,front_append,pair_append]
    simp only [suffix,blocks,tail,List.append_nil]

theorem terminal_row (p : Packed M a) (t : Terminal M a) :
    blocks M (items a none true) ++ front (k m n) (terminal m n) =
    suffix M a 0 (qEnd m n ++ grant (k m n) []) := by
  rw [items_trim p,suffix,pen,last,t.1,t.2]
  rfl

theorem first_row (M : Machine m n) (x : Config m n) :
    firstPart M x = front (2*k m n) (suffix M (launch M x) 0 (qEnd m n)) := by
  unfold firstPart opening
  rw [items_trim (launch_packed M x)]
  rfl

end RowWord
end G3.Encoding
