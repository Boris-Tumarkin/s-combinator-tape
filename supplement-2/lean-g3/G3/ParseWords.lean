import G3.ParseEnds

/-! The canonical chunk spells the actual remaining menu words. -/
namespace G3.Encoding.Parse
open Supply PacketRows
open Packets (front)
open Orbit (Machine)
open RowWord (pen last Q D pick interior suffix)
open Vertical (roleA color)
variable {m n : Nat} {M : Machine m n} {c : Chunk m n} {a : Token m n}

def stream (M : Machine m n) (xs : List (Packet m n)) : Word :=
  blocks M xs ++ (front (k m n) (terminal m n) ++ [.minus])

def Chunk.ending (M : Machine m n) (c : Chunk m n) : Word :=
  match c.endPair with
  | none => qEnd m n ++ grant (k m n) [.minus]
  | some p => finish M p ++ stream M c.rest

private theorem shift₂ (z : Strip m n) (p : Packet m n) (l : Nat) :
    (List.range' 2 l).filterMap (pick (prepend p z)) =
      (List.range' 0 l).filterMap (pick z) := by
  rw [List.range'_eq_map_range,List.range'_eq_map_range,
    List.filterMap_map,List.filterMap_map]
  have e : pick (prepend p z) ∘ (fun i => 2+i) = pick z ∘ (fun i => 0+i) := by
    funext i
    simp only [Function.comp_apply,Nat.zero_add,Nat.add_comm 2 i]
    rfl
  rw [e]

private theorem shift₁ (z : Strip m n) (p : Token m n) (l : Nat) :
    (List.range' 1 l).filterMap (pick (addHead p z)) =
      (List.range' 0 l).filterMap (pick z) := by
  rw [List.range'_eq_map_range,List.range'_eq_map_range,
    List.filterMap_map,List.filterMap_map]
  have e : pick (addHead p z) ∘ (fun i => 1+i) = pick z ∘ (fun i => 0+i) := by
    funext i
    simp only [Function.comp_apply,Nat.zero_add,Nat.add_comm 1 i]
    rfl
  rw [e]

private theorem interior_pair {p : Packet m n} {z : Strip m n} (w : 2 ≤ z.width)
    (a : Allowed M p) (o : p.2.2 = none) :
    interior (prepend p z) 0 = p :: interior z 0 := by
  have x : pick (prepend p z) 0 = some p := by
    change (if p.1.role then some (p.1,p.2.1,none) else none) = some p
    rw [ite_eq_left a.2.2.2.1,← o]
  have y : pick (prepend p z) 1 = none := by
    rw [pick,ite_eq_right (by change ¬p.2.1.role = true; rw [a.2.2.2.2.1]; decide)]
  rw [interior,interior,show (prepend p z).width-2-0 = z.width-2-0+1+1 by
    change z.width+2-2-0 = _; omega,List.range'_succ,List.range'_succ]
  rw [List.filterMap_cons,x,List.filterMap_cons,y]
  exact congrArg (List.cons p) (shift₂ z p _)

private theorem interior_base (h : c.Valid M) :
    interior c.base 0 = c.pairs := by
  have t := h.ordinary
  unfold Chunk.base
  generalize c.pairs = ps at t ⊢
  have w (ys : List (Packet m n)) : 2 ≤ (ys.foldr prepend (endStrip c.endPair)).width := by
    cases ys with
    | nil => exact Nat.le_refl _
    | cons _ xs => exact Nat.le_add_left _ _
  induction ps with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨a,_,o⟩ := t p (.head _)
    rw [List.foldr_cons,interior_pair (w xs) a o,ih (fun _ e => t _ (.tail _ e))]

theorem Chunk.interior_eq (h : c.Valid M) (o : Option (Token m n)) (head : HeaderOK M o) :
    interior (c.strip o) 0 = c.pairs := by
  cases o with
  | none => exact interior_base h
  | some p =>
    have w : 2 ≤ c.base.width := (c.boundary none).1
    have x : pick (addHead p c.base) 0 = none := by
      rw [pick,ite_eq_right (by change ¬p.role = true; rw [head.2.1]; decide)]
    change interior (addHead p c.base) 0 = _
    rw [← interior_base h,interior,interior,show (addHead p c.base).width-2-0 = c.base.width-2-0+1 by
      change c.base.width+1-2-0 = _; omega,List.range'_succ,List.filterMap_cons,x]
    exact shift₁ c.base p _

set_option maxRecDepth 4000 in
theorem Chunk.spell (h : c.Valid M) (o : Option (Token m n)) (head : HeaderOK M o) :
    stream M c.list = suffix M (c.strip o) 0 (c.ending M) := by
  rw [stream,Chunk.list,blocks_append,blocks_append,List.append_assoc,List.append_assoc,
    suffix,Chunk.interior_eq h o head,(c.boundary o).2.1,(c.boundary o).2.2,Chunk.ending]
  cases t : c.endPair with
  | none =>
    rw [h.done t]
    simp only [Option.toList,blocks,List.flatMap_nil,List.nil_append,front_append,
      Encoding.terminal,pair_append,List.append_assoc]
    simp only [fixed,Option.getD,Token.A,Token.B,Token.datum,Token.kind,Token.src,
      Token.dst,terminalA,terminalB,grant,List.append_nil]
  | some p =>
    change blocks M c.pairs ++ (blocks M [p] ++ (blocks M c.rest ++ _)) =
      blocks M c.pairs ++ front _ (pair p.1.A (p.2.1.B M) (finish M p ++ stream M c.rest))
    have e : blocks M [p] = front (k m n) (packet M p) := by simp [blocks]
    rw [e,front_append,packet,pair_append]
    rfl

theorem split_spell {xs : List (Packet m n)} (h : ValidList M xs)
    (o : Option (Token m n)) (head : HeaderOK M o) :
    stream M xs = suffix M ((split M xs).strip o) 0 ((split M xs).ending M) := by
  have e := Chunk.spell (split_valid h) o head
  rw [split_list] at e
  exact e

end G3.Encoding.Parse
