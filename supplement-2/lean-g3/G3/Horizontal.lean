import G3.Orbit

/-!
The column checks in crossing/compiler.py. Symbols are options with `none`
as the right padding. A pop guesses the next old symbol by reading the
current prediction. A push delays one symbol in the other direction.
-/
namespace G3.Horizontal
open Orbit Orbit.Machine

abbrev Sym (n : Nat) := Option (Fin n)
abbrev Tape (n : Nat) := List (Sym n)
abbrev Stack (n : Nat) := List (Fin n)

variable {m n k : Nat}

def decode (xs : Tape n) : Stack n := xs.filterMap id

def pad (k : Nat) (s : Stack n) : Tape n :=
  s.map some ++ List.replicate (k - s.length) none

@[simp] theorem decode_pad (k : Nat) (s : Stack n) : decode (pad k s) = s := by
  simp [decode, pad]

@[simp] theorem decode_blank (xs : Tape n) : decode (xs ++ [none]) = decode xs := by
  simp [decode]

@[simp] theorem decode_cons (x : Fin n) (xs : Tape n) :
    decode (some x :: xs) = x :: decode xs := rfl

theorem pad_length {s : Stack n} (h : s.length ≤ k) : (pad k s).length = k := by
  simp [pad]
  omega

@[simp] theorem pad_cons (k : Nat) (x : Fin n) (s : Stack n) :
    pad (k+1) (x :: s) = some x :: pad k s := by simp [pad]

@[simp] theorem pad_empty (k : Nat) : pad (n := n) (k+1) [] = none :: pad k [] := by
  simp [pad, List.replicate_succ]

theorem pad_succ {s : Stack n} (h : s.length ≤ k) :
    pad (k+1) s = pad k s ++ [none] := by
  unfold pad
  rw [show k + 1 - s.length = k - s.length + 1 by omega, List.append_assoc]
  congr 1
  induction k - s.length with
  | zero => rfl
  | succ i ih => exact congrArg (List.cons none) ih

/-- The mask bit remembers whether the previous symbol was blank. -/
def Padded (b : Bool) : Tape n → Prop
  | [] => True
  | x :: xs => (b = true → x = none) ∧ Padded x.isNone xs

theorem padded_nil {xs : Tape n} (h : Padded true xs) :
    xs = List.replicate xs.length none := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := h
    rw [hx rfl] at ht ⊢
    rw [List.length_cons, List.replicate_succ, ← ih ht]

theorem padded_pad {s : Stack n} (h : s.length ≤ k) : Padded false (pad k s) := by
  induction k generalizing s with
  | zero =>
    have : s = [] := by simpa using h
    subst s
    exact True.intro
  | succ k ih =>
    cases s with
    | nil =>
      suffices ∀ b, Padded (n := n) b (pad (k+1) []) from this _
      clear ih h
      induction k with
      | zero => exact fun _ => ⟨fun _ => rfl, True.intro⟩
      | succ k ih => rw [pad_empty]; exact fun _ => ⟨fun _ => rfl, ih _⟩
    | cons x s =>
      rw [pad_cons]
      exact ⟨by simp, ih (Nat.le_of_succ_le_succ h)⟩

theorem padded_unique {xs : Tape n} (h : Padded false xs) :
    xs = pad xs.length (decode xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨_, ht⟩ := h
    cases x with
    | none =>
      have e := padded_nil ht
      conv => lhs; rw [e]
      have d : decode (none :: xs) = [] := by
        rw [e]
        simp [decode]
      rw [d, List.length_cons, pad_empty]
      simp [pad]
    | some a => rw [decode_cons, List.length_cons, pad_cons, ← ih ht]

inductive Carry (n : Nat) where
  | copy
  | push (x : Sym n)
  | pop (x : Sym n)
  deriving DecidableEq

namespace Carry

/-- Local partial transition. All tests use just the carry and one pair
of symbols. `none` as the outer result means failure. -/
def tick : Carry n → Sym n → Sym n → Option (Carry n)
  | .copy, x, y => if x = y then some .copy else none
  | .push a, x, y => if y = a then some (.push x) else none
  | .pop a, x, y => if x = a then some (.pop y) else none

def clear : Carry n → Bool
  | .copy => true
  | .push x | .pop x => x.isNone

/-- A path ending with the zero outstanding-letter test. -/
def Path (c : Carry n) : Tape n → Tape n → Prop
  | [], [] => c.clear = true
  | x :: xs, y :: ys => ∃ d, c.tick x y = some d ∧ Path d xs ys
  | _, _ => False

variable {xs ys : Tape n} {a : Sym n}

theorem copy_iff : Path .copy xs ys ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [Path, clear]
  | cons x xs ih =>
    cases ys with
    | nil => simp [Path]
    | cons y ys => by_cases h : x = y <;> simp [Path, tick, h, ih]

theorem push_iff : Path (.push a) xs ys ↔ ys ++ [none] = a :: xs := by
  induction xs generalizing a ys with
  | nil =>
    cases ys with
    | nil => cases a <;> simp [Path, clear]
    | cons y ys =>
      have h : ys ++ [none] ≠ [] := by simp
      simp [Path, h]
  | cons x xs ih =>
    cases ys with
    | nil => simp [Path]
    | cons y ys => by_cases h : y = a <;> simp [Path, tick, h, ih]

theorem pop_iff : Path (.pop a) xs ys ↔ xs ++ [none] = a :: ys := by
  induction ys generalizing a xs with
  | nil =>
    cases xs with
    | nil => cases a <;> simp [Path, clear]
    | cons x xs => simp [Path]
  | cons y ys ih =>
    cases xs with
    | nil => simp [Path]
    | cons x xs => by_cases h : x = a <;> simp [Path, tick, h, ih]

end Carry

/-- Header instruction sent to the first cell. The unselected track always
uses `hold`. An empty stack replaces nothing, even for a push. -/
inductive Action (n : Nat) where
  | hold
  | pop (old : Fin n)
  | set (old : Sym n) (a : Fin n)
  | push (old a b : Fin n)
  | empty
  deriving DecidableEq

namespace Action

def ofRule (x : Sym n) (u : Stack n) : Action n :=
  match x, u with
  | none, [] => .empty
  | some a, [] => .pop a
  | _, [a] => .set x a
  | some a, [b, c] => .push a b c
  | _, _ => .hold

/-- The first tick checks the proposal, writes a symbol and initializes
one of the three carries. -/
def first : Action n → Sym n → Sym n → Option (Carry n)
  | .hold, x, y => Carry.copy.tick x y
  | .pop a, x, y => if x = some a then some (.pop y) else none
  | .set v a, x, y => if x = v ∧ y = some a then some .copy else none
  | .push v a b, x, y => if x = some v ∧ y = some a then some (.push (some b)) else none
  | .empty, x, y => if x = none ∧ y = none then some .copy else none

def Check (p : Action n) (xs ys : Tape n) : Prop :=
  Padded false xs ∧
  match xs, ys with
  | x :: xt, y :: yt => ∃ c, p.first x y = some c ∧ c.Path xt yt
  | _, _ => False

variable {xs ys : Tape n} {v : Sym n} {u : Stack n}

theorem hold_sound (h : Check .hold xs ys) : ys = xs := by
  obtain ⟨_, h⟩ := h
  cases xs <;> cases ys <;> try contradiction
  obtain ⟨c, t, r⟩ := h
  simp only [first, Carry.tick] at t
  split at t
  · cases t
    simp_all [Carry.copy_iff]
  · contradiction

theorem hold_complete {s : Stack n} (h : s.length ≤ k+1) :
    Check .hold (pad (k+1) s) (pad (k+1) s) := by
  refine ⟨padded_pad h, ?_⟩
  have l := pad_length h
  cases e : pad (k+1) s with
  | nil => rw [e] at l; simp at l
  | cons x xs => exact ⟨.copy, by simp [first, Carry.tick], Carry.copy_iff.mpr rfl⟩

private theorem split_rule (h : u.length ≤ if v.isSome then 2 else 1) :
    (v = none ∧ u = []) ∨ (∃ a, v = some a ∧ u = []) ∨
    (∃ a, u = [a]) ∨ (∃ a b c, v = some a ∧ u = [b,c]) := by
  cases v <;> cases u with
  | nil => simp
  | cons b u =>
    cases u with
    | nil => simp
    | cons c u =>
      have : u = [] := by simp at h <;> simp_all
      subst u
      simp_all

theorem rule_sound (len : u.length ≤ if v.isSome then 2 else 1)
    (h : Check (ofRule v u) xs ys) :
    (decode xs).head? = v ∧ decode ys = u ++ (decode xs).tail := by
  obtain ⟨pad, h⟩ := h
  cases xs with
  | nil => cases ys <;> contradiction
  | cons x xs =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨c, tick, path⟩ := h
      rcases split_rule len with ⟨rfl,rfl⟩ | ⟨a,rfl,rfl⟩ | ⟨a,rfl⟩ | ⟨a,b,d,rfl,rfl⟩
      · simp [ofRule, first] at tick
        obtain ⟨⟨rfl,rfl⟩,rfl⟩ := tick
        rw [Carry.copy_iff] at path
        rw [path] at pad ⊢
        have e := padded_nil pad.2
        rw [e]
        simp [decode]
      · simp [ofRule, first] at tick
        obtain ⟨rfl,rfl⟩ := tick
        have e := congrArg decode (Carry.pop_iff.mp path)
        rw [decode_blank] at e
        simp [e]
      · simp [ofRule, first] at tick
        obtain ⟨⟨rfl,rfl⟩,rfl⟩ := tick
        rw [← Carry.copy_iff.mp path]
        cases x with
        | some a => simp
        | none =>
          have e := padded_nil pad.2
          rw [e]
          simp [decode]
      · simp [ofRule, first] at tick
        obtain ⟨⟨rfl,rfl⟩,rfl⟩ := tick
        have e := congrArg decode (Carry.push_iff.mp path)
        rw [decode_blank, decode_cons] at e
        simp [e]

theorem rule_complete {s : Stack n}
    (len : u.length ≤ if s.head?.isSome then 2 else 1)
    (old : s.length ≤ k+1) (new : (u ++ s.tail).length ≤ k+1) :
    Check (ofRule s.head? u) (pad (k+1) s) (pad (k+1) (u ++ s.tail)) := by
  refine ⟨padded_pad old, ?_⟩
  rcases split_rule len with ⟨e,rfl⟩ | ⟨a,e,rfl⟩ | ⟨a,rfl⟩ | ⟨a,b,c,e,rfl⟩
  · have : s = [] := by simpa using e
    subst s
    rw [pad_empty]
    simp [first, ofRule, Carry.copy_iff]
  · cases s with
    | nil => contradiction
    | cons x s =>
      simp at e
      subst x
      have h : s.length ≤ k := Nat.le_of_succ_le_succ old
      rw [pad_cons]
      simp only [List.tail_cons, List.nil_append]
      have ex : ∃ y ys, pad (k+1) s = y :: ys := by
        have h' := pad_length (Nat.le_succ_of_le h)
        cases t : pad (k+1) s <;> simp_all
      obtain ⟨y,ys,t⟩ := ex
      rw [t]
      exact ⟨.pop y, by simp [ofRule, first], Carry.pop_iff.mpr ((pad_succ h).symm.trans t)⟩
  · cases s <;> simp [pad_empty, pad_cons, ofRule, first, Carry.copy_iff]
  · cases s with
    | nil => contradiction
    | cons x s =>
      simp at e
      subst x
      simp only [List.tail_cons, List.cons_append, List.nil_append, List.length_cons] at new ⊢
      rw [pad_cons, pad_cons]
      exact ⟨.push (some c), by simp [ofRule, first], Carry.push_iff.mpr
        ((pad_succ (s := c :: s) (Nat.le_of_succ_le_succ new)).symm.trans (pad_cons ..))⟩

end Action
end G3.Horizontal
