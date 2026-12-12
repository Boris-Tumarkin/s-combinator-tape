/-
Cross-check by evaluation.  The Lean detector of Detector.lean is compiled here to a flat
bottom-up automaton as Section 5 ("Compilation and acceptance") describes: every intermediate
child test gets one Boolean flag, and a clause is a tuple (flag, label, left flag, right
flag).  The numbers of flags and clauses for the increment machine of demo.py are then
compared with the numbers printed by the Python reference (results.txt) and by the Wolfram
port (selftest-output.txt): 4276 flags and 9637 clauses, 4278 flags in guarded mode.

This file proves nothing; it only shows that the Lean definition of the detector, compiled,
has the same size as the two independent implementations.
-/
import STape.Machine
import Std.Data.HashMap
import Std.Data.HashSet
namespace STape
namespace Count

/-- Compiler state: the flags (keyed by what they test) and the set of clauses. -/
structure CState where
  bits : Std.HashMap (List Nat) Nat := {}
  rules : Std.HashSet (Nat × Nat × Nat × Nat) := {}

abbrev CM := StateM CState

/-- The flag with this key, created if new. -/
def newBit (key : List Nat) : CM Nat := do
  let s ← get
  match s.bits[key]? with
  | some n => pure n
  | none =>
    let n := s.bits.size
    set { s with bits := s.bits.insert key n }
    pure n

def putRule (flag lab l r : Nat) : CM Unit :=
  modify fun s => { s with rules := s.rules.insert (flag, lab, l, r) }

variable {k : Nat} {Qc : Type}

def encFl (enc : Qc → Nat) : Fl k Qc → List Nat
  | .go q o => [1, enc q, o.code]
  | .back q o => [2, enc q, o.code]
  | .seek q o i d => [3, enc q, o.code, i.idx, d.code]
  | .fork q o i d => [4, enc q, o.code, i.idx, d.code]

/-- Flag 0 is ⊤.  In guarded mode flag 1 is IR and flag 2 is IR+. -/
def uBit : Mode → Nat
  | .plain => 0
  | .guarded => 1

def vBit : Mode → Nat
  | .plain => 0
  | .guarded => 2

mutual
/-- The flag of a child test.  A label test gets a flag keyed by its label and child flags,
with one clause; a disjunction gets one flag with the clauses of its alternatives. -/
def flagOf (μ : Mode) (enc : Qc → Nat) : Ex (Fl k Qc) → CM Nat
  | .u => pure (uBit μ)
  | .v => pure (vBit μ)
  | .flag n => newBit (encFl enc n)
  | .F p q => do
    let a ← flagOf μ enc p
    let b ← flagOf μ enc q
    let f ← newBit [5, 0, a, b]
    putRule f 0 a b
    pure f
  | .R p => do
    let b ← flagOf μ enc p
    let f ← newBit [5, 1, 0, b]
    putRule f 1 0 b
    pure f
  | .L p => do
    let a ← flagOf μ enc p
    let f ← newBit [5, 2, a, 0]
    putRule f 2 a 0
    pure f
  | .or p q => do
    let x ← altsOf μ enc p
    let y ← altsOf μ enc q
    let as := x ++ y
    let f ← newBit (6 :: as.flatMap fun (a, b, c) => [a, b, c])
    for (lab, l, r) in as do putRule f lab l r
    pure f
/-- The alternatives (label, left flag, right flag) of a test at its own node. -/
def altsOf (μ : Mode) (enc : Qc → Nat) : Ex (Fl k Qc) → CM (List (Nat × Nat × Nat))
  | .F p q => do
    let a ← flagOf μ enc p
    let b ← flagOf μ enc q
    pure [(0, a, b)]
  | .R p => do
    let b ← flagOf μ enc p
    pure [(1, 0, b)]
  | .L p => do
    let a ← flagOf μ enc p
    pure [(2, a, 0)]
  | .or p q => do
    let x ← altsOf μ enc p
    let y ← altsOf μ enc q
    pure (x ++ y)
  | _ => pure []
end

/-- The named flags of control `q` and orientation `o`. -/
def named (M : Machine k Qc) (q : Qc) (o : Side) : List (Fl k Qc) :=
  [.go q o, .back q o] ++
    (if M.halts q then [] else
      ((allTags k).filter fun i => i.tail ≠ M.d0 q o).flatMap fun i =>
        [Ptr.L, Ptr.R, Ptr.E].flatMap fun d => [.seek q o i d, .fork q o i d])

/-- Compile all clauses of the machine over the given list of controls. -/
def compile (M : Machine k Qc) (μ : Mode) (enc : Qc → Nat) (controls : List Qc) : CM Unit := do
  for q in controls do
    for o in [Side.L, Side.R] do
      for n in named M q o do
        let f ← newBit (encFl enc n)
        for c in M.clauses n do
          let as ← altsOf μ enc c.toEx
          for (lab, l, r) in as do putRule f lab l r

def initState : Mode → CState
  | .plain => { bits := (({} : Std.HashMap (List Nat) Nat).insert [0] 0) }
  | .guarded =>
    { bits := ((({} : Std.HashMap (List Nat) Nat).insert [0] 0).insert [0, 1] 1).insert [0, 2] 2 }

/-- (number of flags, number of clauses). -/
def counts (M : Machine k Qc) (μ : Mode) (enc : Qc → Nat) (controls : List Qc) : Nat × Nat :=
  let s := ((compile M μ enc controls).run (initState μ)).2
  (s.bits.size, s.rules.size)

/-! ### The increment machine of demo.py

States `scan, carry, home, print, halt` = 0…4; symbols `0, 1, _` = 0, 1, 2; blank `_`.
A control is (state, phase): phase 0 pops R and applies the table; a left move takes two
more crossings (phases 2, 1) which pop L and write back the read symbol. -/

/-- (write, moves left, next state). -/
def incrTable (q : Fin 5) (s : Fin 3) : Fin 3 × Bool × Fin 5 :=
  match q.val, s.val with
  | 0, 2 => (2, true, 1)      -- scan, _  → _, L, carry
  | 0, _ => (s, false, 0)     -- scan, s  → s, R, scan
  | 1, 1 => (0, true, 1)      -- carry, 1 → 0, L, carry
  | 1, _ => (1, true, 2)      -- carry, 0 or _ → 1, L, home
  | 2, 2 => (2, false, 3)     -- home, _  → _, R, print
  | 2, _ => (s, true, 2)      -- home, s  → s, L, home
  | 3, 2 => (2, false, 4)     -- print, _ → _, R, halt
  | 3, _ => (s, false, 3)     -- print, s → s, R, print
  | _, _ => (s, false, 4)

def incr : Machine 3 (Fin 5 × Fin 3) where
  blank := 2
  halts := fun (q, j) => j.val == 0 && q.val == 4
  pop := fun (_, j) => if j.val = 0 then .R else .L
  delta := fun (q, j) s =>
    if j.val = 0 then
      let (w, left, p) := incrTable q s
      (w, (p, if left then 2 else 0))
    else (s, (q, ⟨j.val - 1, by omega⟩))

def incrControls : List (Fin 5 × Fin 3) :=
  (List.finRange 5).flatMap fun q => (List.finRange 3).map fun j => (q, j)

def incrEnc (c : Fin 5 × Fin 3) : Nat := 3 * c.1.val + c.2.val

/-- info: (4276, 9637) -/
#guard_msgs in
#eval counts incr .plain incrEnc incrControls

/-- info: (4278, 9637) -/
#guard_msgs in
#eval counts incr .guarded incrEnc incrControls

/-! ### Run-time checks of acceptance on parallel-tick snapshots

A tiny machine over the alphabet {blank}: the control `false` makes one crossing to the right
and enters the halting control `true`. -/

def one : Machine 1 Bool where
  blank := 0
  halts := fun q => q
  pop := fun _ => .R
  delta := fun _ s => (s, true)

def start1 : Tm := encode ([] : List (Fin 1))

/- Started in the halting control: not accepted before the boundary F appears; accepted by
both detectors after one tick; after one more tick H still accepts, H⁺ does not (its arms
have been opened). -/
/-- info: [(false, false), (true, true), (true, false)] -/
#guard_msgs in
#eval (List.range 3).map fun n =>
  (one.accepts .plain true (ticks n start1), one.accepts .guarded true (ticks n start1))

/- One crossing: H rejects parallel tick 19 and accepts parallel tick 20 (451114 leaves). -/
/-- info: (451114, false, true) -/
#guard_msgs in
#eval
  let t := ticks 19 start1
  ((tick t).leaves, one.accepts .plain false t, one.accepts .plain false (tick t))

end Count
end STape
