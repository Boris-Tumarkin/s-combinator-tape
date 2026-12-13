import G3.Halting

/-!
# A two-way tape machine as a source for the fixed-pattern reduction

Tape addresses are relative to the head. Position 0 is the scanned
square, positive positions extend right, and negative positions extend
left. The finite lists record the occupied window, with arbitrary blank
padding allowed on both sides. Unrecorded squares are blank.

The compiler uses one distinguished absorbing control and takes between
one and three stack transitions per tape step. In particular the state
and the entire tape are preserved at a halt.
-/
namespace G3.TapeSource
open Orbit (run)

abbrev State (m : Nat) := Fin (m+1)
abbrev Symbol (n : Nat) := Fin (n+1)

inductive Direction where
  | left | stay | right
  deriving DecidableEq

def Direction.offset : Direction → Int
  | .left => -1
  | .stay => 0
  | .right => 1

structure Instruction (m n : Nat) where
  next : State m
  write : Symbol n
  move : Direction

/-- State m is the halt state. Its entry in the table is ignored. -/
structure Machine (m n : Nat) where
  rule : State m → Symbol n → Instruction m n

structure Config (m n : Nat) where
  control : State m
  left : List (Symbol n)
  right : List (Symbol n)

variable {m n : Nat}

/-- Start in state zero with the head over the first input symbol. -/
def input (m : Nat) (w : List (Symbol n)) : Config m n := ⟨0,[],w⟩

def read (x : Config m n) : Int → Symbol n
  | .ofNat j => x.right[j]?.getD 0
  | .negSucc j => x.left[j]?.getD 0

theorem blank (x : Config m n) (i : Int)
    (out : i < -(x.left.length : Int) ∨ (x.right.length : Int) ≤ i) : read x i = 0 := by
  cases i with
  | ofNat j =>
    rw [Int.ofNat_eq_natCast] at out
    rw [read,List.getElem?_eq_none (by omega)]; rfl
  | negSucc j => rw [read,List.getElem?_eq_none (by omega)]; rfl

theorem scanned (x : Config m n) : read x 0 = x.right.head?.getD 0 := by
  rw [List.head?_eq_getElem?]
  rfl

def execute (x : Config m n) (a : Instruction m n) : Config m n :=
  match a.move with
  | .left => ⟨a.next,x.left.tail,x.left.head?.getD 0 :: a.write :: x.right.tail⟩
  | .stay => ⟨a.next,x.left,a.write :: x.right.tail⟩
  | .right => ⟨a.next,a.write :: x.left,x.right.tail⟩

def step (T : Machine m n) (x : Config m n) : Config m n :=
  if x.control.val = m then x else execute x (T.rule x.control (read x 0))

def Halts (T : Machine m n) (x : Config m n) : Prop :=
  ∃ t, (run (step T) x t).control.val = m

/-- A move updates just the scanned square, then translates the origin. -/
theorem execute_read (x : Config m n) (a : Instruction m n) (i : Int) :
    read (execute x a) (i - a.move.offset) =
      if i = 0 then a.write else read x i := by
  obtain ⟨q,v,d⟩ := a
  cases d with
  | left =>
    cases i with
    | ofNat j =>
      rw [show Int.ofNat j - Direction.left.offset = Int.ofNat (j+1) by
        simp only [Direction.offset,Int.ofNat_eq_natCast]; omega]
      cases j <;> simp [execute,read] <;> omega
    | negSucc j =>
      cases j with
      | zero =>
        rw [show Int.negSucc 0 - Direction.left.offset = Int.ofNat 0 by rfl]
        simp [execute,read,List.head?_eq_getElem?]
      | succ j =>
        rw [show Int.negSucc (j+1) - Direction.left.offset = Int.negSucc j by
          simp only [Direction.offset]; omega]
        simp [execute,read]
  | stay =>
    rw [show Direction.stay.offset = 0 from rfl,Int.sub_zero]
    cases i with
    | ofNat j =>
      cases j with
      | zero => rfl
      | succ j =>
        have nz : Int.ofNat (j+1) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero j)
        rw [ite_eq_right nz,read,read]
        simp [execute]
    | negSucc j => rw [ite_eq_right (Int.negSucc_ne_zero _)]; rfl
  | right =>
    cases i with
    | ofNat j =>
      cases j with
      | zero =>
        rw [show Int.ofNat 0 - Direction.right.offset = Int.negSucc 0 by rfl]
        simp [execute,read]
      | succ j =>
        rw [show Int.ofNat (j+1) - Direction.right.offset = Int.ofNat j by
          simp only [Direction.offset,Int.ofNat_eq_natCast]; omega]
        simp [execute,read] <;> omega
    | negSucc j =>
      rw [show Int.negSucc j - Direction.right.offset = Int.negSucc (j+1) by
        simp only [Direction.offset]; omega]
      simp [execute,read]

theorem step_spec (T : Machine m n) (x : Config m n) (h : x.control.val ≠ m) :
    let a := T.rule x.control (read x 0)
    (step T x).control = a.next ∧
    ∀ i : Int, read (step T x) (i - a.move.offset) =
      if i = 0 then a.write else read x i := by
  rw [step,ite_eq_right h]
  refine ⟨?_,execute_read x _⟩
  unfold execute
  split <;> rfl

/-! ## Finite control for the stack machine -/

/-- A right move retains the written letter until a push on the left.
    A left move writes on the right, pops left, then pushes the new
    scanned symbol on the right. Only a ready state can halt. -/
inductive Mode (m n : Nat) where
  | ready (q : State m)
  | pushL (q : State m) (s : Symbol n)
  | popL (q : State m)
  | pushR (q : State m) (s : Symbol n)
  deriving DecidableEq

private def modes (m n : Nat) : List (Mode m n) :=
  (List.finRange (m+1)).flatMap fun q =>
    .ready q :: .popL q :: ((List.finRange (n+1)).map (.pushL q) ++
      (List.finRange (n+1)).map (.pushR q))

private theorem covers (u : Mode m n) : u ∈ modes m n := by
  cases u with
  | ready q => exact List.mem_flatMap.mpr ⟨q,List.mem_finRange _,.head _⟩
  | popL q => exact List.mem_flatMap.mpr ⟨q,List.mem_finRange _,.tail _ (.head _)⟩
  | pushL q s =>
    exact List.mem_flatMap.mpr ⟨q,List.mem_finRange _,.tail _ (.tail _
      (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨s,List.mem_finRange _,rfl⟩))))⟩
  | pushR q s =>
    exact List.mem_flatMap.mpr ⟨q,List.mem_finRange _,.tail _ (.tail _
      (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨s,List.mem_finRange _,rfl⟩))))⟩

def states (m n : Nat) := (modes m n).length

private def haltMode (m n : Nat) : Mode m n := .ready (Fin.last m)

private def code (u : Mode m n) : State (states m n) :=
  if u = haltMode m n then Fin.last _ else
    ⟨(modes m n).idxOf u,Nat.lt_succ_of_lt (List.idxOf_lt_length_iff.mpr (covers u))⟩

private def mode (m n : Nat) (q : State (states m n)) : Mode m n :=
  if h : q.val < states m n then (modes m n)[q.val] else haltMode m n

private theorem mode_code (u : Mode m n) : mode m n (code u) = u := by
  have small := List.idxOf_lt_length_iff.mpr (covers u)
  by_cases eq : u = haltMode m n
  · simp [eq,mode,code]
  · simp only [mode,code,eq,ite_false,states,dite_eq_left small,List.getElem_idxOf]

private theorem code_terminal (u : Mode m n) :
    (code u).val = states m n ↔ u = haltMode m n := by
  by_cases eq : u = haltMode m n
  · simp [code,eq]
  · have lt := List.idxOf_lt_length_iff.mpr (covers u)
    simp [code,eq,states,Nat.ne_of_lt lt]

private def choose : Mode m n → Orbit.Side
  | .ready _ | .pushR _ _ => .right
  | .popL _ | .pushL _ _ => .left

private def action (T : Machine m n) (u : Mode m n) (c : Option (Symbol n)) :
    Mode m n × List (Symbol n) :=
  match u with
  | .ready q =>
    let a := T.rule q (c.getD 0)
    match a.move with
    | .left => (.popL a.next,[a.write])
    | .stay => (.ready a.next,[a.write])
    | .right => (.pushL a.next a.write,[])
  | .pushL q v | .pushR q v => (.ready q,v :: c.toList)
  | .popL q => (.pushR q (c.getD 0),[])

private theorem action_length (T : Machine m n) (u : Mode m n) (c : Option (Symbol n)) :
    (action T u c).2.length ≤ if c.isSome then 2 else 1 := by
  cases u <;> cases c <;> simp [action]
  all_goals split <;> simp

def compile (T : Machine m n) : Orbit.Machine (states m n) (n+1) where
  select q := choose (mode m n q)
  rule q c :=
    let a := action T (mode m n q) c
    (code a.1,a.2)
  bound q c := action_length T (mode m n q) c

private def box (u : Mode m n) (l r : List (Symbol n)) : Orbit.Config (states m n) (n+1) :=
  ⟨code u,l,r⟩

def encode (x : Config m n) : Orbit.Config (states m n) (n+1) :=
  box (.ready x.control) x.left x.right

def decode (m n : Nat) (y : Orbit.Config (states m n) (n+1)) : Config m n :=
  let q := match mode m n y.control with
    | .ready q | .pushL q _ | .pushR q _ | .popL q => q
  ⟨q,y.left,y.right⟩

theorem decode_encode (x : Config m n) : decode m n (encode x) = x := by
  simp [decode,encode,box,mode_code]

theorem input_size (m : Nat) (w : List (Symbol n)) :
    (encode (input m w)).left.length + (encode (input m w)).right.length = w.length := by
  simp [encode,input,box]

theorem halt_code (x : Config m n) :
    (encode x).control.val = states m n ↔ x.control.val = m := by
  rw [encode,box,code_terminal,haltMode,Mode.ready.injEq]
  exact ⟨fun e => congrArg Fin.val e,fun e => Fin.ext e⟩

private theorem ready_step (T : Machine m n) (x : Config m n) (e : x.control.val ≠ m) :
    let a := T.rule x.control (read x 0)
    (compile T).step (encode x) =
      match a.move with
      | .left => box (.popL a.next) x.left (a.write :: x.right.tail)
      | .stay => box (.ready a.next) x.left (a.write :: x.right.tail)
      | .right => box (.pushL a.next a.write) x.left x.right.tail := by
  have ne : (encode x).control.val ≠ states m n := fun h => e ((halt_code x).mp h)
  have r : (compile T).side (encode x) = .right := by
    rw [Orbit.Machine.side,ite_eq_right ne]
    simp only [compile,encode,box,mode_code,choose]
  have top : (compile T).top (encode x) = x.right.head? := by
    rw [Orbit.Machine.top,r]; rfl
  rw [Orbit.Machine.step,ite_eq_right ne,top,r]
  simp only [compile,encode,box,mode_code,action,scanned]
  cases (T.rule x.control (x.right.head?.getD 0)).move <;> rfl

private theorem pushL_step (T : Machine m n) (q : State m) (s : Symbol n)
    (l r : List (Symbol n)) :
    (compile T).step (box (.pushL q s) l r) = box (.ready q) (s::l) r := by
  cases l <;> simp [Orbit.Machine.step,Orbit.Machine.top,Orbit.Machine.side,
    box,code_terminal,haltMode,compile,choose,mode_code,action]

private theorem pushR_step (T : Machine m n) (q : State m) (s : Symbol n)
    (l r : List (Symbol n)) :
    (compile T).step (box (.pushR q s) l r) = box (.ready q) l (s::r) := by
  cases r <;> simp [Orbit.Machine.step,Orbit.Machine.top,Orbit.Machine.side,
    box,code_terminal,haltMode,compile,choose,mode_code,action]

private theorem popL_step (T : Machine m n) (q : State m) (l r : List (Symbol n)) :
    (compile T).step (box (.popL q) l r) =
      box (.pushR q (l.head?.getD 0)) l.tail r := by
  simp [Orbit.Machine.step,Orbit.Machine.top,Orbit.Machine.side,
    box,code_terminal,haltMode,compile,choose,mode_code,action]

/-- During a halt each absorbing tape step costs one absorbing stack step. -/
def cost (T : Machine m n) (x : Config m n) : Nat :=
  if x.control.val = m then 1 else
  match (T.rule x.control (read x 0)).move with
  | .left => 3
  | .stay => 1
  | .right => 2

theorem cost_bounds (T : Machine m n) (x : Config m n) : 1 ≤ cost T x ∧ cost T x ≤ 3 := by
  unfold cost
  split
  · decide
  · split <;> decide

theorem simulate_one (T : Machine m n) (x : Config m n) :
    run (compile T).step (encode x) (cost T x) = encode (step T x) := by
  by_cases h : x.control.val = m
  · rw [step,ite_eq_left h,cost,ite_eq_left h,run,run,Orbit.Machine.step,
      ite_eq_left ((halt_code x).mpr h)]
  rw [step,ite_eq_right h,cost,ite_eq_right h]
  have r := ready_step T x h
  cases e : (T.rule x.control (read x 0)).move <;>
    simp only [e] at r <;> simp only [run,r,execute,e,popL_step,pushR_step,pushL_step] <;> rfl

/-! ## Arbitrary finite histories and halting -/

def clock (T : Machine m n) (x : Config m n) : Nat → Nat
  | 0 => 0
  | t+1 => clock T x t + cost T (run (step T) x t)

theorem clock_bounds (T : Machine m n) (x : Config m n) (t : Nat) :
    t ≤ clock T x t ∧ clock T x t ≤ 3*t := by
  induction t with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ t ih =>
    rw [clock]
    have := cost_bounds T (run (step T) x t)
    omega

private theorem run_add {α : Type} (f : α → α) (y : α) (i j : Nat) :
    run f y (i+j) = run f (run f y i) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ,run,ih,run]

/-- At every simulated instruction boundary both stacks agree exactly
    with the two recorded halves of the tape. -/
theorem simulate (T : Machine m n) (x : Config m n) (t : Nat) :
    run (compile T).step (encode x) (clock T x t) = encode (run (step T) x t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [clock,run_add,ih,simulate_one,run]

private theorem stable {α : Type} {f : α → α} {y : α} {s t : Nat}
    (fix : f (run f y s) = run f y s) (le : s ≤ t) :
    run f y t = run f y s := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction d with
  | zero => rfl
  | succ d ih => rw [Nat.add_succ,run,ih,fix]

/-- Even if a halt is observed at an arbitrary target time s, the
    original machine has halted by time s. Since halts are absorbing,
    the observation already contains that entire terminal tape. -/
theorem terminal (T : Machine m n) (x : Config m n) {s : Nat}
    (h : (run (compile T).step (encode x) s).control.val = states m n) :
    (run (step T) x s).control.val = m ∧
      run (compile T).step (encode x) s = encode (run (step T) x s) ∧
      decode m n (run (compile T).step (encode x) s) = run (step T) x s := by
  have fix : (compile T).step (run (compile T).step (encode x) s) =
      run (compile T).step (encode x) s := by
    rw [Orbit.Machine.step,ite_eq_left h]
  have eq := (stable fix (clock_bounds T x s).1).symm.trans (simulate T x s)
  rw [eq] at h
  exact ⟨(halt_code _).mp h,eq,by rw [eq,decode_encode]⟩

theorem halts_iff (T : Machine m n) (x : Config m n) :
    Halts T x ↔ Encoding.Halts (compile T) (encode x) := by
  constructor
  · rintro ⟨s,h⟩
    exact ⟨clock T x s,by rw [simulate,halt_code]; exact h⟩
  · rintro ⟨s,h⟩
    exact ⟨s,(terminal T x h).1⟩

theorem pattern_iff (T : Machine m n) (x : Config m n) :
    Halts T x ↔ ∃ t, STape.IRed (Encoding.seed (compile T) (encode x)) t ∧
      Encoding.pattern t :=
  (halts_iff T x).trans (Encoding.fixed_pattern (compile T) (encode x)).2.1

end G3.TapeSource
