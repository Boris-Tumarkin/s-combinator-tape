import G3.MachineRow

/-!
A finite synchronous automaton for `Raw.Valid`. The alphabet of a scan
is four symbols, namely the old and predicted columns on both stacks.
The accepting test on the last scanned column licenses entry to the
fixed penultimate and last transitions. The two suffix columns are
implicit in `Raw`.
-/
namespace G3.Horizontal
open Orbit

variable {n m : Nat}

inductive Cursor (n : Nat) where
  | first (p : Action n)
  | mid (mask : Bool) (carry : Carry n)
  deriving DecidableEq

namespace Cursor

def mask : Cursor n → Bool
  | .first _ => false
  | .mid b _ => b

def tick : Cursor n → Sym n → Sym n → Option (Carry n)
  | .first p => p.first
  | .mid _ c => c.tick

def clear : Cursor n → Prop
  | .first _ => False
  | .mid _ c => c.clear = true

def walk (q : Cursor n) : Tape n → Tape n → Prop
  | [], [] => q.clear
  | x :: xs, y :: ys => (q.mask = true → x = none) ∧
      ∃ c, q.tick x y = some c ∧ walk (.mid x.isNone c) xs ys
  | _, _ => False

theorem mid_iff {b : Bool} {c : Carry n} {xs ys : Tape n} :
    walk (.mid b c) xs ys ↔ Padded b xs ∧ c.Path xs ys := by
  induction xs generalizing ys b c with
  | nil => cases ys <;> simp [walk, clear, Padded, Carry.Path]
  | cons x xs ih =>
    cases ys with
    | nil => simp [walk, Carry.Path]
    | cons y ys =>
      simp only [walk, mask, tick, ih, Padded, Carry.Path]
      constructor
      · rintro ⟨m,c,t,h,e⟩
        exact ⟨⟨m,h⟩,c,t,e⟩
      · rintro ⟨⟨m,h⟩,c,t,e⟩
        exact ⟨m,c,t,h,e⟩

theorem first_iff {p : Action n} {xs ys : Tape n} :
    walk (.first p) xs ys ↔ p.Check xs ys := by
  cases xs with
  | nil => cases ys <;> simp [walk, clear, Action.Check]
  | cons x xs =>
    cases ys with
    | nil => simp [walk, Action.Check]
    | cons y ys =>
      simp only [walk, mask, tick, mid_iff, Action.Check, Padded]
      constructor
      · rintro ⟨m,c,t,h,e⟩
        exact ⟨⟨m,h⟩,c,t,e⟩
      · rintro ⟨⟨m,h⟩,c,t,e⟩
        exact ⟨m,c,t,h,e⟩

end Cursor

structure Cell (n : Nat) where
  x : Sym n
  y : Sym n
  u : Sym n
  v : Sym n
  deriving DecidableEq

structure ControlState (n : Nat) where
  count : Fin 10
  parity : Fin 2
  blank : Bool
  left : Cursor n
  right : Cursor n
  deriving DecidableEq

namespace ControlState

def beginRow (M : Machine m n) (h : Header m n) : ControlState n :=
  ⟨0,⟨h.kind.phase%2,by omega⟩,false,.first (h.left M),.first (h.right M)⟩

def bump (s : ControlState n) (p : Cell n) (l r : Carry n) : ControlState n :=
  ⟨⟨min (s.count.val+1) 9,by omega⟩,⟨(s.parity.val+1)%2,by omega⟩,
   p.x.isNone && p.y.isNone && p.u.isNone && p.v.isNone,
   .mid p.x.isNone l,.mid p.y.isNone r⟩

/-- The next state is unique for a given four-symbol column. -/
def step (s : ControlState n) (p : Cell n) : Option (ControlState n) :=
  if (s.left.mask = true → p.x = none) ∧ (s.right.mask = true → p.y = none) then
    (s.left.tick p.x p.u).bind (fun l => (s.right.tick p.y p.v).map (s.bump p l))
  else none

def accept (s : ControlState n) : Prop :=
  s.count.val = 9 ∧ s.parity.val = 0 ∧ s.blank = true ∧ s.left.clear ∧ s.right.clear

def Scan (s : ControlState n) : Tape n → Tape n → Tape n → Tape n → Prop
  | [], [], [], [] => s.accept
  | x::xs, y::ys, u::us, v::vs =>
      ∃ t, s.step ⟨x,y,u,v⟩ = some t ∧ t.Scan xs ys us vs
  | _, _, _, _ => False

private def margin (b : Bool) (xs ys us vs : Tape n) : Prop :=
  if xs = [] then b = true else xs.getLast? = some none ∧ ys.getLast? = some none ∧
    us.getLast? = some none ∧ vs.getLast? = some none

private theorem margin_cons (s : ControlState n) (p : Cell n) (l r : Carry n)
    {xs ys us vs : Tape n} (a : ys.length = xs.length)
    (b : us.length = xs.length) (c : vs.length = xs.length) :
    margin (s.bump p l r).blank xs ys us vs ↔
      margin s.blank (p.x::xs) (p.y::ys) (p.u::us) (p.v::vs) := by
  cases xs with
  | nil =>
    simp at a b c
    simp [margin,a,b,c,bump,and_assoc]
  | cons x xs =>
    cases ys <;> cases us <;> cases vs <;> simp_all [margin]

private theorem step_iff (s t : ControlState n) (p : Cell n) :
    s.step p = some t ↔
    (s.left.mask = true → p.x = none) ∧ (s.right.mask = true → p.y = none) ∧
    ∃ l r, s.left.tick p.x p.u = some l ∧ s.right.tick p.y p.v = some r ∧
      t = s.bump p l r := by
  unfold step
  split
  next h =>
    simp only [Option.bind_eq_some_iff,Option.map_eq_some_iff]
    constructor
    · rintro ⟨l,u,r,v,e⟩
      exact ⟨h.1,h.2,l,r,u,v,e.symm⟩
    · rintro ⟨_,_,l,r,u,v,rfl⟩
      exact ⟨l,u,r,v,rfl⟩
  next h => exact iff_of_false (by simp) (fun e => h ⟨e.1,e.2.1⟩)

private theorem scan_iff {s : ControlState n} {xs ys us vs : Tape n} :
    s.Scan xs ys us vs ↔
    ys.length = xs.length ∧ us.length = xs.length ∧ vs.length = xs.length ∧
    9 ≤ s.count.val + xs.length ∧ (s.parity.val + xs.length) % 2 = 0 ∧
    margin s.blank xs ys us vs ∧ s.left.walk xs us ∧ s.right.walk ys vs := by
  induction xs generalizing s ys us vs with
  | nil =>
    cases ys <;> cases us <;> cases vs <;> simp [Scan,accept,margin,Cursor.walk]
    have : 9 ≤ s.count.val ↔ s.count.val = 9 := by omega
    have h : s.parity.val%2 = s.parity.val := by omega
    rw [this,h]
    simp
  | cons x xs ih =>
    cases ys with
    | nil => simp [Scan]
    | cons y ys =>
      cases us with
      | nil => simp [Scan]
      | cons u us =>
        cases vs with
        | nil => simp [Scan]
        | cons v vs =>
          let p : Cell n := ⟨x,y,u,v⟩
          have counter (l r : Carry n) :
              9 ≤ (s.bump p l r).count.val + xs.length ↔
              9 ≤ s.count.val + (x::xs).length := by
            simp only [bump,List.length_cons]
            omega
          have parity (l r : Carry n) :
              ((s.bump p l r).parity.val + xs.length) % 2 = 0 ↔
              (s.parity.val + (x::xs).length) % 2 = 0 := by
            simp only [bump,List.length_cons]
            omega
          rw [Scan,Cursor.walk,Cursor.walk]
          constructor
          · rintro ⟨t,e,h⟩
            obtain ⟨a,b,l,r,el,er,rfl⟩ := (step_iff ..).mp e
            obtain ⟨i,j,k,d,f,g,h₁,h₂⟩ := ih.mp h
            exact ⟨congrArg Nat.succ i,congrArg Nat.succ j,congrArg Nat.succ k,
              (counter l r).mp d,(parity l r).mp f,(margin_cons s p l r i j k).mp g,
              ⟨a,l,el,h₁⟩,b,r,er,h₂⟩
          · rintro ⟨i,j,k,d,f,g,⟨a,l,el,h₁⟩,b,r,er,h₂⟩
            simp only [List.length_cons,Nat.succ.injEq] at i j k
            exact ⟨s.bump p l r,(step_iff ..).mpr ⟨a,b,l,r,el,er,rfl⟩,
              ih.mpr ⟨i,j,k,(counter l r).mpr d,(parity l r).mpr f,
                (margin_cons s p l r i j k).mpr g,h₁,h₂⟩⟩

theorem valid_iff {M : Machine m n} {a : Raw m n} :
    a.Valid M ↔ a.head.new = (a.head.rule M).1 ∧
      (beginRow M a.head).Scan a.old.left a.old.right a.new.left a.new.right := by
  rw [scan_iff]
  simp only [beginRow,Cursor.first_iff]
  have e : (a.head.kind.phase%2 + a.old.left.length)%2 = 0 ↔
      a.row.width % 2 ≠ a.head.kind.phase%2 := by
    simp only [Raw.row,Raw.count]
    omega
  rw [e]
  constructor
  · intro h
    obtain ⟨_,i,j,k⟩ := h.input
    obtain ⟨q,r,t,u⟩ := h.output
    have nz : a.old.left ≠ [] := by
      have : 9 ≤ a.old.left.length := h.cutoff
      intro e
      simp [e] at this
    exact ⟨h.control,i,q,r,by simpa [Raw.count] using h.cutoff,h.parity,
      by simpa [margin,nz] using And.intro j (And.intro k (And.intro t u)),h.left,h.right⟩
  · rintro ⟨c,i,j,k,d,e,g,l,r⟩
    have len : 9 ≤ a.old.left.length := by simpa using d
    have nz : a.old.left ≠ [] := by intro u; simp [u] at len
    rw [margin,ite_eq_right nz] at g
    obtain ⟨a₁,a₂,a₃,a₄⟩ := g
    exact ⟨len,e,⟨rfl,i,a₁,a₂⟩,⟨j,k,a₃,a₄⟩,c,l,r⟩

end ControlState
end G3.Horizontal
