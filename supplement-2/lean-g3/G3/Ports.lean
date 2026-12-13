import G3.JoinSlots

/-!
Computing the ports exposed by a finite scan. There are no hidden
unbounded values in a link. Both the kind and each port have finite
enumerations in JoinSlots.
-/
namespace G3.Vertical
open Orbit Horizontal Horizontal.Raw

variable {m n : Nat}

def sample (xs ys us vs : Tape n) (i : Nat) : Cell n :=
  ⟨column xs i,column ys i,column us i,column vs i⟩

/-- Trace the deterministic automaton for i letters. Bad transitions
default to the old state. The proof below excludes this case on an
accepting scan. -/
def trace (s : ControlState n) (xs ys us vs : Tape n) : Nat → ControlState n
  | 0 => s
  | i+1 => let t := trace s xs ys us vs i
           (t.step (sample xs ys us vs i)).getD t

private theorem trace_tail {s t : ControlState n} {x y u v : Sym n}
    {xs ys us vs : Tape n} (e : s.step ⟨x,y,u,v⟩ = some t) (i : Nat) :
    trace s (x::xs) (y::ys) (u::us) (v::vs) (i+1) = trace t xs ys us vs i := by
  induction i with
  | zero =>
    change (s.step ⟨x,y,u,v⟩).getD s = t
    rw [e]
    rfl
  | succ i ih =>
    rw [trace,ih]
    conv => rhs; rw [trace]
    simp only [sample,column,List.getElem?_cons_succ]

private theorem trace_ok {s : ControlState n} {xs ys us vs : Tape n}
    (h : s.Scan xs ys us vs) :
    (trace s xs ys us vs xs.length).accept ∧
    ∀ i, i < xs.length → (trace s xs ys us vs i).step (sample xs ys us vs i) =
      some (trace s xs ys us vs (i+1)) := by
  induction xs generalizing s ys us vs with
  | nil =>
    cases ys <;> cases us <;> cases vs <;> simp_all [ControlState.Scan,trace]
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      cases us with
      | nil => contradiction
      | cons u us =>
        cases vs with
        | nil => contradiction
        | cons v vs =>
          obtain ⟨t,e,h⟩ := h
          obtain ⟨ok,hstep⟩ := ih h
          rw [List.length_cons,trace_tail e]
          refine ⟨ok,?_⟩
          intro i hi
          cases i with
          | zero => rw [trace_tail e]; exact e
          | succ i =>
            rw [trace_tail e,trace_tail e]
            simpa only [sample,column,List.getElem?_cons_succ] using
              hstep i (Nat.le_of_succ_le_succ hi)

def scanAt (M : Machine m n) (a : Raw m n) : Nat → ControlState n :=
  trace (ControlState.beginRow M a.head) a.old.left a.old.right a.new.left a.new.right

def cellAt (a : Raw m n) : Nat → Cell n :=
  sample a.old.left a.old.right a.new.left a.new.right

/-- The link just after token i. The last prefix column drops all temporary
state, so the terminal pair always has ports pen,last,end. -/
def after (M : Machine m n) (a : Raw m n) (i : Nat) : Option (Node n) :=
  if i < a.count then some (.scan (scanAt M a i)) else
  if i = a.count then some .pen else
  if i = a.count + 1 then some .last else none

def before (M : Machine m n) (a : Raw m n) : Nat → Option (Node n)
  | 0 => none
  | i+1 => after M a i

variable {M : Machine m n} {a b : Raw m n}

theorem header_port (h : Valid M a) :
    after M a 0 = some (.scan (.beginRow M a.head)) := by
  have := h.cutoff
  rw [after,ite_eq_left (by omega : 0 < a.count)]
  rfl

theorem column_ports (h : Valid M a) {i : Nat} (hi : i < a.count) :
    before M a (i+1) = some (.scan (scanAt M a i)) ∧
    (scanAt M a i).step (cellAt a i) = some (scanAt M a (i+1)) ∧
    ((after M a (i+1) = some (.scan (scanAt M a (i+1)))) ∨
      (after M a (i+1) = some .pen ∧ (scanAt M a (i+1)).accept)) := by
  obtain ⟨ok,hstep⟩ := trace_ok (ControlState.valid_iff.mp h).2
  refine ⟨by rw [before,after,ite_eq_left hi],hstep i hi,?_⟩
  by_cases e : i+1 < a.count
  · exact .inl (by rw [after,ite_eq_left e])
  · rw [show i+1 = a.count by omega]
    exact .inr ⟨by simp [after],ok⟩

theorem suffix_ports (M : Machine m n) (a : Raw m n) :
    before M a (a.count+1) = some .pen ∧
    after M a (a.count+1) = some .last ∧
    before M a (a.count+2) = some .last ∧ after M a (a.count+2) = none := by
  simp [before,after]

def outgoing (M : Machine m n) (a : Raw m n) (i : Nat) : Guess n :=
  (after M a i).map (fun p => (a.head.kind,p))

/-- One function per row indexes guesses by the position of the A in
its packet and by the opposite color. -/
abbrev Assignment (n : Nat) := Nat → Guesses n

def incomingA (M : Machine m n) (a : Raw m n) (g : Assignment n) (i : Nat) : Label m n :=
  ⟨data a i, before M a i, g i⟩

def outgoingB (M : Machine m n) (b : Raw m n) (g : Assignment n) (i : Nat) : Label m n :=
  ⟨data b i, after M b i, if i = 0 then fun _ => none else g (i-1)⟩

/-- Every physical pair of matched tokens passes the sign test in the
appropriate orientation. The extra column is absent from this test. -/
def Cross (M : Machine m n) (a : Raw m n) (g : Assignment n)
    (b : Raw m n) (f : Assignment n) : Prop :=
  ∀ i, i < a.row.width → i < b.row.width →
    (roleA a.head.kind i = true ∧ roleA b.head.kind i = false ∧
      Reading.Compatible (slotsA (incomingA M a g i)) (slotsB (outgoingB M b f i))) ∨
    (roleA b.head.kind i = true ∧ roleA a.head.kind i = false ∧
      Reading.Compatible (slotsA (incomingA M b f i)) (slotsB (outgoingB M a g i)))

variable {g f : Assignment n}

theorem Cross.sound (h : Cross M a g b f) : Compare a b := by
  intro i u v
  rcases h i u v with ⟨_,_,e⟩ | ⟨_,_,e⟩
  · exact ((slots_iff ..).mp e).1
  · exact ((slots_iff ..).mp e).1.symm

private theorem test_of_guesses (c : Compare a b)
    (x : ∀ i, g i (color b.head.kind) = outgoing M b i)
    (y : ∀ i, f i (color a.head.kind) = outgoing M a i)
    (i : Nat) (u : i < a.row.width) (v : i < b.row.width) :
    Reading.Compatible (slotsA (incomingA M a g i)) (slotsB (outgoingB M b f i)) := by
  rw [slots_iff]
  refine ⟨c i u v,x i,?_⟩
  cases i with
  | zero => exact fun h => (h rfl).elim
  | succ i => exact fun _ => y i

theorem cross_complete (c : Compare a b)
    (x : ∀ i, g i (color b.head.kind) = outgoing M b i)
    (y : ∀ i, f i (color a.head.kind) = outgoing M a i) : Cross M a g b f := by
  intro i u v
  have h : roleA a.head.kind i ≠ roleA b.head.kind i := by
    rcases c i u v with e | e
    · exact opposite e.1 i
    · exact (opposite e.1 i).symm
  cases h₁ : roleA a.head.kind i <;> cases h₂ : roleA b.head.kind i
  · exact (h (h₁.trans h₂.symm)).elim
  · exact .inr ⟨rfl,rfl,test_of_guesses c.symm y x i v u⟩
  · exact .inl ⟨rfl,rfl,test_of_guesses c x y i u v⟩
  · exact (h (h₁.trans h₂.symm)).elim

end G3.Vertical
