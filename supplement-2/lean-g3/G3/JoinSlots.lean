import G3.Automaton
import G3.Vertical
import G3.Connect

/-!
The shared two-color guesses and the four families of exclusion slots in
compiler.py. We enumerate a superset of the reachable keys, so constructing
the sign layout requires no search for reachable states.
-/
namespace G3.Vertical
open Orbit Horizontal

variable {m n : Nat}

/-- Intermediate states are distinguished from the two forced suffix
states. The kind is stored alongside a state in a link. -/
inductive Node (n : Nat) where
  | scan (s : ControlState n)
  | pen
  | last
  deriving DecidableEq

abbrev Link (n : Nat) := Kind × Node n
abbrev Guess (n : Nat) := Option (Link n)
abbrev Guesses (n : Nat) := Bool → Guess n

structure Label (m n : Nat) where
  datum : Data m n
  port : Option (Node n)
  guess : Guesses n

/-- For A, this is the incoming port. For B, the outgoing port. -/
def Label.link (a : Label m n) : Guess n :=
  a.port.map (fun s => (a.datum.kind,s))

def Test (a b : Label m n) : Prop :=
  Compatible a.datum b.datum ∧
  a.guess (color b.datum.kind) = b.link ∧
  (a.port ≠ none → b.guess (color a.datum.kind) = a.link)

theorem join {a b p q : Label m n}
    (one : Test a p) (two : Test q b) (packet : a.guess = b.guess)
    (seam : color p.datum.kind = color q.datum.kind) (cell : q.port ≠ none) :
    p.link = q.link := by
  rw [← one.2.1, packet, seam, two.2.2 cell]

theorem join_kind {a b p q : Label m n}
    (one : Test a p) (two : Test q b) (packet : a.guess = b.guess)
    (seam : color p.datum.kind = color q.datum.kind) (cell : q.port ≠ none) :
    p.datum.kind = q.datum.kind ∧ p.port = q.port := by
  have e := join one two packet seam cell
  unfold Label.link at e
  cases h : q.port with
  | none => contradiction
  | some x =>
    rw [h] at e
    cases k : p.port <;> simp_all

/-- On a real history the predecessor and successor select distinct
guesses. The unused guess of an endpoint can always be set to end. -/
theorem fill_guesses {a b c : Kind} (l : a.Next b) (r : b.Next c) (u v : Guess n) :
    ∃ g : Guesses n, g (color a) = u ∧ g (color c) = v :=
  ⟨fun i => if i = color a then u else v,by simp,by simp [(neighbor_colors l r).symm]⟩

inductive Key (m n : Nat) where
  | data (x : Data m n)
  | link (s : Link n)
  | guess (i : Bool) (g : Guess n)
  | recordB (y : Data m n)
  deriving DecidableEq

/-- A one means positive. A zero on each side excludes the pair. -/
def signA (a : Label m n) : Key m n → Bool
  | .data x => decide (a.datum ≠ x)
  | .link s => decide (a.link ≠ some s)
  | .guess i g => decide (a.guess i ≠ g)
  | .recordB _ => true

def signB (b : Label m n) : Key m n → Bool
  | .data x => decide (Compatible x b.datum)
  | .link s => decide (b.guess (color s.1) = some s)
  | .guess i g => decide (color b.datum.kind ≠ i ∨ b.link = g)
  | .recordB y => decide (b.datum ≠ y)

theorem signs_iff (a b : Label m n) :
    (∀ k, signA a k = true ∨ signB b k = true) ↔ Test a b := by
  constructor
  · intro h
    refine ⟨by simpa [signA,signB] using h (.data a.datum),?_,?_⟩
    · have e := h (.guess (color b.datum.kind) (a.guess (color b.datum.kind)))
      simpa [signA,signB] using (show b.link = a.guess (color b.datum.kind) from
        by simpa [signA,signB] using e).symm
    · intro hp
      cases e : a.port with
      | none => contradiction
      | some p => simpa [signA,signB,Label.link,e] using h (.link (a.datum.kind,p))
  · rintro ⟨c,u,v⟩ k
    cases k with
    | data x =>
      by_cases h : a.datum = x
      · subst x
        exact .inr (decide_eq_true c)
      · exact .inl (decide_eq_true h)
    | link s =>
      by_cases h : a.link = some s
      · have t : a.port ≠ none := by intro e; simp [Label.link,e] at h
        obtain ⟨p,e,f⟩ := Option.map_eq_some_iff.mp h
        subst s
        exact .inr (decide_eq_true ((v t).trans h))
      · exact .inl (decide_eq_true h)
    | guess i g =>
      by_cases h : a.guess i = g
      · refine .inr (decide_eq_true ?_)
        by_cases e : color b.datum.kind = i
        · subst i
          exact .inr (u.symm.trans h)
        · exact .inl e
      · exact .inl (decide_eq_true h)
    | recordB _ => exact .inl rfl

/-- A constructive enumeration with a coverage proof. -/
class Table (α : Type) where
  entries : List α
  covers : ∀ x : α, x ∈ entries

open Table
attribute [simp] Table.covers

instance : Table Bool := ⟨[false,true],by intro x; cases x <;> simp⟩
instance : Table (Fin n) := ⟨List.finRange n,List.mem_finRange⟩

instance {α : Type} [Table α] : Table (Option α) :=
  ⟨none :: entries.map some,by intro x; cases x <;> simp⟩

instance {α β : Type} [Table α] [Table β] : Table (α × β) :=
  ⟨entries.flatMap (fun x => entries.map (fun y => (x,y))),by
    rintro ⟨x,y⟩
    exact List.mem_flatMap.mpr ⟨x,covers _,List.mem_map.mpr ⟨y,covers _,rfl⟩⟩⟩

instance {α β : Type} [Table α] [Table β] : Table (α ⊕ β) :=
  ⟨entries.map Sum.inl ++ entries.map Sum.inr,by intro x; cases x <;> simp⟩

instance : Table Kind :=
  ⟨[.I,.S,.R0,.R1,.R2,.R3,.P,.F],by intro x; cases x <;> simp⟩
instance : Table Place :=
  ⟨[.header,.first,.cell,.pen,.last],by intro x; cases x <;> simp⟩
instance : Table (Action n) :=
  ⟨[.hold,.empty] ++ entries.map Action.pop ++
   (entries (α := Sym n × Fin n)).map (fun t => .set t.1 t.2) ++
   (entries (α := Fin n × Fin n × Fin n)).map (fun t => .push t.1 t.2.1 t.2.2),by
    intro x
    cases x <;> simp [List.mem_map]⟩
instance : Table (Carry n) :=
  ⟨[.copy] ++ entries.map Carry.push ++ entries.map Carry.pop,
    by intro x; cases x <;> simp⟩
instance : Table (Cursor n) :=
  ⟨entries.map Cursor.first ++
    (entries (α := Bool × Carry n)).map (fun p => .mid p.1 p.2),by
      intro x; cases x <;> simp [List.mem_map]⟩

instance : Table (ControlState n) :=
  ⟨(entries (α := Fin 10 × Fin 2 × Bool × Cursor n × Cursor n)).map
    (fun p => ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2⟩),by
      rintro ⟨i,j,k,l,r⟩
      exact List.mem_map.mpr ⟨(i,j,k,l,r),covers _,rfl⟩⟩

instance : Table (Node n) :=
  ⟨[.pen,.last] ++ entries.map Node.scan,by intro x; cases x <;> simp⟩

instance : Table (Data m n) :=
  ⟨(entries (α := Kind × Place × Value m n × Value m n × Option (Sym n))).map
    (fun p => ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2⟩),by
      rintro ⟨i,j,k,l,r⟩
      exact List.mem_map.mpr ⟨(i,j,k,l,r),covers _,rfl⟩⟩

instance : Table (Key m n) :=
  ⟨entries.map Key.data ++ entries.map Key.link ++
      (entries (α := Bool × Guess n)).map (fun p => .guess p.1 p.2) ++
      entries.map Key.recordB,by
    intro x
    cases x <;> simp [List.mem_map]⟩

def slotsA (a : Label m n) : Reading.Word :=
  a.datum.marked.isSome :: entries.map (signA a)
def slotsB (b : Label m n) : Reading.Word := true :: entries.map (signB b)

theorem slot_lengths (a b : Label m n) : (slotsA a).length = (slotsB b).length := by
  simp [slotsA,slotsB]

private theorem cons_iff {s t : Bool} {a b : Reading.Word} :
    Reading.Compatible (s :: a) (t :: b) ↔
    (s = true ∨ t = true) ∧ Reading.Compatible a b := by
  constructor
  · intro h
    cases h with
    | cons e r => exact ⟨e,r⟩
  · exact fun ⟨e,r⟩ => .cons e r

private theorem compatible_map (a b : Label m n) (ks : List (Key m n)) :
    Reading.Compatible (ks.map (signA a)) (ks.map (signB b)) ↔
    ∀ k ∈ ks, signA a k = true ∨ signB b k = true := by
  induction ks with
  | nil => exact ⟨fun _ k h => by contradiction,fun _ => .nil⟩
  | cons k ks ih => simp only [List.map_cons, cons_iff, ih, List.forall_mem_cons]

theorem slots_iff (a b : Label m n) :
    Reading.Compatible (slotsA a) (slotsB b) ↔ Test a b := by
  rw [slotsA, slotsB, cons_iff, compatible_map, ← signs_iff]
  simp

theorem body_iff (ok : Certificate.checked) (a b : Label m n) (L r : Nat) (hr : 0 < r)
    (c d : Reading.Word) :
    Reading.Reads (Reading.preA L a.datum.marked.isSome ++ (Certificate.lock 1 ++
          (Reading.slots (Certificate.lock 2) (slotsA a) ++ (Reading.run r false ++ c))))
      (Reading.preB L ++ (Reading.bar (Certificate.lock 1) ++
          (Reading.slots (Reading.bar (Certificate.lock 2)) (slotsB b) ++
          (Reading.run r true ++ false :: d)))) ↔
    Test a b ∧ Reading.Reads c (false :: d) := by
  rw [Certificate.checked_token_iff ok L _ (j := 1) (k := 1) (.inl rfl) (.inl rfl)
    (slot_lengths a b) (Reading.protected_runs r hr c d),
    slots_iff, Reading.Reads.runs_iff]
  simp

end G3.Vertical
