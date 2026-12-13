import G3.MachineRow

/-!
Rails §§2–3. At each matched token the table is symmetric. The shorter
row's last cell fixes the orientation with no global direction flag.
-/
namespace G3.Vertical
open Orbit Orbit.Machine Horizontal Horizontal.Raw

deriving instance DecidableEq for G3.Orbit.Kind

private def nextTable (r s : Kind) : Prop :=
  (r = .I ∧ s = .S) ∨ (r = .S ∧ s = .R3) ∨ (r = .R3 ∧ s = .R0) ∨
  (r = .R0 ∧ s = .R1) ∨ (r = .R1 ∧ s = .R2) ∨ (r = .R2 ∧ s = .R3) ∨
  (r = .R3 ∧ s = .P) ∨ (r = .P ∧ s = .F)

private theorem nextTable_iff (r s : Kind) : nextTable r s ↔ r.Next s := by
  constructor
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    all_goals constructor
  · intro h
    cases h <;> simp [nextTable]

instance (r s : Kind) : Decidable (r.Next s) := by
  letI : Decidable (nextTable r s) := by unfold nextTable; infer_instance
  exact decidable_of_iff _ (nextTable_iff r s)

theorem one_way {p q : Kind} (e : p.Next q) : ¬q.Next p := by
  intro h
  have := e.clock.1
  have := h.clock.1
  omega

variable {m n : Nat}

inductive Place where
  | header | first | cell | pen | last
  deriving DecidableEq

def Place.follows (a b : Place) : Bool :=
  match a,b with
  | .header,.header | .first,.first | .cell,.cell | .pen,.cell | .last,.pen => true
  | _,_ => false

def place (w i : Nat) : Place :=
  if i = 0 then .header else
  if i = 1 then .first else
  if i + 1 = w then .last else
  if i + 2 = w then .pen else .cell

theorem places {w i : Nat} (_h : 12 ≤ w) (e : i < w) :
    (place w i).follows (place (w+1) i) = true := by
  unfold place
  (repeat' split) <;> first | rfl | omega

abbrev Col (n : Nat) := Sym n × Sym n
abbrev Value (m n : Nat) := Control m ⊕ Col n

/-- The optional claim is present only for the marked header. Its numerical
tower index is a function of the old control and this letter. -/
structure Data (m n : Nat) where
  kind : Kind
  pos : Place
  old : Value m n
  new : Value m n
  marked : Option (Sym n)
  deriving DecidableEq

def roleA (p : Kind) (i : Nat) : Bool := decide ((p.phase + i) % 2 = 1)

def color (p : Kind) : Bool := decide (p.phase = 1 ∨ p.phase = 2)

theorem opposite {p q : Kind} (h : p.Next q) (i : Nat) :
    roleA p i ≠ roleA q i := by
  have := h.clock.1
  simp only [roleA, ne_eq, decide_eq_decide]
  omega

theorem neighbor_colors {p q r : Kind} (a : p.Next q) (b : q.Next r) :
    color p ≠ color r := by
  have h := a.clock.1
  have i := b.clock.1
  have u : p.phase < 4 := by cases p <;> decide
  simp only [color, ne_eq, decide_eq_decide]
  omega

def Directed (a b : Data m n) : Prop :=
  a.kind.Next b.kind ∧ a.pos.follows b.pos = true ∧ a.new = b.old

def Compatible (a b : Data m n) : Prop := Directed a b ∨ Directed b a

instance (a b : Data m n) : Decidable (Directed a b) := by unfold Directed; infer_instance
instance (a b : Data m n) : Decidable (Compatible a b) := by unfold Compatible; infer_instance

def column (xs : Tape n) (j : Nat) : Sym n := xs[j]?.join

def value (q : Control m) (xs : Tracks n) : Nat → Value m n
  | 0 => .inl q
  | j+1 => .inr (column xs.left j,column xs.right j)

def data (a : Raw m n) (i : Nat) : Data m n :=
  ⟨a.head.kind, place a.row.width i, value a.head.old a.old i, value a.head.new a.new i,
    if i = 0 ∧ a.head.kind = .F then some a.head.claim else none⟩

/-- Both readers begin on the headers and move together while both
still have tokens. Width extension is not part of the test. -/
def Compare (a b : Raw m n) : Prop :=
  ∀ i, i < a.row.width → i < b.row.width → Compatible (data a i) (data b i)

variable {M : Machine m n} {a b : Raw m n}

theorem Compare.symm (h : Compare a b) : Compare b a :=
  fun i x y => (h i y x).symm

private theorem extension {xs ys : Tape n} (h : ys.length = xs.length + 1)
    (e : ∀ i, i ≤ xs.length → column xs i = column ys i) : ys = xs ++ [none] := by
  apply List.ext_getElem?
  intro i
  by_cases l : i ≤ xs.length
  · have t := e i l
    have p : i < ys.length := by omega
    rw [column,column,List.getElem?_eq_getElem p,Option.join_some] at t
    rw [List.getElem?_eq_getElem p, ← t]
    rcases Nat.lt_or_eq_of_le l with h | rfl
    · rw [List.getElem?_append_left h,List.getElem?_eq_getElem h, Option.join_some]
    · rw [List.getElem?_concat_length, List.getElem?_eq_none (Nat.le_refl _)]
      rfl
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

private theorem end_direction {w v : Nat} (x : 12 ≤ w) (y : w ≤ v)
    (h : Compatible (data a (w-1)) (data b (w-1)))
    (ea : a.row.width = w) (eb : b.row.width = v) :
    a.head.kind.Next b.head.kind ∧ v = w+1 := by
  have l : (data a (w-1)).pos = .last := by
    change place a.row.width _ = _
    rw [ea]
    unfold place
    (repeat' split) <;> first | rfl | omega
  rcases h with ⟨k,t,_⟩ | ⟨_,t,_⟩
  · refine ⟨k,?_⟩
    rw [l] at t
    change Place.follows .last (place b.row.width _) = true at t
    rw [eb] at t
    unfold place at t
    (repeat' split at t) <;> first | contradiction | omega
  · rw [l] at t
    have impossible (p : Place) : p.follows .last = false := by cases p <;> rfl
    rw [impossible] at t
    contradiction

theorem Compare.forward (h : Compare a b) (x : Valid M a) (y : Valid M b)
    (le : a.row.width ≤ b.row.width) : Forward M.step a.row b.row := by
  have w : 12 ≤ a.row.width := Nat.add_le_add_right x.cutoff 3
  obtain ⟨dir,width⟩ := end_direction w le (h (a.row.width-1) (by omega) (by omega)) rfl rfl
  have dots (i : Nat) (hi : i < a.row.width) : (data a i).new = (data b i).old := by
    rcases h i hi (by omega) with ⟨_,_,e⟩|⟨bad,_⟩
    · exact e
    · exact (one_way dir bad).elim
  refine ⟨dir,width,?_⟩
  rw [← x.correct]
  have q : b.head.old = a.head.new := (Sum.inl.inj (dots 0 (by omega))).symm
  change b.count + 3 = a.count + 3 + 1 at width
  have e (i : Nat) (hi : i ≤ a.count) :
      column a.new.left i = column b.old.left i ∧ column a.new.right i = column b.old.right i :=
    Prod.mk.inj (Sum.inr.inj (dots (i+1) (show i+1 < a.count+3 by omega)))
  obtain ⟨ll,rr,_⟩ := x.output
  obtain ⟨ll',rr',_⟩ := y.input
  have el : b.old.left = a.new.left ++ [none] :=
    extension (by omega) (fun i hi => (e i (by omega)).1)
  have er : b.old.right = a.new.right ++ [none] :=
    extension (by omega) (fun i hi => (e i (by omega)).2)
  simp only [row, prediction, Tracks.read, el, er, q, decode_blank]

theorem Compare.sound (h : Compare a b) (x : Valid M a) (y : Valid M b) :
    Adjacent M.step a.row b.row := by
  rcases Nat.le_total a.row.width b.row.width with l | r
  · exact .inl (h.forward x y l)
  · exact .inr (h.symm.forward y x r)

private theorem column_pad {k : Nat} {s : Stack n} (_h : s.length ≤ k) (i : Nat) :
    column (pad k s) i = s[i]? := by
  unfold column pad
  rw [List.getElem?_append,List.length_map]
  split
  next a => rw [List.getElem?_map,List.getElem?_eq_getElem a]; rfl
  next a =>
    rw [List.getElem?_eq_none (by omega : s.length ≤ i), List.getElem?_replicate]
    split <;> rfl

private theorem value_write {k j : Nat} {c : Config m n} (h : height c < k) (v : height c < j)
    (i : Nat) : value c.control (write k c) i = value c.control (write j c) i := by
  obtain ⟨l,r⟩ := Nat.max_lt.mp h
  obtain ⟨l',r'⟩ := Nat.max_lt.mp v
  cases i with
  | zero => rfl
  | succ i =>
    simp only [value, write]
    rw [column_pad (Nat.le_of_lt l),column_pad (Nat.le_of_lt r),
        column_pad (Nat.le_of_lt l'),column_pad (Nat.le_of_lt r')]

theorem compare_complete {p q : Row (Config m n)} (x : Fits M p) (y : Fits M q)
    (h : Forward M.step p q) : Compare (emit M p) (emit M q) := by
  intro i u _
  rw [x.row_eq] at u
  refine .inl ⟨h.kind,?_,?_⟩
  · change (place (emit M p).row.width i).follows (place (emit M q).row.width i) = true
    rw [x.row_eq,y.row_eq,h.width]
    exact places x.size u
  · have a := x.new
    rw [← h.data] at a
    change value (advance M.step p.state).cfg.control
        (write (p.width-3) (advance M.step p.state).cfg) i =
      value q.cfg.control (write (q.width-3) q.cfg) i
    rw [← h.data]
    exact value_write a y.old i

end G3.Vertical
