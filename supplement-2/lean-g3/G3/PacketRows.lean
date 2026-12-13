import G3.SlotHistory

/-!
Rows before decoding. Every selected packet has a legal A-to-B join.
The B-to-A seams only agree on color. In particular no common kind,
phase, data, or horizontal state is assumed across such a seam.
-/
namespace G3.PacketRows
open Orbit Horizontal Horizontal.Raw Vertical

variable {m n : Nat}

inductive Shape where
  | header | body | pen | last
  deriving DecidableEq

/-- A finite description of a graph edge. Only a header uses the control
fields, and only an ordinary column uses the two states and cell. -/
structure Token (m n : Nat) where
  head : Header m n
  shape : Shape
  cell : Cell n
  s : ControlState n
  t : ControlState n
  finish : Bool
  guess : Guesses n

namespace Token

def kind (a : Token m n) := a.head.kind

def role (a : Token m n) : Bool :=
  match a.shape with
  | .header => roleA a.kind 0
  | .body => decide (a.s.parity.val = 0)
  | .pen => true
  | .last => false

def src (a : Token m n) : Option (Node n) :=
  match a.shape with
  | .header => none
  | .body => some (.scan a.s)
  | .pen => some .pen
  | .last => some .last

def dst (M : Machine m n) (a : Token m n) : Option (Node n) :=
  match a.shape with
  | .header => some (.scan (.beginRow M a.head))
  | .body => if a.finish then some .pen else some (.scan a.t)
  | .pen => some .last
  | .last => none

def datum (a : Token m n) : Data m n :=
  match a.shape with
  | .header => ⟨a.kind,.header,.inl a.head.old,.inl a.head.new,
      if a.kind = .F then some a.head.claim else none⟩
  | .body => ⟨a.kind, if a.s.count.val = 0 then .first else .cell,
      .inr (a.cell.x,a.cell.y),.inr (a.cell.u,a.cell.v),none⟩
  | .pen => ⟨a.kind,.pen,.inr (none,none),.inr (none,none),none⟩
  | .last => ⟨a.kind,.last,.inr (none,none),.inr (none,none),none⟩

def legal (M : Machine m n) (a : Token m n) : Prop :=
  match a.shape with
  | .header => a.head.new = (a.head.rule M).1 ∧
      (a.role = false → ∀ c, a.guess c = none)
  | .body => a.s.step a.cell = some a.t ∧ (a.finish = true → a.t.accept)
  | _ => True

def A (a : Token m n) : Label m n := ⟨a.datum,a.src,a.guess⟩
def B (M : Machine m n) (a : Token m n) : Label m n := ⟨a.datum,a.dst M,a.guess⟩

theorem datum_kind (a : Token m n) : a.datum.kind = a.kind := by
  cases h : a.shape <;> simp [datum,h]

theorem pos_last (a : Token m n) : a.datum.pos = .last ↔ a.shape = .last := by
  cases h : a.shape <;> simp [datum,h]
  split <;> simp

theorem pos_pen (a : Token m n) : a.datum.pos = .pen ↔ a.shape = .pen := by
  cases h : a.shape <;> simp [datum,h]
  split <;> simp

theorem src_cell {a : Token m n} (h : a.shape ≠ .header) : a.src ≠ none := by
  cases e : a.shape <;> simp_all [src]

end Token

def Glued (M : Machine m n) (a b : Token m n) : Prop :=
  a.kind = b.kind ∧ a.dst M = b.src

def Match (M : Machine m n) (a b : Token m n) : Prop :=
  (a.role = true ∧ b.role = false ∧ Test a.A (b.B M)) ∨
  (b.role = true ∧ a.role = false ∧ Test b.A (a.B M))

structure Strip (m n : Nat) where
  width : Nat
  atPos : Nat → Token m n

/-- One header, complete consecutive packets, last B at the endpoint.
For the D header and other nonlast B exits only color is checked. -/
structure Packed (M : Machine m n) (a : Strip m n) : Prop where
  pos : 0 < a.width
  legal : ∀ i, i < a.width → (a.atPos i).legal M
  head : ∀ i, i < a.width → ((a.atPos i).shape = .header ↔ i = 0)
  last : ∀ i, i < a.width → ((a.atPos i).shape = .last ↔ i+1 = a.width)
  flip : ∀ i, i+1 < a.width → (a.atPos (i+1)).role = !(a.atPos i).role
  packet : ∀ i, i+1 < a.width → (a.atPos i).role = true →
    Glued M (a.atPos i) (a.atPos (i+1)) ∧ (a.atPos i).guess = (a.atPos (i+1)).guess
  seam : ∀ i, i+1 < a.width → (a.atPos i).role = false →
    color (a.atPos i).kind = color (a.atPos (i+1)).kind

def Facing (M : Machine m n) (a b : Strip m n) : Prop :=
  ∀ i, i < a.width → i < b.width → Match M (a.atPos i) (b.atPos i)

structure Solid (M : Machine m n) (a : Strip m n) : Prop extends Packed M a where
  glue : ∀ i, i+1 < a.width → Glued M (a.atPos i) (a.atPos (i+1))

variable {M : Machine m n} {a b : Strip m n}

theorem Facing.symm (h : Facing M a b) : Facing M b a :=
  fun i u v => (h i v u).symm

theorem Packed.last_role (p : Packed M a) {i : Nat} (hi : i+1 = a.width) :
    (a.atPos i).role = false := by
  rw [Token.role,(p.last i (by omega)).mpr hi]

theorem Packed.pen (p : Packed M a) {i : Nat} (hi : i < a.width)
    (h : (a.atPos i).shape = .pen) : i+2 = a.width := by
  have j : i+1 < a.width := by
    have : i+1 ≠ a.width := fun e => by
      have bad := (p.last i hi).mpr e
      rw [h] at bad
      contradiction
    omega
  have e := (p.packet i j (by rw [Token.role,h])).1.2
  apply (p.last (i+1) j).mp
  cases t : (a.atPos (i+1)).shape <;> simp_all [Token.src,Token.dst]

theorem Match.compatible {x y : Token m n} (h : Match M x y) :
    Compatible x.datum y.datum := by
  rcases h with ⟨_,_,e⟩|⟨_,_,e⟩
  · exact e.1
  · exact e.1.symm

theorem Facing.width (h : Facing M a b) (p : Packed M a) (q : Packed M b)
    (le : b.width ≤ a.width) : a.width = b.width+1 := by
  let i := b.width-1
  have hi : i+1 = b.width := by have := q.pos; unfold i; omega
  have hb := (q.last i (by omega)).mpr hi
  have c := (h i (by omega) (by omega)).compatible
  have e : (a.atPos i).shape = .pen := by
    apply (Token.pos_pen _).mp
    have k := (Token.pos_last _).mpr hb
    rcases c with ⟨_,t,_⟩ | ⟨_,t,_⟩ <;> rw [k] at t
    · have bad (p : Place) : p.follows .last = false := by cases p <;> rfl
      rw [bad] at t
      contradiction
    · have good (p : Place) (e : Place.last.follows p = true) : p = .pen := by
        cases p <;> first | rfl | contradiction
      exact good _ t
  have := p.pen (by omega) e
  omega

/-- A B-to-A seam is covered by both comparisons. In the only case
where the other row is shorter, the uncovered extra token is B. -/
theorem Facing.solid (h : Facing M a b) (p : Packed M a) (q : Packed M b) :
    Solid M a := by
  refine ⟨p,?_⟩
  intro i hi
  cases r : (a.atPos i).role with
  | true => exact (p.packet i hi r).1
  | false =>
    have next : (a.atPos (i+1)).role = true := by rw [p.flip i hi,r]; rfl
    have hj : i+1 < b.width := by
      by_cases l : b.width ≤ a.width
      · have eq := h.width p q l
        have nl : i+1+1 ≠ a.width := fun e => by rw [p.last_role e] at next; contradiction
        omega
      · omega
    have e := p.seam i hi r
    rcases h i (by omega) (by omega) with ⟨bad,_⟩|⟨u,_,one⟩
    · rw [bad] at r; contradiction
    rcases h (i+1) hi hj with ⟨_,_,two⟩|⟨_,bad,_⟩
    · have cell : (a.atPos (i+1)).src ≠ none :=
        Token.src_cell (fun t => by have := (p.head _ hi).mp t; omega)
      have color_eq : color (a.atPos i).datum.kind = color (a.atPos (i+1)).datum.kind :=
        by rw [Token.datum_kind,Token.datum_kind,e]
      obtain ⟨kind,port⟩ := join_kind one two (q.packet i hj u).2 color_eq cell
      exact ⟨(Token.datum_kind _).symm.trans (kind.trans (Token.datum_kind _)),port⟩
    · rw [bad] at next; contradiction

end G3.PacketRows
