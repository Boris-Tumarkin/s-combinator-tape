import G3.Encoding

/-!
One finite program for each machine and input. The event index i
parameterizes only the proof predicates, never the words or the seed.
-/
namespace G3.Encoding
open Supply Lineage
open Packets (Program front)
open Certificate (lock)
open Reading (bar slots)
open Vertical (Label slotsA slotsB color)
open Orbit (Machine Config)
open PacketRows (Packet Token items palette firstD terminalA terminalB)

variable {m n : Nat}

/-- b includes the initial lock and one sign plus one H per slot. -/
def b (m n : Nat) := 6000 + 6001 * (1 + (Vertical.Table.entries
  (α := Vertical.Key m n)).length)
def r (m n : Nat) := 3043 + b m n
def g (m n : Nat) := 100 * (b m n + 100) - 7
def k (m n : Nat) := g m n + 7

theorem k_eq (m n : Nat) : k m n = 100 * (b m n + 100) := by unfold k g; omega
theorem k_ge (m n : Nat) : 6010 ≤ k m n := by rw [k_eq]; omega
theorem r_lt (m n : Nat) : r m n < k m n := by rw [k_eq,r]; omega

private theorem slotLength (l w : Reading.Word) (h : l.length = 6000) :
    (slots l w).length = 6001 * w.length := by
  induction w with
  | nil => simp [slots]
  | cons a w ih => simp only [slots,List.length_cons,List.length_append,h,ih]; omega

theorem lengthA (a : Label m n) :
    (lock 1 ++ slots (lock 2) (slotsA a)).length = b m n := by
  rw [List.length_append,Certificate.length_lock,slotLength _ _ (Certificate.length_lock _)]
  simp only [b,Vertical.slotsA,List.length_cons,List.length_map,Nat.add_comm 1]

theorem lengthB (a : Label m n) :
    (Seams.body (slotsB a)).length = b m n := by
  rw [Seams.body,List.length_append,Reading.bar_length,Certificate.length_lock,
    slotLength _ _ (by rw [Reading.bar_length,Certificate.length_lock])]
  simp only [b,Vertical.slotsB,List.length_cons,List.length_map,Nat.add_comm 1]

theorem bodyB (a : Label m n) : Seams.Body (k m n) (Seams.body (slotsB a)) := by
  apply Seams.Body.of_slots
  change (Seams.body (slotsB a)).length ≤ k m n
  rw [lengthB,k_eq]
  omega

theorem budget (a : Label m n) :
    (Seams.body (slotsB a)).count Reading.N + 3043 ≤ r m n := by
  have := List.count_le_length (a := Reading.N) (l := Seams.body (slotsB a))
  rw [lengthB] at this
  unfold r
  omega

/-- A header always has the plain prelude. -/
def pair (a b : Label m n) (x : Word) : Word :=
  decorated (k m n) (if a.datum.pos = .header then false else color a.datum.kind)
    (outA (k m n) a (grants (k m n) (outB (k m n) b x)))

def dEnd (m n : Nat) : Word :=
  core (k m n) ++ dFront (k m n) (r m n) ++ front (2*k m n) []

def qEnd (m n : Nat) : Word :=
  core (k m n) ++ qFront (k m n) (r m n)

def header (h : Label m n) : Word :=
  grant (k m n) (outB (k m n) h (tail (k m n) (color h.datum.kind) []))

def finish (M : Machine m n) (p : Packet m n) : Word :=
  if p.2.1.shape = .last then
    match p.2.2 with
    | none => dEnd m n
    | some h => qEnd m n ++ header (h.B M)
  else tail (k m n) (color p.2.1.kind) []

/-- Variable packet after its leading k negatives. -/
def packet (M : Machine m n) (p : Packet m n) : Word :=
  pair p.1.A (p.2.1.B M) (finish M p)

/-- Terminal after its leading k negatives and before the last minus. -/
def terminal (m n : Nat) : Word :=
  pair (terminalA m n) (terminalB m n) (qEnd m n ++ grant (k m n) [])

/-- The literal Q row up to but excluding its final A,B pair. -/
def opening (M : Machine m n) (x : Config m n) : Word :=
  (items (PacketRows.launch M x) none true).flatMap
    (fun p => front (k m n) (packet M p))

def firstEnd (M : Machine m n) (x : Config m n) : Word :=
  let q := PacketRows.launch M x
  pair (q.atPos (q.width-2)).A ((q.atPos (q.width-1)).B M) (qEnd m n)

def firstPart (M : Machine m n) (x : Config m n) : Word :=
  front (2*k m n) (opening M x ++ front (k m n) (firstEnd M x))

def secondPart (M : Machine m n) (x : Config m n) : Word := header (firstD M x)

/-- The initial negative run is nonempty. Program stores its first minus
separately so that no empty launch can enter the writer. -/
def rest (M : Machine m n) (x : Config m n) : Word :=
  front (2*k m n-1) (opening M x ++ front (k m n) (firstEnd M x) ++ secondPart M x)

def variables (M : Machine m n) : List Word := (palette M).map (packet M)

def program (M : Machine m n) (x : Config m n) (i : Nat) : Program :=
  ⟨g m n,variables M,terminal m n,negatives (firstPart M x),rest M x,
    fun w => BFront i w ∧ Sign.plus none ∈ w ∧
      ∃ p, (.minus :: rest M x) = p ++ padded 2 (front (g m n+6) w) ∨
           ∃ y ∈ variables M, y = p ++ padded 2 (front (g m n+6) w),
    fun w => BFront i w ∧ Sign.plus none ∈ w ∧
      ∃ p, terminal m n ++ [.minus] = p ++ w⟩

theorem rest_eq (M : Machine m n) (x : Config m n) :
    Sign.minus :: rest M x = firstPart M x ++ secondPart M x := by
  unfold rest firstPart front
  have pos : 0 < 2*k m n := by have := k_ge m n; omega
  generalize 2*k m n = t at *
  cases t with
  | zero => omega
  | succ t => simp [List.replicate_succ]

theorem big (M : Machine m n) (x : Config m n) :
    negatives (firstPart M x) < negatives (.minus :: rest M x) := by
  rw [rest_eq]
  unfold negatives
  rw [List.count_append]
  have hit : Sign.minus ∈ secondPart M x := by
    unfold secondPart header grant plain Seams.grant Reading.preB
    simp [sign,Reading.N]
  exact Nat.lt_add_of_pos_right (List.count_pos_iff.mpr hit)

def seed (M : Machine m n) (x : Config m n) : STape.Tm :=
  let p := program M x 10
  Supply.start p.d (p.ys.map (front p.k)) p.launch p.endWord

theorem seed_eq (M : Machine m n) (x : Config m n) (i : Nat) :
    let p := program M x i
    seed M x = Supply.start p.d (p.ys.map (front p.k)) p.launch p.endWord := rfl

end G3.Encoding
