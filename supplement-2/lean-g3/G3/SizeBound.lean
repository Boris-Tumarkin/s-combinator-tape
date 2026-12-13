import G3.Compiler
import G3.Detector

/-!
Size of the actual unshared input and a comparison count for a
literal detector. All bounds use ordinary finite types and lists.
-/
namespace G3.SizeBound
open STape STape.Tm
open Supply
open Packets (front)
open Orbit (Machine Config)
open Vertical (Table Label)
open PacketRows (Token Packet)

variable {m n : Nat}

/-- Extra S leaves contributed by the list of Build instructions. -/
def load (cs : List Tm) : Nat :=
  (cs.map (fun t => t.leaves + 6)).sum

theorem fold_size (cs : List Tm) (x : Tm) :
    (cs.foldl Push x).leaves = x.leaves + load cs := by
  induction cs generalizing x with
  | nil => simp [load]
  | cons a cs ih =>
    rw [List.foldl_cons,ih]
    simp only [load,List.map_cons,List.sum_cons,Push,E,M,pair,br,leaves]
    omega

theorem build_size (cs : List Tm) : (Build cs).leaves = G.leaves + load cs :=
  fold_size cs G

/-- Launch code occurs just once, as the rightmost menu site. -/
def weight (w : Word) : Nat := load (codes w)

theorem menu_size (d : Nat) (ys : List Word) (w : Word) :
    (menu d ys w).leaves = (menu d ys []).leaves + weight w := by
  induction ys with
  | nil =>
    simp [menu,build_size,weight,codes,load]
  | cons a ys ih =>
    change (pair (writer d a) (menu d ys w)).leaves =
      (pair (writer d a) (menu d ys [])).leaves + weight w
    simp only [pair,leaves,ih,Nat.add_assoc]

theorem start_size (d : Nat) (ys : List Word) (w e : Word) :
    (start d ys w e).leaves = (start d ys [] e).leaves + weight w := by
  simp only [start,Supply.seed,base,H,M,pair,br,leaves,build_size,load,reserveCode,
    List.map_append,List.map_cons,List.sum_append,List.sum_cons]
  rw [menu_size d ys w]
  omega

theorem weight_append (a b : Word) : weight (a ++ b) = weight a + weight b := by
  simp only [weight,load,codes,List.map_append,List.sum_append]

theorem weight_pad (i : Nat) :
    weight (List.replicate i (.plus none)) = 23*i := by
  have unit : (instr (.plus none)).leaves + 6 = 23 := rfl
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [List.replicate_succ, Nat.mul_succ,← ih]
    simp only [weight,load,codes,List.map_cons,List.sum_cons,unit]
    exact Nat.add_comm ..

/-- Account for one positive padding instruction per negative. -/
def charged (w : Word) : Nat := weight w + 23 * negatives w

theorem charged_append (a b : Word) : charged (a ++ b) = charged a + charged b := by
  simp only [charged,weight_append,negatives,List.count_append,Nat.mul_add]
  omega

/-- The whole palette and the terminal are independent of both stacks. -/
def fixed (M : Machine m n) : Nat :=
  (start (Encoding.g m n+2)
    ((Encoding.variables M).map (front (Encoding.k m n))) []
    (front (Encoding.k m n) (Encoding.terminal m n))).leaves

theorem seed_exact (M : Machine m n) (x : Config m n) :
    (Encoding.seed M x).leaves =
      fixed M + charged (Encoding.firstPart M x) + weight (Encoding.secondPart M x) := by
  let p := Encoding.program M x 10
  change (start p.d (p.ys.map (front p.k)) p.launch p.endWord).leaves = _
  rw [start_size]
  have hk : p.k = Encoding.k m n := rfl
  have hd : p.d = Encoding.g m n+2 := rfl
  have he : p.E = Encoding.terminal m n := rfl
  have hw : p.ys = Encoding.variables M := rfl
  have hr : p.r = Encoding.rest M x := rfl
  have hp : p.m = negatives (Encoding.firstPart M x) := by simp only [p,Encoding.program]
  simp only [Packets.Program.endWord,Packets.Program.launch,hk,hd,he,hw,hr,hp,
    Lineage.padded,Encoding.rest_eq,weight_append,weight_pad,charged]
  rw [← fixed]
  exact (show ∀ a b c d : Nat, a + (b + (c + d)) = a + (c + b) + d from by intros; omega) _ _ _ _

/-- Computable maximum over a complete finite enumeration. -/
def cap {α : Type} [Table α] (f : α → Nat) : Nat :=
  (Table.entries.map f).foldr max 0

theorem le_cap {α : Type} [Table α] (f : α → Nat) (x : α) : f x ≤ cap f := by
  suffices ∀ xs : List α, x ∈ xs → f x ≤ (xs.map f).foldr max 0 from
    this _ (Table.covers x)
  intro xs
  induction xs with
  | nil => simp
  | cons a xs ih =>
    intro hx
    rcases List.mem_cons.mp hx with rfl|h
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih h) (Nat.le_max_right ..)

/-- At most one opening packet is emitted per position. -/
def slope (M : Machine m n) : Nat :=
  cap (fun p : Packet m n => charged (front (Encoding.k m n) (Encoding.packet M p)))

theorem opening_size (M : Machine m n) (x : Config m n) :
    charged (Encoding.opening M x) ≤ Vertical.width x * slope M := by
  let ps := PacketRows.items (PacketRows.launch M x) none true
  have w : (PacketRows.launch M x).width = Vertical.width x := by
    change (Vertical.SlotHistory.first M x).row.width = _
    rw [Vertical.SlotHistory.first,(Vertical.initial_fit M x).row_eq]
    rfl
  have len : ps.length ≤ Vertical.width x := by
    rw [← w,← List.length_range (n := (PacketRows.launch M x).width)]
    exact List.length_filterMap_le ..
  apply Nat.le_trans _ (Nat.mul_le_mul_right (slope M) len)
  change charged (ps.flatMap fun p => front (Encoding.k m n) (Encoding.packet M p)) ≤ _
  clear len
  induction ps with
  | nil => exact Nat.le_of_eq (Nat.zero_mul _).symm
  | cons a ps ih =>
    rw [List.flatMap_cons,charged_append,List.length_cons,Nat.succ_mul,Nat.add_comm _ (slope M)]
    exact Nat.add_le_add (le_cap (fun p => charged (front (Encoding.k m n)
      (Encoding.packet M p))) a) ih

def endCost (M : Machine m n) (a b : Token m n) : Nat :=
  charged (front (Encoding.k m n) (Encoding.pair a.A (b.B M) (Encoding.qEnd m n)))

def endBound (M : Machine m n) : Nat :=
  cap (fun p : Token m n × Token m n => endCost M p.1 p.2)

def headerBound (m n : Nat) : Nat :=
  cap (fun p : Vertical.Data m n × Option (Vertical.Node n) × Vertical.Guesses n =>
      weight (Encoding.header ⟨p.1,p.2.1,p.2.2⟩))

theorem header_size (h : Label m n) : weight (Encoding.header h) ≤ headerBound m n := by
  cases h with
  | mk d p g =>
    exact le_cap (fun t : Vertical.Data m n × Option (Vertical.Node n) × Vertical.Guesses n =>
      weight (Encoding.header ⟨t.1,t.2.1,t.2.2⟩)) (d,p,g)

def extra (M : Machine m n) : Nat :=
  fixed M + charged (List.replicate (2*Encoding.k m n) .minus) + endBound M + headerBound m n

theorem seed_width (M : Machine m n) (x : Config m n) :
    (Encoding.seed M x).leaves ≤ extra M + Vertical.width x * slope M := by
  let a := PacketRows.launch M x
  have he : charged (front (Encoding.k m n) (Encoding.firstEnd M x)) ≤ endBound M :=
    le_cap (fun t : Token m n × Token m n => endCost M t.1 t.2)
      (a.atPos (a.width-2),a.atPos (a.width-1))
  have hh : weight (Encoding.secondPart M x) ≤ headerBound m n :=
    header_size (PacketRows.firstD M x)
  rw [seed_exact,Encoding.firstPart,front,charged_append,charged_append]
  have arith : ∀ a b c d e f g h : Nat,
      c ≤ f → d ≤ g → e ≤ h → a + (b + (c+d)) + e ≤ a + b + g + h + f := by
    intros; omega
  exact arith _ _ _ _ _ _ _ _ (opening_size M x) he hh

/-- Symbols across both input stacks. The fixed control alphabet is finite. -/
def inputLength (x : Config m n) := x.left.length + x.right.length

def intercept (M : Machine m n) := extra M + 13 * slope M

theorem seed_linear (M : Machine m n) (x : Config m n) :
    (Encoding.seed M x).leaves ≤ intercept M + inputLength x * slope M := by
  have w : Vertical.width x ≤ 13 + inputLength x := by
    simp only [Vertical.width,Orbit.Machine.height,inputLength]
    omega
  apply Nat.le_trans (seed_width M x)
  rw [intercept,Nat.add_assoc,← Nat.add_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ w) _

theorem nodes (t : Tm) : t.size + 1 = 2 * t.leaves := by
  induction t with
  | S => rfl
  | app l r hl hr => simp only [size,leaves]; omega

/-- The prefix rendering uses one symbol per node. -/
theorem seed_nodes (M : Machine m n) (x : Config m n) :
    (Encoding.seed M x).size + 1 ≤ 2 * (intercept M + inputLength x * slope M) := by
  rw [nodes]
  exact Nat.mul_le_mul_left 2 (seed_linear M x)

/-! ## Counting literal constructor comparisons -/

/-- The second component counts one constructor comparison per visit.
    Both children are compared on an application pair. -/
def compareTrees : Tm → Tm → Bool × Nat
  | S, S => (true,1)
  | app l r, app x y =>
    let a := compareTrees l x
    let b := compareTrees r y
    (a.1 && b.1, a.2 + b.2 + 1)
  | _, _ => (false,1)

theorem compare_eq (t u : Tm) : (compareTrees t u).1 = true ↔ t = u := by
  induction t generalizing u with
  | S => cases u <;> simp [compareTrees]
  | app l r hl hr => cases u <;> simp [compareTrees,hl,hr]

theorem compare_bound (t u : Tm) : (compareTrees t u).2 ≤ u.size := by
  induction u generalizing t with
  | S => cases t <;> simp [compareTrees,size]
  | app x y hx hy =>
    cases t with
    | S => simp [compareTrees,size]
    | app l r =>
      exact Nat.add_le_add_right (Nat.add_le_add (hx l) (hy r)) 1

/-- Charge all thirteen constructor positions of the outer pattern,
    even on an early mismatch. Neither hole incurs a comparison. -/
def probe (i : Nat) : Tm → Bool × Nat
  | (S ⬝ (S ⬝ a) ⬝ (S ⬝ _)) ⬝ (S ⬝ b ⬝ (S ⬝ _)) =>
    let x := compareTrees a (tag i)
    let y := compareTrees b B
    (x.1 && y.1, 13 + x.2 + y.2)
  | _ => (false,13)

theorem probe_eq (i : Nat) (t : Tm) : (probe i t).1 = atRoot i t := by
  unfold probe atRoot
  split
  · apply Bool.eq_iff_iff.mpr
    simp [compare_eq]
  · rename_i miss
    split
    · exact False.elim (miss _ _ _ _ rfl)
    · rfl

theorem tower_nodes (i : Nat) : (tower i).size = 2*i+1 := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [tower,br,size,ih]; omega

theorem tag_nodes (i : Nat) : (tag i).size = 2*i+35 := by
  have h : O.size = 31 := rfl
  simp only [tag,pair,size,h,tower_nodes]
  omega

theorem probe_bound (i : Nat) (t : Tm) : (probe i t).2 ≤ 2*i+101 := by
  unfold probe
  split
  · rename_i a _ b _
    have x := compare_bound a (tag i)
    have y := compare_bound b B
    rw [tag_nodes] at x
    rw [show B.size = 53 from rfl] at y
    dsimp only
    omega
  · dsimp only; omega

/-- Complete scan with a count, charging one additional case distinction
    at every node. The scan continues after a hit. -/
def scan (i : Nat) : Tm → Bool × Nat
  | S => (false,1)
  | app l r =>
    let a := probe i (l ⬝ r)
    let b := scan i l
    let c := scan i r
    (a.1 || b.1 || c.1, a.2 + b.2 + c.2 + 1)

theorem scan_eq (i : Nat) (t : Tm) : (scan i t).1 = detects i t := by
  induction t with
  | S => rfl
  | app l r hl hr => simp only [scan,detects,probe_eq,hl,hr]

theorem scan_linear (i : Nat) (t : Tm) : (scan i t).2 ≤ (2*i+102) * t.size := by
  induction t with
  | S => simp only [size,scan,Nat.mul_one]; omega
  | app l r hl hr =>
    have h := probe_bound i (l ⬝ r)
    simp only [size,scan,Nat.mul_add,Nat.mul_one]
    omega

theorem detect_halt (t : Tm) :
    ((scan 10 t).1 = true ↔ Raw 10 t) ∧ (scan 10 t).2 ≤ 122 * t.size := by
  exact ⟨by rw [scan_eq,detects_spec],scan_linear 10 t⟩

end G3.SizeBound
