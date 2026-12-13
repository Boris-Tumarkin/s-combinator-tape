import G3.Track
import G3.Payload

/-!
# Reading the literal post-mark bits

Start at the first J lock of the Q header. Each body has a fixed
number of slots, each followed by a 6000-sign lock. The distances
between bodies depend only on the current role, since the final row
has color 1. Stop at its penultimate token. The two terminal tokens
are fixed blanks and are omitted from the payload.
-/
namespace G3.Encoding
open PacketRows RowWord
open Orbit (Machine Config)
open Reading (Word run preA N P slots bar)
open Vertical (Label slotsA slotsB)
open Certificate (lock length_lock)
variable {m n : Nat} {M : Machine m n} {x : Config m n} {z : Strip m n}

namespace Scan

def collect : Nat → Word → Word
  | d+1, v::vs => v :: collect d (vs.drop 6000)
  | _,_ => []

def fields (m n : Nat) (w : Word) : Word :=
  collect ((Vertical.Table.entries (α := Vertical.Key m n)).length + 1) (w.drop 6000)

/-- Number of signs to skip from one body start to the next. -/
def stride (m n : Nat) (role : Bool) : Nat :=
  let l := k m n
  b m n + ((l-2) + (if role then 3*l else 2*l + l) +
    (l-1+2) + 6000 + (l-2) + 3*l + (l-1+2))

theorem stride_pos (m n : Nat) (role : Bool) : 0 < stride m n role := by
  exact Nat.add_pos_left (Nat.add_pos_left (by decide : 0 < 6000) _) _

def walk (m n : Nat) (role : Bool) (w : Word) : List (Bool × Word) :=
  if w = [] then [] else
    let a := fields m n w
    if (Payload.read m n role a).map (·.pos) = some .pen then [] else
      (role,a) :: walk m n (!role) (w.drop (stride m n role))
termination_by w.length
decreasing_by
  rw [List.length_drop]
  have := stride_pos m n role
  have : 0 < w.length := List.length_pos_iff.mpr (by assumption)
  omega

end Scan

/-- Executable on any bit list, using only the two alphabet bounds. -/
def extract (m n : Nat) (w : Word) : Payload.Payload :=
  match Scan.walk m n true w with
  | [] => ([],[])
  | (_,a)::xs => (a,xs)

namespace Scan

private theorem collect_slots {h : Word} (len : h.length = 6000) (v w : Word) :
    collect v.length (slots h v ++ w) = v := by
  induction v with
  | nil => simp [slots,collect]
  | cons a vs ih =>
    rw [List.length_cons,slots,List.cons_append,List.append_assoc,collect,List.drop_left' len,ih]

private theorem fields_raw {j h v : Word} (lj : j.length = 6000) (lh : h.length = 6000)
    (count : v.length = (Vertical.Table.entries (α := Vertical.Key m n)).length + 1)
    (w : Word) : fields m n ((j ++ slots h v) ++ w) = v := by
  rw [fields,← count,List.append_assoc,List.drop_left' lj,collect_slots lh]

private theorem fieldsA (a : Label m n) (w : Word) :
    fields m n ((lock 1 ++ slots (lock 2) (slotsA a)) ++ w) = slotsA a :=
  fields_raw (length_lock _) (length_lock _) (by simp [slotsA]) w

private theorem fieldsB (a : Label m n) (w : Word) :
    fields m n (Seams.body (slotsB a) ++ w) = slotsB a :=
  fields_raw (by rw [Reading.bar_length,length_lock])
    (by rw [Reading.bar_length,length_lock]) (by simp [slotsB]) w

/-- Actual bit suffix starting at the body of the indicated token. -/
private def atBody (M : Machine m n) (z : Strip m n) (j : Nat) : Word :=
  let a := z.atPos j
  let v := (post M z (qx m n [.minus]) j).map Supply.bit
  if a.role then (lock 1 ++ slots (lock 2) (slotsA a.A)) ++ (run (k m n-2) N ++ v)
  else Seams.body (slotsB (a.B M)) ++ (run (k m n-2) P ++ v)

private theorem atBody_ne (M : Machine m n) (z : Strip m n) (j : Nat) :
    atBody M z j ≠ [] := by
  have nJ : lock 1 ≠ [] := List.length_pos_iff.mp (by rw [length_lock]; decide)
  have nb : bar (lock 1) ≠ [] := List.length_pos_iff.mp (by
    rw [Reading.bar_length,length_lock]; decide)
  simp only [atBody]
  split <;> simp [Seams.body,nJ,nb]

private theorem sample_at (M : Machine m n) (z : Strip m n) (j : Nat) :
    ((z.atPos j).role, fields m n (atBody M z j)) = Payload.sample M (z.atPos j) := by
  cases r : (z.atPos j).role <;>
    simp only [atBody,Payload.sample,r,fieldsA,fieldsB,Bool.false_eq_true,↓reduceIte]

private theorem read_at (M : Machine m n) (z : Strip m n) (j : Nat) :
    Payload.read m n (z.atPos j).role (fields m n (atBody M z j)) =
      some (z.atPos j).datum := by
  cases r : (z.atPos j).role <;>
    simp only [atBody,r,fieldsA,fieldsB,Payload.readA,Payload.readB,Token.A,Token.B,
      Bool.false_eq_true,↓reduceIte]

private def gapA (k : Nat) := run (k-2) N ++ Seams.grants k []
private def gapB (k : Nat) := run (k-2) P ++ Seams.tail k true [] ++ run k N ++
    Seams.decorated k true [] ++ preA (k-1) false

private theorem gapA_length (a : Label m n) :
    ((lock 1 ++ slots (lock 2) (slotsA a)) ++ gapA (k m n)).length = stride m n true := by
  rw [List.length_append,lengthA]
  simp only [gapA,Seams.grants,Seams.sepB,Seams.grant,Reading.preB,
    List.length_append,Reading.bar_length,length_lock,run,List.length_replicate,
    List.length_cons,List.length_nil,stride,ite_true]
  omega

private theorem gapB_length (a : Label m n) :
    (Seams.body (slotsB a) ++ gapB (k m n)).length = stride m n false := by
  rw [List.length_append,lengthB]
  simp only [gapB,Seams.tail,Seams.decorated,Seams.sepA,preA,Reading.lead,
    List.length_append,length_lock,run,List.length_replicate,
    List.length_cons,List.length_nil,stride,Bool.false_eq_true,↓reduceIte]
  omega

private theorem afterA {j : Nat} (s : Solid M z) (u : j+1 < z.width)
    (r : (z.atPos j).role = true) :
    atBody M z j = ((lock 1 ++ slots (lock 2) (slotsA (z.atPos j).A)) ++ gapA (k m n)) ++
       atBody M z (j+1) := by
  have b1 : (z.atPos (j+1)).role = false := by rw [s.flip j u,r]; rfl
  simp only [atBody,post,r,b1,Bool.false_eq_true,↓reduceIte,bit_grants,bit_outB,
    gapA,Seams.grants,Seams.sepB,Seams.grant,Seams.body,Seams.outB,
    List.append_nil,List.append_assoc]

private theorem afterB {j : Nat} (s : Solid M z) (f : z.raw.head.kind = .F)
    (u : j+1 < z.width) (r : (z.atPos j).role = false) :
    atBody M z j = (Seams.body (slotsB ((z.atPos j).B M)) ++ gapB (k m n)) ++
       atBody M z (j+1) := by
  have a1 : (z.atPos (j+1)).role = true := by rw [s.flip j u,r]; rfl
  have nilMark : (z.atPos (j+1)).A.datum.marked = none := by
    have nh : (z.atPos (j+1)).shape ≠ .header :=
      fun e => Nat.succ_ne_zero j ((s.head (j+1) u).mp e)
    cases t : (z.atPos (j+1)).shape <;> first | contradiction | simp [Token.A,Token.datum,t]
  have col : Vertical.color .F = true := rfl
  have e : (post M z (qx m n [.minus]) j).map Supply.bit =
      Seams.tail (k m n) true (run (k m n) N ++ Seams.decorated (k m n) true
        (Seams.outA (k m n) false (slotsA (z.atPos (j+1)).A)
          ((post M z (qx m n [.minus]) (j+1)).map Supply.bit))) := by
    rw [post,ite_eq_right (by rw [r]; decide),postB,ite_eq_right (Nat.ne_of_lt u),
      bit_tail,s.kind (by omega),f,col,menu s.toPacked _ j u r,s.kind u,f,col]
    simp only [Seams.faceA,nilMark,Option.isSome_none]
  simp only [atBody,r,a1,Bool.false_eq_true,↓reduceIte,e,gapB,Seams.tail,Seams.decorated,
    Seams.sepA,Seams.outA,List.append_nil,List.append_assoc]

private theorem skip {j : Nat} (s : Solid M z) (f : z.raw.head.kind = .F)
    (u : j+1 < z.width) :
    (atBody M z j).drop (stride m n (z.atPos j).role) = atBody M z (j+1) := by
  cases r : (z.atPos j).role with
  | true => rw [afterA s u r,List.drop_left' (gapA_length _)]
  | false => rw [afterB s f u r,List.drop_left' (gapB_length _)]

private theorem walk_at (s : Solid M z) (f : z.raw.head.kind = .F)
    (d j : Nat) (len : j + d + 2 = z.width) :
    walk m n (z.atPos j).role (atBody M z j) =
      List.ofFn (fun i : Fin d => Payload.sample M (z.atPos (i.val+j))) := by
  induction d generalizing j with
  | zero =>
    have p : (z.atPos j).datum.pos = .pen :=
      (Token.pos_pen _).mpr ((s.pen_iff (by omega)).mpr len)
    rw [walk,ite_eq_right (atBody_ne M z j)]
    simp only [read_at,Option.map_some,p,ite_true,List.ofFn_zero]
  | succ d ih =>
    have u : j+1 < z.width := by omega
    have p : (z.atPos j).datum.pos ≠ .pen := fun e => by
      have := (s.pen_iff (by omega)).mp ((Token.pos_pen _).mp e)
      omega
    rw [walk,ite_eq_right (atBody_ne M z j)]
    simp only [read_at,Option.map_some,Option.some.injEq,p,ite_false,
      skip s f u,sample_at,List.ofFn_succ,Fin.val_zero,Nat.zero_add]
    rw [← s.flip _ u,ih (j+1) (by omega)]
    congr 1
    apply congrArg List.ofFn
    funext i
    rw [Fin.val_succ,show i.val+1+j = i.val+(j+1) by omega]

private theorem at_start (s : Solid M z) (f : z.raw.head.kind = .F) :
    (z.atPos 0).role = true ∧ (postMark M z).map Supply.bit = atBody M z 0 := by
  have first : (z.atPos 0).role = true := by
    rw [Token.role,s.head0,s.kind s.pos,f]
    rfl
  refine ⟨first,?_⟩
  simp only [postMark,List.map_append,bit_plain,atBody,first,ite_true,List.append_assoc]

theorem complete (s : Solid M z) (f : z.raw.head.kind = .F) :
    extract m n ((postMark M z).map Supply.bit) = Payload.expose M z := by
  have sz := s.size
  obtain ⟨r,e⟩ := at_start s f
  have start := walk_at s f (z.len+1) 0 (by unfold Strip.len; omega)
  rw [r,List.ofFn_succ] at start
  rw [extract,e,start]
  simp only [Fin.val_zero,Fin.val_succ,Nat.add_zero,Payload.expose,Payload.sample,r,ite_true]

end Scan

/-- The data that the row-level decoder expects are recovered from the
    bits of the actual post-mark suffix without a machine transition. -/
theorem extract_correct (h : Last M x z) :
    extract m n ((postMark M z).map Supply.bit) = Payload.expose M z := by
  have f := h.sound.2.1
  obtain ⟨p,_,d,t,c⟩ := h
  exact Scan.complete (c.symm.solid p t.packed) f

end G3.Encoding
