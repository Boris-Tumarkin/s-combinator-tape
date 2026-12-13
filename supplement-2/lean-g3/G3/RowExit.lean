import G3.RowRail

/-! The extra blank, exit and continuation for a printed pair of rows. -/
namespace G3.Encoding.RowWord
open Supply PacketRows
open Packets (front)
open Orbit (Machine Config)
open Vertical (Label slotsA slotsB color)
open Reading (Reads run P N preB preA)
open Seams (Rail startsN faceA faceB)
variable {m n : Nat} {M : Machine m n} {d q : Strip m n} {u v : Word}

def D (d : Strip m n) : Prop := (d.atPos 0).role = false
def Q (q : Strip m n) : Prop := (q.atPos 0).role = true

/-- x starts just after the two k runs supplied by D and the k
negatives of the next menu selection. -/
def dx (m n : Nat) (x : Word) := dEnd m n ++ front (k m n) x
def qx (m n : Nat) (y : Word) := qEnd m n ++ grant (k m n) y

def enter (M : Machine m n) (d : Strip m n) (x : Word) :=
  outB (k m n) ((d.atPos 0).B M)
    (tail (k m n) (color (d.atPos 0).kind) (suffix M d 0 x))

theorem enter_start (pd : Packed M d) (hd : D d) (x : Word) :
    Seams.QEnd (k m n) ((enter M d x).map bit) := by
  obtain ⟨t,e⟩ := dstart pd x hd
  rw [enter,e,bit_outB,bit_tail,bit_front]
  rw [Seams.outB,← List.append_assoc]
  exact .header (bodyB _) (.intended _) _

theorem bit_dx (m n : Nat) (x : Word) :
    (dx m n x).map bit =
      (Seams.uCore (k m n) ++ Seams.dFront (k m n) (r m n)) ++
      (run (2*k m n) N ++ (run (k m n) N ++ x.map bit)) := by
  simp only [dx,dEnd,List.map_append,bit_core,bit_dFront,bit_front,List.map_nil,
    List.append_nil,List.append_assoc]

theorem bit_qx (m n : Nat) (y : Word) :
    (qx m n y).map bit = Seams.uCore (k m n) ++
      (Seams.qFront (k m n) (r m n) ++ Seams.grant (k m n) (y.map bit)) := by
  simp only [qx,qEnd,List.map_append,bit_core,bit_qFront,bit_grant,List.append_assoc]

private theorem dxN (m n : Nat) (x : Word) : startsN ((dx m n x).map bit) := by
  rw [bit_dx]
  exact ⟨_,rfl⟩

private theorem qxN (m n : Nat) (x : Word) : startsN ((qx m n x).map bit) := by
  rw [bit_qx]
  exact ⟨_,rfl⟩

private theorem extra (z : Label m n) (w : Reading.Word) :
    Seams.grants (k m n) (Seams.outB (k m n) (slotsB z) (Seams.uCore (k m n) ++ w)) =
    Seams.extra (k m n) (Seams.body (slotsB z)) ++ w := by
  simp only [Seams.grants,Seams.grant,Seams.sepB,Seams.outB,Seams.body,
    Seams.extra,Seams.middle,List.append_assoc]

private theorem exit (pd : Packed M d) (pq : Packed M q) (h : Facing M d q)
    (hy : Seams.QEnd (k m n) (v.map bit))
    (e : Reads (u.map bit) (preB (k m n-1) ++ v.map bit)) :
    let j := min d.width q.width - 1
    Reads ((post M d (dx m n u) j).map bit) ((post M q (qx m n v) j).map bit) := by
  dsimp only
  have go (z : Label m n) (l : Bool) :=
    (Seams.extension_iff (k_ge m n) (r_lt m n) (bodyB z) (budget z)
      (Seams.Choice.intended (u.map bit)) hy l).mpr ⟨rfl,e⟩
  rcases Nat.le_total d.width q.width with w|w
  · have z := h.symm.width pq pd w
    rw [Nat.min_eq_left w,post_last pd, show d.width-1 = q.width-2 by omega,post_pen pq,
      bit_dx,bit_qx,extra]
    exact go ((last q).B M) false
  · have z := h.width pd pq w
    rw [Nat.min_eq_right w,post_last pq,show q.width-1 = d.width-2 by omega,post_pen pd,
      bit_qx,bit_dx,List.append_assoc (Seams.uCore _),extra,← List.append_assoc]
    exact go ((last d).B M) true

/-- Rewind one complete row crossing, including the extra cell.
Both visits use the actual same pair words. -/
theorem pass (pd : Packed M d) (pq : Packed M q) (hd : D d) (hq : Q q)
    (h : Facing M d q) (hy : Seams.QEnd (k m n) (v.map bit))
    (e : Reads (u.map bit) (preB (k m n-1) ++ v.map bit)) :
    Reads (preB (k m n-1) ++ (enter M d (dx m n u)).map bit)
          ((remA M q (qx m n v) 0).map bit) := by
  let s := rail pd (dx m n u) (dxN ..)
  let t := rail pq (qx m n v) (qxN ..)
  have op : s.Opposite t := by
    change (d.atPos 0).role ≠ (q.atPos 0).role
    rw [show (d.atPos 0).role = false from hd,show (q.atPos 0).role = true from hq]
    decide
  have r := (Rail.row_iff (k_ge m n) op).mpr
    ⟨h,clean pd _ _,clean pq _ _,exit pd pq h hy e⟩
  rw [show s.front 0 = _ from dfront pd _ _ hd,show t.front 0 = _ from qfront pq _ _ hq] at r
  exact r

theorem last_shape (p : Packed M d) : (last d).shape = .last :=
  (p.last _ (by have := p.pos; omega)).mpr (by have := p.pos; omega)

theorem spell_d (pd : Packed M d) (u : Word) :
    blocks M (items d none false) ++ front (k m n) u =
    suffix M d 0 (dx m n u) := by
  rw [blocks_row pd,suffix_append]
  simp only [finish,last_shape pd,↓reduceIte,dx]

theorem spell_q (pq : Packed M q) (x : Word) (d : Strip m n) :
    blocks M (items q (some (d.atPos 0)) false) ++ suffix M d 0 x =
    suffix M q 0 (qx m n (enter M d x)) := by
  rw [blocks_row pq,suffix_append]
  simp only [finish,last_shape pq,↓reduceIte,header,qx,enter,Token.B,Token.datum_kind,
    grant,outB,tail,List.append_nil,List.append_assoc]

theorem spell_both (pq : Packed M q) (pd : Packed M d) (u : Word) :
    blocks M (items q (some (d.atPos 0)) false) ++
      (blocks M (items d none false) ++ front (k m n) u) =
    suffix M q 0 (qx m n (enter M d (dx m n u))) := by
  rw [spell_d pd,spell_q pq]

end G3.Encoding.RowWord
