import G3.RowWords

namespace G3.Encoding.RowWord
open Supply PacketRows
open Packets (front)
open Orbit (Machine Config)
open Vertical (Label slotsA slotsB color)
open Reading (Reads run P N preB preA)
open Seams (Rail startsN faceA faceB)
variable {m n : Nat} {M : Machine m n} {a : Strip m n} {x : Word}

@[simp] theorem bit_front (j : Nat) (x : Word) :
    (front j x).map bit = run j N ++ x.map bit := by
  simp [front,bit,run,N]

def postB (M : Machine m n) (a : Strip m n) (x : Word) (i : Nat) :=
  if i+1 = a.width then x else
    tail (k m n) (color (a.atPos i).kind) (suffix M a (i+1) x)

def post (M : Machine m n) (a : Strip m n) (x : Word) (i : Nat) :=
  if (a.atPos i).role then
    grants (k m n) (outB (k m n) ((a.atPos (i+1)).B M) (postB M a x (i+1)))
  else postB M a x i

def remA (M : Machine m n) (a : Strip m n) (x : Word) (i : Nat) :=
  outA (k m n) (a.atPos i).A (post M a x i)

theorem lead (p : Packed M a) (i : Nat) (hi : i < a.width) (h : (a.atPos i).role = true)
    (x : Word) :
    suffix M a i x = front (k m n)
      (decorated (k m n) (if i = 0 then false else color (a.atPos i).kind)
        (remA M a x i)) := by
  have e : (a.atPos i).A.datum.pos = .header ↔ i = 0 := by
    rw [← p.head i hi]
    cases t : (a.atPos i).shape <;> simp [Token.A,Token.datum,t]
    split <;> simp
  rw [lead_pair p i hi h x, pair]
  have c : (a.atPos i).A.datum.kind = (a.atPos i).kind := Token.datum_kind _
  simp only [c,e,remA,post,h,↓reduceIte,postB]

theorem menu (p : Packed M a) (x : Word) (i : Nat) (hi : i+1 < a.width)
    (r : (a.atPos i).role = false) :
    (suffix M a (i+1) x).map bit =
      run (k m n) N ++ Seams.decorated (k m n) (color (a.atPos (i+1)).kind)
        (faceA (k m n) (a.atPos (i+1)) ((post M a x (i+1)).map bit)) := by
  have h : (a.atPos (i+1)).role = true := by rw [p.flip i hi,r]; rfl
  rw [lead p _ hi h]
  simp only [Nat.succ_ne_zero,↓reduceIte,bit_front,bit_decorated,remA,bit_outA,faceA]

def rail (p : Packed M a) (x : Word) (hx : startsN (x.map bit)) : Rail (k m n) M where
  row := a
  post := fun i => (post M a x i).map bit
  entry := fun i => (suffix M a (i+1) x).map bit
  pos := p.pos
  legal := p.legal
  head := p.head
  last := p.last
  flip := p.flip
  packet := p.packet
  negative := by
    intro i _ r
    simp only [post,r,Bool.false_eq_true,↓reduceIte,postB]
    split
    · exact hx
    · rw [bit_tail]
      exact Seams.tail_starts (Nat.le_trans (by decide : 10 ≤ 6010) (k_ge m n)) _ _
  inside := by
    intro i hi r
    have v : (a.atPos (i+1)).role = false := by rw [p.flip _ hi,r]; rfl
    simp only [post,r,v,↓reduceIte,Bool.false_eq_true,bit_grants,bit_outB,faceB]
  outside := by
    intro i hi r
    simp only [post,r,Bool.false_eq_true,↓reduceIte,postB,Nat.ne_of_lt hi,bit_tail]
  menu := by
    intro i hi r
    rw [menu p x i hi r]
    exact .intended _

theorem clean (p : Packed M a) (x : Word) (hx : startsN (x.map bit)) :
    (rail p x hx).Clean := by
  intro i hi r
  exact ⟨menu p x i hi r,(p.seam i hi r).symm⟩

theorem qfront (p : Packed M a) (x : Word) (hx : startsN (x.map bit))
    (r : (a.atPos 0).role = true) :
    (rail p x hx).front 0 = (remA M a x 0).map bit := by
  simp only [Rail.front,rail,r,↓reduceIte,remA,bit_outA,faceA]

theorem dfront (p : Packed M a) (x : Word) (hx : startsN (x.map bit))
    (r : (a.atPos 0).role = false) :
    (rail p x hx).front 0 = preB (k m n-1) ++
      (outB (k m n) ((a.atPos 0).B M)
        (tail (k m n) (color (a.atPos 0).kind) (suffix M a 0 x))).map bit := by
  have v : 0+1 ≠ a.width := by have := (roles p).1; omega
  rw [skip_header p r]
  simp only [Rail.front,rail,r,Bool.false_eq_true,↓reduceIte,post,postB,v,faceB,bit_outB,bit_tail]

theorem qstart (p : Packed M a) (x : Word) (h : (a.atPos 0).role = true) :
    suffix M a 0 x = front (k m n) (remA M a x 0) := by
  rw [lead p _ p.pos h]
  simp [decorated,Seams.decorated,plain]

theorem dstart (p : Packed M a) (x : Word) (h : (a.atPos 0).role = false) :
    ∃ t, suffix M a 0 x = front (k m n) t := by
  have hi : 0+1 < a.width := by have := (roles p).1; omega
  have r : (a.atPos 1).role = true := by rw [p.flip _ hi,h]; rfl
  rw [skip_header p h, lead p 1 hi r]
  exact ⟨_,rfl⟩

theorem post_last (p : Packed M a) (x : Word) :
    (post M a x (a.width-1)).map bit = x.map bit := by
  have r : (a.atPos (a.width-1)).role = false := (roles p).2.2
  simp only [post,r,Bool.false_eq_true,↓reduceIte,postB,show a.width-1+1 = a.width by
    have := p.pos; omega]

theorem post_pen (p : Packed M a) (x : Word) :
    (post M a x (a.width-2)).map bit = Seams.grants (k m n)
      (Seams.outB (k m n) (slotsB ((last a).B M)) (x.map bit)) := by
  obtain ⟨w,r,_⟩ := roles p
  unfold pen at r
  have e : a.width-2+1 = a.width-1 := by omega
  simp only [post,r,↓reduceIte,e,bit_grants,bit_outB,postB,
    show a.width-1+1 = a.width by omega,last]

end G3.Encoding.RowWord
