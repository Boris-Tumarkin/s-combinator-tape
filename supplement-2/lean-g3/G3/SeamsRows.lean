import G3.SeamsCommon
import G3.PacketRows

/-! From two physical sign words to whole strips. The horizontal
hypotheses in Rail stop at the A-to-B packets. All intervening joins
are recovered from the reading, including their colors and full ports. -/
namespace G3.Seams
open Reading
open Orbit (Machine)
open PacketRows
open Vertical (slotsA slotsB color)
variable {m n k i : Nat} {M : Machine m n}

def faceA (k : Nat) (u : Token m n) (a : Word) : Word :=
  outA k u.A.datum.marked.isSome (slotsA u.A) a

def faceB (k : Nat) (M : Machine m n) (u : Token m n) (b : Word) : Word :=
  outB k (slotsB (u.B M)) b

/-- The explicit continuation after each compared body and the branch
spelled at each B-to-A entry. There is no cross-seam equality field. -/
structure Rail (k : Nat) (M : Machine m n) where
  row : Strip m n
  post : Nat → Word
  entry : Nat → Word
  pos : 0 < row.width
  legal : ∀ i, i < row.width → (row.atPos i).legal M
  head : ∀ i, i < row.width → ((row.atPos i).shape = .header ↔ i = 0)
  last : ∀ i, i < row.width → ((row.atPos i).shape = .last ↔ i+1 = row.width)
  flip : ∀ i, i+1 < row.width → (row.atPos (i+1)).role = !(row.atPos i).role
  packet : ∀ i, i+1 < row.width → (row.atPos i).role = true →
    Glued M (row.atPos i) (row.atPos (i+1)) ∧ (row.atPos i).guess = (row.atPos (i+1)).guess
  negative : ∀ i, i < row.width → (row.atPos i).role = false → startsN (post i)
  inside : ∀ i, i+1 < row.width → (row.atPos i).role = true →
    post i = grants k (faceB k M (row.atPos (i+1)) (post (i+1)))
  outside : ∀ i, i+1 < row.width → (row.atPos i).role = false →
    post i = tail k (color (row.atPos i).kind) (entry i)
  menu : ∀ i, i+1 < row.width → (row.atPos i).role = false →
    Choice k (decorated k (color (row.atPos (i+1)).kind)
      (faceA k (row.atPos (i+1)) (post (i+1)))) (entry i)

namespace Rail
variable {s t : Rail k M}

def front (s : Rail k M) (i : Nat) : Word :=
  if (s.row.atPos i).role then faceA k (s.row.atPos i) (s.post i)
  else preB (k-1) ++ faceB k M (s.row.atPos i) (s.post i)

def Good (s : Rail k M) (i : Nat) : Prop :=
  (s.row.atPos i).role = false →
    s.entry i = run k N ++ decorated k (color (s.row.atPos (i+1)).kind)
      (faceA k (s.row.atPos (i+1)) (s.post (i+1))) ∧
    color (s.row.atPos (i+1)).kind = color (s.row.atPos i).kind

theorem matched (hk : 6010 ≤ k) (u : i < s.row.width) (v : i < t.row.width)
    (op : (s.row.atPos i).role ≠ (t.row.atPos i).role) :
    Reads (s.front i) (t.front i) ↔
    PacketRows.Match M (s.row.atPos i) (t.row.atPos i) ∧ Reads (s.post i) (t.post i) := by
  have sw : ∀ {x y : Word}, Reads x y ↔ Reads y x := ⟨Reads.swap,Reads.swap⟩
  cases a : (s.row.atPos i).role <;> cases b : (t.row.atPos i).role
  · exact (op (a.trans b.symm)).elim
  · simp only [front,PacketRows.Match,a,b,Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false,
      false_and,true_and,false_or,faceA,faceB]
    rw [sw,token_iff hk (t.row.atPos i).A ((s.row.atPos i).B M) (s.negative i u a)]
    exact and_congr_right fun _ => sw
  · simp only [front,PacketRows.Match,a,b,Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false,
      false_and,true_and,or_false,faceA,faceB]
    exact token_iff hk _ _ (t.negative i v b)
  · exact (op (a.trans b.symm)).elim

private theorem pass (hk : 6010 ≤ k) (u : i+1 < s.row.width) (v : i+1 < t.row.width)
    (a : (s.row.atPos i).role = true) (b : (t.row.atPos i).role = false) :
    Reads (s.post i) (t.post i) ↔
    s.Good i ∧ t.Good i ∧ Reads (s.front (i+1)) (t.front (i+1)) := by
  have one := s.flip i u
  have two := t.flip i v
  rw [a] at one
  rw [b] at two
  have check := ordinary (y := faceB k M (s.row.atPos (i+1)) (s.post (i+1)))
    Certificate.checked_true (by omega) outA_real outB_real (t.menu i v b)
      (color (t.row.atPos i).kind)
  rw [s.inside i u a,t.outside i v b]
  simp only [Good,a,b,Bool.true_eq_false,false_implies,true_and,true_implies,front,
    one,two,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false]
  constructor
  · intro r
    obtain ⟨eq,c,r'⟩ := check.mp r.swap
    exact ⟨⟨eq,c⟩,r'.swap⟩
  · rintro ⟨⟨eq,c⟩,r⟩
    exact (check.mpr ⟨eq,c,r.swap⟩).swap

theorem transit (hk : 6010 ≤ k) (u : i+1 < s.row.width) (v : i+1 < t.row.width)
    (op : (s.row.atPos i).role ≠ (t.row.atPos i).role) :
    Reads (s.post i) (t.post i) ↔
    s.Good i ∧ t.Good i ∧ Reads (s.front (i+1)) (t.front (i+1)) := by
  cases a : (s.row.atPos i).role <;> cases b : (t.row.atPos i).role
  · exact (op (a.trans b.symm)).elim
  · have e := pass hk v u b a
    constructor
    · intro h
      obtain ⟨p,q,r⟩ := e.mp h.swap
      exact ⟨q,p,r.swap⟩
    · rintro ⟨p,q,r⟩
      exact (e.mpr ⟨q,p,r.swap⟩).swap
  · exact pass hk u v a b
  · exact (op (a.trans b.symm)).elim

def Opposite (s t : Rail k M) : Prop := (s.row.atPos 0).role ≠ (t.row.atPos 0).role

theorem Opposite.atI (op : Opposite s t) (u : i < s.row.width) (v : i < t.row.width) :
    (s.row.atPos i).role ≠ (t.row.atPos i).role := by
  induction i with
  | zero => exact op
  | succ i ih =>
    rw [s.flip i u,t.flip i v]
    simpa using ih (by omega) (by omega)

theorem advance (hk : 6010 ≤ k) (op : Opposite s t)
    (r : Reads (s.front 0) (t.front 0)) (u : i < s.row.width) (v : i < t.row.width) :
    PacketRows.Match M (s.row.atPos i) (t.row.atPos i) ∧ Reads (s.post i) (t.post i) := by
  induction i with
  | zero => exact (matched hk u v (op.atI u v)).mp r
  | succ i ih =>
    have a : i < s.row.width := by omega
    have b : i < t.row.width := by omega
    have f := (transit hk u v (op.atI a b)).mp (ih a b).2
    exact (matched hk u v (op.atI u v)).mp f.2.2

theorem facing (hk : 6010 ≤ k) (op : Opposite s t)
    (r : Reads (s.front 0) (t.front 0)) : Facing M s.row t.row :=
  fun _ u v => (advance hk op r u v).1

private theorem prior (s : Rail k M) (u : i < s.row.width)
    (e : (s.row.atPos i).shape = .pen) : i+2 = s.row.width := by
  have j : i+1 < s.row.width := by
    have ne : i+1 ≠ s.row.width := by
      intro f
      have t := (s.last _ u).mpr f
      rw [e] at t
      contradiction
    omega
  have glue := (s.packet i j (by rw [Token.role,e])).1.2
  apply (s.last _ j).mp
  rw [Token.dst,e] at glue
  cases f : (s.row.atPos (i+1)).shape <;> simp [Token.src,f] at glue ⊢

/-- Recover width before invoking Packed, which already asks for
seam colors even on the longer of the two strips. -/
theorem width (h : Facing M s.row t.row) (le : t.row.width ≤ s.row.width) :
    s.row.width = t.row.width + 1 := by
  let j := t.row.width - 1
  have u : j + 1 = t.row.width := by have := t.pos; unfold j; omega
  have e := (Token.pos_last _).mpr ((t.last j (by omega)).mpr u)
  have c := (h j (by omega) (by omega)).compatible
  have f : (s.row.atPos j).shape = .pen := by
    apply (Token.pos_pen _).mp
    rcases c with ⟨_,p,_⟩ | ⟨_,p,_⟩ <;> rw [e] at p
    · cases (s.row.atPos j).datum.pos <;> simp_all [Vertical.Place.follows]
    · cases f : (s.row.atPos j).datum.pos <;> simp [f,Vertical.Place.follows] at p ⊢
  have := s.prior (by omega) f
  omega

def Clean (s : Rail k M) : Prop := ∀ i, i+1 < s.row.width → s.Good i

theorem clean (hk : 6010 ≤ k) (op : Opposite s t)
    (r : Reads (s.front 0) (t.front 0)) : s.Clean := by
  intro j hj rb
  have next : (s.row.atPos (j+1)).role = true := by rw [s.flip j hj,rb]; rfl
  have v : j+1 < t.row.width := by
    by_cases le : t.row.width ≤ s.row.width
    · have diff := width (facing hk op r) le
      have ne : j+1+1 ≠ s.row.width := by
        intro eq
        rw [Token.role,(s.last _ hj).mpr eq] at next
        contradiction
      omega
    · omega
  have u' : j < s.row.width := by omega
  have v' : j < t.row.width := by omega
  exact ((transit hk hj v (op.atI u' v')).mp (advance hk op r u' v').2).1 rb

theorem Clean.packed (h : s.Clean) : Packed M s.row :=
  ⟨s.pos,s.legal,s.head,s.last,s.flip,s.packet,fun i hi b => (h i hi b).2.symm⟩

theorem solid (hk : 6010 ≤ k) (op : Opposite s t)
    (r : Reads (s.front 0) (t.front 0)) :
    Solid M s.row ∧ Solid M t.row ∧ Facing M s.row t.row := by
  have one := (clean hk op r).packed
  have two := (clean hk (Ne.symm op) r.swap).packed
  have f := facing hk op r
  exact ⟨f.solid one two,f.symm.solid two one,f⟩

theorem rewind (hk : 6010 ≤ k) (op : Opposite s t)
    (f : Facing M s.row t.row) (cs : s.Clean) (ct : t.Clean)
    (u : i < s.row.width) (v : i < t.row.width) (r : Reads (s.post i) (t.post i)) :
    Reads (s.front 0) (t.front 0) := by
  induction i with
  | zero => exact (matched hk u v (op.atI u v)).mpr ⟨f _ u v,r⟩
  | succ i ih =>
    have u' : i < s.row.width := by omega
    have v' : i < t.row.width := by omega
    have e := (matched hk u v (op.atI u v)).mpr ⟨f _ u v,r⟩
    exact ih u' v' ((transit hk u v (op.atI u' v')).mpr ⟨cs i u,ct i v,e⟩)

def lastPair (s t : Rail k M) : Nat := min s.row.width t.row.width - 1

/-- Exact row equivalence. The residual is precisely the pair of words
that enters the extra-cell theorem, after the aligned r runs. -/
theorem row_iff (hk : 6010 ≤ k) (op : Opposite s t) :
    Reads (s.front 0) (t.front 0) ↔
      Facing M s.row t.row ∧ s.Clean ∧ t.Clean ∧
      Reads (s.post (lastPair s t)) (t.post (lastPair s t)) := by
  have u : lastPair s t < s.row.width := by unfold lastPair; have := s.pos; omega
  have v : lastPair s t < t.row.width := by unfold lastPair; have := t.pos; omega
  constructor
  · intro h
    exact ⟨facing hk op h,clean hk op h,clean hk (Ne.symm op) h.swap,
      (advance hk op h u v).2⟩
  · rintro ⟨f,cs,ct,r⟩
    exact rewind hk op f cs ct u v r

end Rail
end G3.Seams

