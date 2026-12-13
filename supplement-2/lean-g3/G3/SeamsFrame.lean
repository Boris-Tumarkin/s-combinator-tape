import G3.RowRail
import G3.SeamsVisit

/-! A strip before any vertical or color checks. The A positions have
arbitrary shapes, including spurious additional headers. -/
namespace G3.Encoding
open Supply PacketRows
open Packets (front)
open Orbit (Machine Config)
open Vertical (Label slotsA slotsB color)
open RowWord
variable {m n : Nat} {M : Machine m n} {a : Strip m n}

structure Frame (M : Machine m n) (a : Strip m n) : Prop where
  pos : 0 < a.width
  legal : ∀ i, i < a.width → (a.atPos i).legal M
  head : ∀ i, i < a.width → (a.atPos i).role = false → ((a.atPos i).shape = .header ↔ i = 0)
  last : ∀ i, i < a.width → ((a.atPos i).shape = .last ↔ i+1 = a.width)
  flip : ∀ i, i+1 < a.width → (a.atPos (i+1)).role = !(a.atPos i).role
  packet : ∀ i, i+1 < a.width → (a.atPos i).role = true →
    Glued M (a.atPos i) (a.atPos (i+1)) ∧ (a.atPos i).guess = (a.atPos (i+1)).guess

namespace Frame

theorem of_packed (p : Packed M a) : Frame M a :=
  ⟨p.pos,p.legal,fun i hi _ => p.head i hi,p.last,p.flip,p.packet⟩

theorem last_role (p : Frame M a) {i : Nat} (hi : i+1 = a.width) :
    (a.atPos i).role = false := by
  rw [Token.role,(p.last i (by omega)).mpr hi]

theorem roles (p : Frame M a) : 2 ≤ a.width ∧ (pen a).role = true ∧
    (RowWord.last a).role = false := by
  have := p.pos
  have w : 2 ≤ a.width := by
    apply Decidable.byContradiction
    intro h
    have k := (p.head 0 p.pos (p.last_role (by omega))).mpr rfl
    have t := (p.last 0 p.pos).mpr (by omega)
    rw [k] at t
    contradiction
  have r : (a.atPos (a.width-1)).role = false := p.last_role (by omega)
  have e := p.flip (a.width-2) (by omega)
  rw [show a.width-2+1 = a.width-1 by omega,r] at e
  exact ⟨w,by simpa [pen] using e.symm,r⟩

theorem skip_header (_p : Frame M a) (h : (a.atPos 0).role = false) (x : Word) :
    suffix M a 0 x = suffix M a 1 x := by
  have e : interior a 0 = interior a 1 := by
    unfold interior
    cases a.width-2 with
    | zero => rfl
    | succ j => simp [List.range'_succ,pick,h]
  rw [suffix,suffix,e]

set_option maxRecDepth 4000 in
theorem lead_pair (p : Frame M a) (i : Nat) (hi : i < a.width)
    (u : (a.atPos i).role = true) (x : Word) :
    suffix M a i x = front (k m n)
      (pair (a.atPos i).A ((a.atPos (i+1)).B M)
        (if i+2 = a.width then x else
          tail (k m n) (color (a.atPos (i+1)).kind) (suffix M a (i+2) x))) := by
  have w : i+1 < a.width := by
    have t : i+1 ≠ a.width := fun e => by rw [p.last_role e] at u; contradiction
    omega
  by_cases j : i+2 = a.width
  · rw [ite_eq_left j]
    unfold suffix interior pen RowWord.last
    rw [show a.width-2-i = 0 by omega,show a.width-2 = i by omega,
      show a.width-1 = i+1 by omega]
    rfl
  · rw [ite_eq_right j]
    have t : i+2 < a.width := by omega
    have v : (a.atPos (i+1)).role = false := by rw [p.flip i w,u]; rfl
    have l : (a.atPos (i+2)).role = true := by rw [p.flip _ t,v]; rfl
    have r : i+3 ≠ a.width := fun e => by rw [p.last_role e] at l; contradiction
    have e : interior a i =
        (a.atPos i,a.atPos (i+1),none) :: interior a (i+2) := by
      rw [interior,interior,show a.width-2-i = (a.width-2-(i+2))+1+1 by omega]
      rw [List.range'_succ,List.range'_succ]
      simp only [List.filterMap_cons,pick,u,v,↓reduceIte,Bool.false_eq_true]
    have no : (a.atPos (i+1)).shape ≠ .last := fun e => j ((p.last _ w).mp e)
    have q : finish M (a.atPos i,a.atPos (i+1),none) =
        tail (k m n) (color (a.atPos (i+1)).kind) [] := by simp [finish,no]
    rw [suffix,e,blocks,List.flatMap_cons,List.append_assoc,G3.Encoding.packet,q,front_append,pair_append]
    simp only [suffix,blocks,tail,List.append_nil]


end Frame
end G3.Encoding

