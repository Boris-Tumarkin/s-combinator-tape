import G3.Encoding
import G3.Packets

/-! Passing between signed prefixes and the untagged packet equations.
The two visits to the same signed word can stop at different places. -/
namespace G3.Encoding
open Supply
open Vertical (Label slotsA slotsB)
open Reading (preA P N run)
variable {i k m n : Nat} {A B : Label m n} {p t w : Word}
  {x y z : Reading.Word} {c : Bool}

def Cut (i : Nat) (w : Word) (x : Reading.Word) : Prop :=
  ∃ a b : Word, w = a ++ b ∧ (b = [.minus] ∨ ∃ t, b = .plus (some i) :: t) ∧
    x = a.map bit

theorem Cut.marked (a b : Word) (i : Nat) :
    Cut i (a ++ .plus (some i) :: b) (a.map bit) :=
  ⟨a,_,rfl,.inr ⟨b,rfl⟩,rfl⟩

theorem Cut.last (a : Word) (i : Nat) : Cut i (a ++ [.minus]) (a.map bit) :=
  ⟨a,_,rfl,.inl rfl,rfl⟩

theorem Cut.ne (f : Cut i w x) : w ≠ [] := by
  obtain ⟨a,b,rfl,h,_⟩ := f
  rcases h with rfl | ⟨t,rfl⟩ <;> simp

theorem Cut.pull (f : Cut i (p ++ t) x)
    (miss : Sign.plus (some i) ∉ p) (ne : t ≠ []) :
    ∃ y, Cut i t y ∧ x = p.map bit ++ y := by
  obtain ⟨a,b,e,h,rfl⟩ := f
  rcases List.append_eq_append_iff.mp e with ⟨u,rfl,rfl⟩ | ⟨u,rfl,rfl⟩
  · exact ⟨_,⟨u,b,rfl,h,rfl⟩,List.map_append⟩
  · cases u with
    | nil => exact ⟨[],⟨[],_,rfl,h,rfl⟩,by simp⟩
    | cons s u =>
      rcases h with e | ⟨z,e⟩
      · exact (ne (List.append_eq_nil_iff.mp (List.cons.inj e).2).2).elim
      · have := (List.cons.inj e).1
        subst s
        simp at miss

theorem plain_miss (x : Reading.Word) (i : Nat) :
    Sign.plus (some i) ∉ plain x := by
  intro h
  obtain ⟨s,_,e⟩ := List.mem_map.mp h
  cases s <;> simp [sign] at e

theorem Cut.plain_left (f : Cut i (plain y ++ t) x) (ne : t ≠ []) :
    ∃ z, Cut i t z ∧ x = y ++ z := by
  simpa only [bit_plain] using f.pull (plain_miss _ i) ne

private theorem stamp_cut (f : Cut i (stamp A ++ t) x) (_ne : t ≠ []) :
    (mark A = some i ∧ x = []) ∨ ∃ y, Cut i t y ∧ x = (stamp A).map bit ++ y := by
  cases e : mark A with
  | none =>
    simp only [stamp,e,Option.toList_none,List.map_nil,List.nil_append] at f ⊢
    exact .inr ⟨x,f,rfl⟩
  | some j =>
    change Cut i ((mark A).toList.map (fun j => .plus (some j)) ++ t) x at f
    rw [e] at f
    obtain ⟨a,b,h,stop,rfl⟩ := f
    change Sign.plus (some j) :: t = a ++ b at h
    cases a with
    | nil =>
      simp only [List.nil_append] at h
      subst b
      rcases stop with g | ⟨z,g⟩
      · cases g
      · exact .inl ⟨by simpa using (List.cons.inj g).1,rfl⟩
    | cons s a =>
      obtain ⟨rfl,he⟩ := List.cons.inj h
      exact .inr ⟨a.map bit,⟨a,b,he,stop,rfl⟩,by simp [stamp,e]⟩

theorem Cut.outA (f : Cut i (G3.Encoding.outA k A t) x) (ne : t ≠ []) :
    (mark A = some i ∧ x = preA (k-1) false) ∨
    ∃ y, Cut i t y ∧ x = Seams.outA k A.datum.marked.isSome (slotsA A) y := by
  simp only [G3.Encoding.outA,List.append_assoc] at f
  obtain ⟨u,hu,rfl⟩ := f.plain_left (by simp [ne])
  rcases stamp_cut hu (by simp [ne]) with ⟨e,rfl⟩ | ⟨v,hv,rfl⟩
  · exact .inl ⟨e,by simp⟩
  obtain ⟨y,hy,rfl⟩ := hv.plain_left ne
  exact .inr ⟨y,hy,by simp [Seams.outA,Reading.preA,Reading.lead]⟩

theorem Cut.pair (f : Cut i (decorated k c (G3.Encoding.outA k A (grants k (outB k B t)))) x)
    (ne : t ≠ []) :
    (mark A = some i ∧ x = Seams.decorated k c (preA (k-1) false)) ∨
    ∃ y, Cut i t y ∧ x = Seams.decorated k c
      (Seams.outA k A.datum.marked.isSome (slotsA A) (Seams.grants k (Seams.outB k (slotsB B) y))) := by
  obtain ⟨u,h,rfl⟩ := f.plain_left (by simp [G3.Encoding.outA,grants,outB,ne])
  rcases h.outA (by simp [grants,outB,ne]) with ⟨e,rfl⟩ | ⟨v,hv,rfl⟩
  · exact .inl ⟨e,by cases c <;> simp [Seams.decorated,Seams.sepA]⟩
  obtain ⟨w,hw,rfl⟩ := hv.plain_left (by simp [outB,ne])
  obtain ⟨y,hy,rfl⟩ := hw.plain_left ne
  refine .inr ⟨y,hy,?_⟩
  cases c <;> simp [Seams.decorated,Seams.sepA,Seams.grants,Seams.sepB,Seams.grant,Seams.outB]

theorem Cut.startsN (f : Cut i (Sign.minus :: w) x) (ne : w ≠ []) :
    Seams.startsN x := by
  obtain ⟨a,b,h,e,rfl⟩ := f
  cases a with
  | nil =>
    simp only [List.nil_append] at h
    subst b
    rcases e with h|⟨t,h⟩
    · exact (ne (List.cons.inj h).2).elim
    · cases h
  | cons s t =>
    have eq := (List.cons.inj h).1
    subst s
    exact ⟨_,rfl⟩

theorem Cut.front (f : Cut i (Packets.front k t) x) (ne : t ≠ []) :
    ∃ y, Cut i t y ∧ x = run k N ++ y := by
  unfold Packets.front at f
  obtain ⟨y,hy,e⟩ := f.pull (by simp) ne
  exact ⟨_,hy,by simpa [bit,run,N] using e⟩

end G3.Encoding

