import G3.SeamsFrame
import G3.RowExit

/-! Preserve the actual unconsumed mark or terminal negative while
advancing through a strip. -/
namespace G3.Encoding
open Supply
open Lineage (AcceptsFrom)
open Reading (Reads run N P preB preA)
open Vertical (Label slotsA slotsB color)
open PacketRows
open RowWord
open Orbit (Machine)
open Packets (front)
variable {j m n i : Nat} {u v a b t : Word} {x y : Reading.Word}
  {s : Bool} {A B : Label m n} {M : Machine m n}

def ReadingAt (i : Nat) (s : Bool) (a b : Word) : Prop :=
  if s then AcceptsFrom i a b else AcceptsFrom i b a

def EndAt (i : Nat) (s : Bool) (b : Word) : Prop :=
  if s then ∃ t, b = .plus (some i) :: t else b = [.minus]

def Part (i : Nat) (s : Bool) (w : Word) (x : Reading.Word) : Prop :=
  ∃ a b : Word, w = a ++ b ∧ EndAt i s b ∧ x = a.map bit

theorem Part.cut (h : Part i s a x) : Cut i a x := by
  obtain ⟨a,b,e,t,rfl⟩ := h
  exact ⟨a,b,e,by cases s; exact .inl t; exact .inr t,rfl⟩

theorem ReadingAt.swap (h : ReadingAt i s a b) : ReadingAt i (!s) b a := by
  cases s <;> exact h

theorem ReadingAt.unpack (h : ReadingAt i s a b) :
    ∃ x y, Part i s a x ∧ Part i (!s) b y ∧ Reads x y := by
  cases s with
  | true =>
    obtain ⟨a,b,t,rfl,rfl,r⟩ := h
    exact ⟨_,_,⟨a,_,rfl,⟨t,rfl⟩,rfl⟩,⟨b,_,rfl,rfl,rfl⟩,r⟩
  | false =>
    obtain ⟨a,b,t,rfl,rfl,r⟩ := h
    exact ⟨_,_,⟨b,_,rfl,rfl,rfl⟩,⟨a,_,rfl,⟨t,rfl⟩,rfl⟩,r.swap⟩

theorem ReadingAt.pack (h : Part i s a x) (g : Part i (!s) b y) (r : Reads x y) :
    ReadingAt i s a b := by
  obtain ⟨u,w,rfl,e,rfl⟩ := h
  obtain ⟨v,z,rfl,f,rfl⟩ := g
  cases s with
  | true =>
    obtain ⟨t,rfl⟩ := e
    exact ⟨u,v,t,rfl,by rw [show z = [.minus] from f],r⟩
  | false =>
    obtain ⟨t,rfl⟩ := f
    exact ⟨v,u,t,rfl,by rw [show w = [.minus] from e],r.swap⟩

theorem Part.pull (f : Part i s (u ++ t) x) (ne : t ≠ []) (miss : Sign.plus (some i) ∉ u) :
    ∃ y, Part i s t y ∧ x = u.map bit ++ y := by
  obtain ⟨a,b,e,h,rfl⟩ := f
  rcases List.append_eq_append_iff.mp e with ⟨v,rfl,rfl⟩ | ⟨v,rfl,rfl⟩
  · exact ⟨_,⟨v,b,rfl,h,rfl⟩,List.map_append⟩
  · cases v with
    | nil => exact ⟨[],⟨[],_,rfl,h,rfl⟩,by simp⟩
    | cons l v =>
      cases s
      · have hw : l :: v ++ t = [Sign.minus] := h
        exact (ne (List.append_eq_nil_iff.mp (List.cons.inj hw).2).2).elim
      · obtain ⟨z,hz⟩ := h
        have := (List.cons.inj hz).1
        subst l
        simp at miss

theorem Part.plain_left (f : Part i s (plain y ++ t) x) (ne : t ≠ []) :
    ∃ z, Part i s t z ∧ x = y ++ z := by
  simpa only [bit_plain] using f.pull ne (plain_miss _ i)

theorem Part.prepend (f : Part i s t x) (y : Reading.Word) :
    Part i s (plain y ++ t) (y ++ x) := by
  obtain ⟨u,w,rfl,e,rfl⟩ := f
  exact ⟨plain y ++ u,w,by simp,e,by simp⟩

private theorem stamp_part (f : Part i s (stamp A ++ t) x) :
    x = [] ∨ ∃ y, Part i s t y ∧ x = (stamp A).map bit ++ y := by
  cases e : mark A with
  | none =>
    simp only [stamp,e,Option.toList_none,List.map_nil,List.nil_append] at f ⊢
    exact .inr ⟨x,f,rfl⟩
  | some j =>
    change Part i s ((mark A).toList.map (fun j => .plus (some j)) ++ t) x at f
    rw [e] at f
    obtain ⟨a,b,h,stop,rfl⟩ := f
    change Sign.plus (some j) :: t = a ++ b at h
    cases a with
    | nil => exact .inl rfl
    | cons r a =>
      obtain ⟨rfl,he⟩ := List.cons.inj h
      exact .inr ⟨a.map bit,⟨a,b,he,stop,rfl⟩,by simp [stamp,e]⟩

theorem Part.takeA (f : Part i s (outA j A t) x) (ne : t ≠ []) :
    x = preA (j-1) false ∨
    ∃ y, Part i s t y ∧ x = Seams.outA j A.datum.marked.isSome (slotsA A) y := by
  simp only [outA,List.append_assoc] at f
  obtain ⟨z,hz,rfl⟩ := f.plain_left (by simp [ne])
  rcases stamp_part hz with rfl | ⟨v,hv,rfl⟩
  · exact .inl (by simp)
  obtain ⟨y,hy,rfl⟩ := hv.plain_left ne
  exact .inr ⟨y,hy,by simp [Seams.outA,Reading.preA,Reading.lead]⟩

theorem Part.takeB (f : Part i s (outB j B t) x) (ne : t ≠ []) :
    ∃ y, Part i s t y ∧ x = Seams.outB j (slotsB B) y := by
  obtain ⟨z,hz,rfl⟩ := f.plain_left ne
  exact ⟨z,hz,by simp [Seams.outB]⟩

def sideB (B : Label m n) (t : Word) : Word :=
  plain (preB (k m n-1)) ++ outB (k m n) B t

theorem Part.side (f : Part i s (sideB B t) x) (ne : t ≠ []) :
    ∃ z, Part i s t z ∧ x = preB (k m n-1) ++ Seams.outB (k m n) (slotsB B) z := by
  obtain ⟨_,g,rfl⟩ := f.plain_left (by simp [outB,ne])
  obtain ⟨_,r,rfl⟩ := g.takeB ne
  exact ⟨_,r,rfl⟩

theorem ReadingAt.body (h : ReadingAt i s (outA (k m n) A a) (sideB B b))
    (ha : a ≠ []) (hb : Begins b) :
    Vertical.Test A B ∧ ReadingAt i s a b := by
  obtain ⟨x,y,u,v,r⟩ := h.unpack
  obtain ⟨z,w,rfl⟩ := v.side hb.ne
  rcases u.takeA ha with rfl|⟨t,e,rfl⟩
  · exact (Reading.Reads.mark_excludes_lock _ _ (Certificate.lock_spec 1).complement r).elim
  obtain ⟨test,read⟩ := (Seams.token_iff (k_ge m n) A B (w.cut.neg hb)).mp r
  exact ⟨test,pack e w read⟩

theorem ReadingAt.seam {prev next : Bool}
    (h : ReadingAt i s
      (tail (k m n) prev (front (k m n) (decorated (k m n) next (outA (k m n) A a))))
      (grants (k m n) (outB (k m n) B b))) (ha : a ≠ []) (hb : b ≠ []) :
    next = prev ∧ ReadingAt i s (outA (k m n) A a) (sideB B b) := by
  obtain ⟨x,y,u,v,r⟩ := h.unpack
  obtain ⟨_,f,rfl⟩ := u.plain_left (by simp [decorated,outA,ha,Packets.front])
  have nb : outB (k m n) B b ≠ [] := by simp [outB,hb]
  obtain ⟨_,g,rfl⟩ := v.plain_left nb
  obtain ⟨_,p,rfl⟩ := f.pull (by simp [decorated,outA,ha]) (by simp)
  obtain ⟨z,q,rfl⟩ := p.plain_left (by simp [outA,ha])
  obtain ⟨w,l,e⟩ := g.takeB hb
  have left : Seams.RealA (k m n) z := by
    rcases q.takeA ha with rfl|⟨_,_,rfl⟩
    · exact .stop _
    · exact Seams.outA_real
  have trans : Reads
      (Seams.tail (k m n) prev (run (k m n) N ++ Seams.decorated (k m n) next z))
      (Seams.grants (k m n) (Seams.outB (k m n) (slotsB B) w)) := by
    rw [e] at r
    cases prev <;> cases next <;>
      simpa [Seams.tail,Seams.decorated,Seams.grants,Seams.sepB,Seams.sepA,Seams.grant,
        Seams.outB,bit,run,N] using r
  have step := (Seams.ordinary Certificate.checked_true
    (Nat.le_trans (by decide : 10 ≤ 6010) (k_ge m n)) left Seams.outB_real
    (.intended _) prev).mp trans
  exact ⟨step.2.1,pack q (g.prepend _) (by rw [e]; exact step.2.2)⟩

end G3.Encoding

