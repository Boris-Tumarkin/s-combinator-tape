import G3.Halting

/-!
# Position of the tag in a successful spelling

Only the A header of the final physical row can carry a mark.
The following definition starts at the actual J lock immediately after
that mark and includes the whole row through the terminal negative.
-/
namespace G3.Encoding
open Supply PacketRows RowWord Parse
open Orbit (Machine Config)
open Packets (front)
variable {m n i : Nat} {M : Machine m n} {x : Config m n}
  {z : Strip m n} {u v : Word}

def postMark (M : Machine m n) (z : Strip m n) : Word :=
  plain (Certificate.lock 1 ++ Reading.slots (Certificate.lock 2) (Vertical.slotsA (z.atPos 0).A)
    ++ Reading.run (k m n-2) Reading.N) ++ post M z (qx m n [.minus]) 0

namespace Track

/-- The whole spelling has just one occurrence of the designated sign,
    with exactly the recorded suffix, even if the read prefixes were
    given existentially. -/
def Located (M : Machine m n) (x : Config m n) (i : Nat) (v : Word) : Prop :=
  ∃ z, Last M x z ∧ (z.atPos 0).head.mark = some i ∧
    ∃ p, v = p ++ .plus (some i) :: postMark M z ∧
      Sign.plus (some i) ∉ p ∧ Sign.plus (some i) ∉ postMark M z

theorem Located.prepend (h : Located M x i v) (e : Sign.plus (some i) ∉ u) :
    Located M x i (u ++ v) := by
  obtain ⟨a,h,t,p,rfl,b,c⟩ := h
  exact ⟨a,h,t,u ++ p,(List.append_assoc ..).symm,by simp [e,b],c⟩

private theorem unique {a b t f : Word} {s : Sign}
    (h : a ++ s :: t = b ++ s :: f) (l : s ∉ b) (r : s ∉ f) : t = f := by
  induction b generalizing a with
  | nil =>
    cases a with
    | nil => exact (List.cons.inj h).2
    | cons _ a =>
      have e := (List.cons.inj h).2
      exact (r (by rw [← e]; simp)).elim
  | cons y b ih =>
    cases a with
    | nil => exact (l (by rw [← (List.cons.inj h).1]; simp)).elim
    | cons _ a => exact ih (List.cons.inj h).2 (fun q => l (.tail y q))

theorem Located.exact_tail {a t : Word} (h : Located M x i v)
    (e : v = a ++ .plus (some i) :: t) :
    ∃ z, Last M x z ∧ (z.atPos 0).head.mark = some i ∧ t = postMark M z := by
  obtain ⟨a,h,t,p,rfl,b,c⟩ := h
  exact ⟨a,h,t,unique e.symm b c⟩

end Track
end G3.Encoding
