import G3.SeamsHistory
import G3.Live

/-! Suffix avoidance on the signed continuations used by the compiler.
The maximum k-positive residue has already been paid against the first
k negatives at a call to Avoid. Reinsert these pairs on the two finite
prefixes, then apply the physical same-continuation theorem. -/
namespace G3.Packets
open Supply Lineage Seams
variable {k i : Nat} {u v a b : Word} {P : Program}

/-- At each candidate cut, one of the two paths is truncated at the
mark and the other just before the terminal negative. Only the bits
before those signs need to exhibit the self-suffix shape. -/
def OwnCuts (k i : Nat) (u v : Word) : Prop :=
  ∀ (a b z : Word),
    ((u = a ++ .plus (some i) :: z ∧ v = b ++ [.minus]) ∨
     (u = a ++ [.minus] ∧ v = b ++ .plus (some i) :: z)) →
    Own k (Reading.run k Reading.N ++ b.map bit) (a.map bit)

theorem OwnCuts.avoid (hk : 6010 ≤ k) (c : OwnCuts k i u v) : Avoid i u v := by
  constructor
  · rintro ⟨a,b,z,hu,hv,r⟩
    exact (c a b z (.inl ⟨hu,hv⟩)).reject hk ((Reading.Reads.runs k).append r.swap)
  · rintro ⟨b,a,z,hv,hu,r⟩
    exact (c a b z (.inr ⟨hu,hv⟩)).reject hk ((Reading.Reads.runs k).append r)

theorem Program.avoid_grant (hk : 6010 ≤ P.k)
    (c : OwnCuts P.k i (front P.ell b ++ v) (v.drop P.k)) :
    Avoid i (front P.ell b ++ v) (v.drop P.k) :=
  c.avoid hk

theorem Program.avoid_front (hk : 6010 ≤ P.k) (e : v = front P.k a)
    (c : OwnCuts P.k i (front P.ell b ++ v) a) :
    Avoid i (front P.ell b ++ v) (v.drop P.k) := by
  have eq : v.drop P.k = a := by simp [e,front]
  rw [eq]
  exact c.avoid hk

end G3.Packets

namespace G3.Seams
open Reading
open Orbit (Machine Config)
open PacketRows
variable {k m n i : Nat} {M : Machine m n} {input : Config m n}
  {z : Strip m n} {a b : Word}

/-- Each launch orientation is classified by complete paired rows,
or a finite failing alignment. -/
inductive Orientation (k : Nat) (M : Machine m n) (input : Config m n) (i : Nat) :
    Word → Word → Prop where
  | rows {a b : Word} {p : Prop} {z : Strip m n} :
      Started k M input z a b p → (z.atPos 0).head.mark = some i →
      Orientation k M input i a b
  | reject {a b : Word} : Checks k a b False → Orientation k M input i a b

theorem Orientation.report (hk : 6010 ≤ k) (o : Orientation k M input i a b)
    (r : Reads a b) : ∃ t old new, Event M input t i old new := by
  cases o with
  | rows h tag => exact ⟨_,_,_,_,h.finish ((h.iff hk).mp r),rfl,tag,rfl,rfl⟩
  | reject h => exact ((h.iff hk).mp r).elim

/-- Structural descriptions of the two words emerging from one
launch, allowing different remaining padding on the two paths. -/
inductive LaunchPair (k : Nat) (M : Machine m n) (input : Config m n) (i : Nat) :
    Word → Word → Prop where
  | pair {ss ts a b x y : Word} (u v : Nat) :
      Catalogue k ts x (initial k ss a) → Catalogue k ss y (initial k ts b) →
      Orientation k M input i (outA k false ss a) (preB (k-1) ++ y) →
      Orientation k M input i (outA k false ts b) (preB (k-1) ++ x) →
      LaunchPair k M input i (run u P ++ initial k ss a) (run v P ++ initial k ts b)

theorem LaunchPair.report (hk : 6010 ≤ k) (o : LaunchPair k M input i a b)
    (r : Reads a b) : ∃ t old new, Event M input t i old new := by
  cases o with
  | pair _ _ cl cr ol or' =>
    rcases launch_force Certificate.checked_true (by omega) cl cr r with h|h
    · exact ol.report hk h
    · exact or'.report hk h

theorem LaunchPair.halts (hk : 6010 ≤ k) (o : LaunchPair k M input 10 a b)
    (r : Reads a b) : ∃ t, (Orbit.run M.step input t).control.val = m :=
  (PacketRows.halt_iff M input).mp (o.report hk r)

end G3.Seams

