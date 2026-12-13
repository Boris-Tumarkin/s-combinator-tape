import G3.LaunchRead
import G3.RouteStart
import G3.Redex

/-!
# A fixed two-hole subtree for halting in pure S

All variables below are quantified. There are no conditions on the
generated spelling, the selected variable packets, or the sign reading.
The witness tree is the same for every tag.
-/
namespace G3.Encoding
open Supply PacketRows Parse RowWord
open Orbit (Machine Config)
open STape STape.Tm
variable {m n i : Nat} {M : Machine m n} {x : Config m n} {v : Word}

/-- A reading of one full proposed spelling determines an actual
    event. No horizontal joins beyond packet membership are needed. -/
theorem reading_sound (hv : (program M x i).Tail v)
    (h : Accepts i ((program M x i).launch ++ v)) : RowsToMark M x i := by
  obtain ⟨s,r⟩ := launch_read hv h
  obtain ⟨xs,valid,rfl⟩ := tail_stream hv
  apply start_rows (s := s) valid
  rw [dView,initial_body]
  exact r

def Halts (M : Machine m n) (x : Config m n) : Prop :=
  ∃ s, (Orbit.run M.step x s).control.val = m

theorem sign_halting (M : Machine m n) (x : Config m n) :
    (∃ v, (program M x 10).Tail v ∧ Accepts 10 ((program M x 10).launch ++ v)) ↔
      Halts M x := by
  constructor
  · rintro ⟨_,hv,h⟩
    exact (reading_sound hv h).halts
  · intro h
    exact Packets.Program.proposal_iff.mp (halt_proposal h)

/-- Exact set of observed tags. This assertion does not identify the
    two subtrees at the holes with a decoded configuration. -/
theorem tag_iff (M : Machine m n) (x : Config m n) (i : Nat) :
    (∃ t, IRed (seed M x) t ∧ Raw i t) ↔
    ∃ s, i = Machine.tag (Orbit.run M.step x s).control (M.top (Orbit.run M.step x s)) := by
  constructor
  · intro h
    obtain ⟨_,hv,a⟩ := (seed_iff M x i).mp h
    exact (reading_sound hv a).observed
  · rintro ⟨s,e⟩
    exact occurs ((printed_iff (M := M) (x := x) (s := s)).mpr ⟨rfl,rfl,e⟩)

theorem individual (M : Machine m n) (x : Config m n) :
    Halts M x ↔ ∃ t, IRed (seed M x) t ∧ Raw 10 t :=
  ((seed_iff M x 10).trans (sign_halting M x)).symm

theorem parallel (M : Machine m n) (x : Config m n) :
    Halts M x ↔ ∃ s, detects 10 (ticks s (seed M x)) = true :=
  ((tick_iff M x 10).trans (sign_halting M x)).symm

theorem every_fair (M : Machine m n) (x : Config m n) :
    Halts M x ↔ ∀ r : IRun, r.tree 0 = seed M x → r.Fair →
      ∃ s, detects 10 (r.tree s) = true :=
  ((fair_iff M x 10).trans (sign_halting M x)).symm

/-- The fixed pattern written without any detector abbreviations.
    Each of the two holes ranges over every finite pure S tree. -/
def pattern (t : Tm) : Prop := ∃ u w : Tm,
  Inside ((S ⬝ (S ⬝ tag 10) ⬝ (S ⬝ u)) ⬝ (S ⬝ B ⬝ (S ⬝ w))) t

theorem pattern_exact (t : Tm) : detects 10 t = true ↔ pattern t :=
  detects_spec

/-- The four clauses of the main theorem and the unique initial redex.
    No additional decidability, finiteness certificate or fairness
    existence assumption appears in the statement. -/
theorem fixed_pattern (M : Machine m n) (x : Config m n) :
    (∀ p u, StepAt p (seed M x) u ↔ p = [] ∧ u = firstTick M x) ∧
    (Halts M x ↔ ∃ t, IRed (seed M x) t ∧ pattern t) ∧
    (Halts M x ↔ ∀ r : IRun, r.tree 0 = seed M x → r.Fair →
      ∃ s, pattern (r.tree s)) ∧
    (Halts M x ↔ ∃ s, pattern (ticks s (seed M x))) := by
  refine ⟨fun _ _ => seed_redex_iff,individual M x,?_,?_⟩
  · simpa only [pattern_exact] using every_fair M x
  · simpa only [pattern_exact] using parallel M x

end G3.Encoding
