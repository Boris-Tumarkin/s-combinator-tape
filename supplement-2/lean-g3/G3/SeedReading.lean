import G3.Closing
import G3.SeamsOwn

namespace G3.Encoding
open Supply Lineage
open Packets (Program front)
open Vertical (roleA)
open Orbit (Machine Config)
open PacketRows (Token Packet launch firstD palette)
variable {m n i : Nat} {M : Machine m n} {x : Config m n} {v w : Word}

theorem localChecks (M : Machine m n) (x : Config m n) (i : Nat) :
    (program M x i).LocalChecks i (fixedWords M x) := by
  have localize : ∀ p, GrantsLocal M p := fun _ _ _ e => grant_local e
  refine ⟨wordShape M x i,terminal_miss m n i,fixed_eq M x i,fun _ h => fixed_pieces h,
    fun _ a _ h => variable_own_bare a h,?_⟩
  intro v hv
  apply fixed_inside (fun p _ => localize p) hv
  apply fixed_last hv (localize _)
  intro f
  apply avoid_q_last hv _ _ f _ _ (last_header M x)
  · exact (Token.pos_last _).mpr (last_shape M x)
  · rw [Token.B,Token.datum_kind]
    change roleA .I 0 = true
    decide

open STape STape.Tm

/-- No hypotheses about the emitted code, error branches or possible
    readings. The generated S term has no dependence on the tag. -/
theorem seed_iff (M : Machine m n) (x : Config m n) (i : Nat) :
    (∃ t, IRed (seed M x) t ∧ Raw i t) ↔
    ∃ v, (program M x i).Tail v ∧ Accepts i ((program M x i).launch ++ v) :=
  (localChecks M x i).checks.iff.trans Program.proposal_iff

theorem tick_iff (M : Machine m n) (x : Config m n) (i : Nat) :
    (∃ s, detects i (ticks s (seed M x)) = true) ↔
    ∃ v, (program M x i).Tail v ∧ Accepts i ((program M x i).launch ++ v) :=
  (localChecks M x i).checks.ticks.trans Program.proposal_iff

theorem fair_iff (M : Machine m n) (x : Config m n) (i : Nat) :
    (∀ r : IRun, r.tree 0 = seed M x → r.Fair → ∃ s, detects i (r.tree s) = true) ↔
    ∃ v, (program M x i).Tail v ∧ Accepts i ((program M x i).launch ++ v) :=
  (localChecks M x i).checks.fair.trans Program.proposal_iff

end G3.Encoding
