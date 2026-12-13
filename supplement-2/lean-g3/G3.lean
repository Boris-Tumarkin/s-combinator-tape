import G3.Origin
import G3.Initial
import G3.Connect
import G3.Detector
import G3.Orbit
import G3.SeedReading
import G3.SeedFacts
import G3.Propose
import G3.Redex
import G3.RouteStart
import G3.LaunchCatalog
import G3.Payload
import G3.Halting
import G3.Emulation

/- Main results in G3.Emulation and G3.Halting. Additional facts on the operand trees. -/
namespace G3.Supply
open STape STape.Tm

/-- Every actual matching subtree has an earlier or current history point
    at which the terminal F(B) is applied to the very same bracket.
    Sign.plus (some 9) is excluded since 9 is reserved for B. -/
theorem event_origin {d i : Nat} {ys : List Word} {A E : Word} {x t w : Tm}
    (hy : ∀ Y ∈ ys, Sign.plus (some 9) ∉ Y)
    (ha : Sign.plus (some 9) ∉ A) (he : Sign.plus (some 9) ∉ E)
    (h : IRed (start d ys A E) x) (hit : Inside (event i t w) x) :
    ∃ u, IRed (start d ys A E) u ∧ IRed u x ∧ Inside (neg B ⬝ br w) u := by
  obtain ⟨guarded,init⟩ := initial_syntax d hy ha he
  have s := Safe.apply nG (nBase d (nMenu d ys A) (E ++ [Sign.minus])) (Nat.le_refl _)
  exact Origin.from_event (initial_size d ys A E) s guarded init h hit

/-- The generator realizes each accepted finite proposal as a literal,
    executable pattern hit, for parallel ticks and every fair schedule. -/
theorem proposal_detector {d i : Nat} {ys : List Word} {A E : Word}
    (hd : 0 < d) (ha : A ≠ []) (p : Proposal i ys A E) :
    (∃ n, detects i (ticks n (start d ys A E)) = true) ∧
    (∀ r : IRun, r.tree 0 = start d ys A E → r.Fair →
      ∃ n, detects i (r.tree n) = true) := by
  simp only [detects_spec]
  exact ⟨proposal_ticks hd ha p, proposal_fair hd ha p⟩

end G3.Supply
