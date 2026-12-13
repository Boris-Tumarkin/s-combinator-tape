import G3.Live
import G3.Catalog

/-!
# Review item 12. Which full payments can cross a boundary?

There really is a two-reader success from a marked block and a stray
terminal surplus. The all-branch proof must retain a common source.
The cases below are the only constructors used by Program.restore.
-/
namespace G3.Packets.Program
open Supply Exclude Menu Lineage

/-- Independent starts give a spurious hit, for every run size and mark.
    The left word is a marked block and the right is the last grant
    of a terminal packet. Neither continuation is tested afterwards. -/
theorem mixed_start (k L i : Nat) (tail : Word) :
    AcceptsFrom i
      (front k (padded L [.minus,.plus none,.plus (some i)] ++ tail))
      (padded k (front L [.plus none,.minus,.minus])) := by
  refine ⟨front k (padded L [.minus,.plus none]),
    padded k (front L [.plus none,.minus]),tail,?_,?_,?_⟩
  · simp [front,padded]
  · simp [front,padded]
  · simp only [front,padded,List.map_append,List.map_replicate]
    exact (Reading.Reads.runs k).append
      ((Reading.Reads.runs L).swap.append (.pair false (.pair true .nil)))

private theorem run_weights (k : Nat) :
    Reading.wt (Reading.run k false) = -(k : Int) ∧
    Reading.wt (Reading.run k true) = (k : Int) := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    simp only [Reading.run,List.replicate_succ,Reading.wt_N,Reading.wt_P] at *
    constructor <;> omega

/-- A reading up to the exact header mark and the dummy's last
    minus needs at least as many positives as initial negatives.
    In particular k against k-1 and k+1 against k both fail. -/
theorem mixed_price {k L j : Nat}
    (h : Reading.Reads
      ((front k (padded L [.minus,.plus none])).map bit)
      ((padded j (front L [.plus none,.minus])).map bit)) : k ≤ j := by
  have a := h.nonneg
  simp only [front,padded,List.map_append,List.map_replicate,bit,List.map_cons,List.map_nil,
    Reading.wt_append,Reading.wt_P,Reading.wt_N,Reading.wt_nil] at a
  have h₁ := run_weights k
  have h₂ := run_weights L
  have h₃ := run_weights j
  unfold Reading.run at h₁ h₂ h₃
  omega

variable {P : Program} {i : Nat} {w v b : Word} {p z x : Data}

/-- p labels the paying cursor. z labels the cursor just leaving its
    word. A private return necessarily has p = z. In a live return
    p and z can differ, but the two predecessors must be Together. -/
inductive ExitPair (P : Program) (i : Nat) : Data → Data → Word → Prop
  | launch {z : Data} {v : Word} : Lineage.Return P.launch v → ExitPair P i z z v
  | writer {z : Data} {v u : Word} : u ∈ P.ys →
      Lineage.Return (Lineage.writer P.d (front P.k u)) v → ExitPair P i z z v
  | live {I : Point → Prop} {l n : Point} {tag : Option Nat} :
      P.Group i I → Together I (l.pre [.plus tag]) (n.pre [.minus]) →
      n.word = [] → ExitPair P i l.label n.label l.word

/-- No assumption of safety for arbitrary pairs of eligible fields. -/
theorem ExitPair.avoid (source : P.ExitPair i p z v) (s : P.saved z) (c : P.Catalog i) :
    Avoid i (v ++ P.future p) (P.future z) := by
  cases source with
  | launch r => exact ret_avoid r _ (c.launch _ (P.future_tail _ (noStop s)))
  | writer mem r => exact ret_avoid r _ (c.header _ mem _ (P.future_tail _ (noStop s)))
  | live g pair hy =>
    have h := g.avoid pair.opposite
    simpa [Cursor.full,hy] using h

/-- A full payment has a forced endpoint. The actual stored wrapper
    fixes the residual Data. One spelling chosen for that Data is used
    consistently, including on repeated visits to the same input. -/
theorem ExitPair.cross (source : P.ExitPair i p z (padded P.k (front P.ell b)))
    (s : P.saved z) (c : P.Catalog i) (direct : P.Direct z x) (body : P.world.body x) :
    ∃ y u, P.Body P.saved y u ∧ x = spell u y ∧
      P.future z = front P.k u ++ P.future y ∧
      (∀ x', P.Direct z x' → x' = x) ∧
      Avoid i (front P.ell b ++ P.future p) (u ++ P.future y) := by
  obtain ⟨y,u,hu,rep,eq⟩ := follow direct body
  refine ⟨y,u,hu,rep,eq,fun _ d => d.unique direct,?_⟩
  have pair := source.avoid s c
  rw [eq] at pair
  apply Avoid.pay P.k
  simpa [front,padded] using pair

/-- A full payment on the current cursor can only be the remainder
    of one exact maximal run. This is a position statement on w, not
    just a bound on the number of remaining positives. -/
theorem full_run (f : P.Fit p w) (r : AfterRun P.a w v) :
    ∃ j b, j ≤ P.k ∧ v = padded j (front P.ell b) ∧ P.Grant P.saved p b ∧
      (j = P.k → ∃ before, w = before ++ padded (P.a+P.k) (front P.ell b)
                           ∧ Stops before.reverse) := by
  obtain ⟨j,t,hj,e,⟨b,g,rfl⟩,maximal⟩ := r.grant f.long
  exact ⟨j,b,hj,e,g,maximal⟩

end G3.Packets.Program
