import G3.TapeSource
import G3.WithOutput
import G3.DecoderBound

/-!
# Computation of the exact input-output graph of two-way tape machines

The observation is the same for all programs of given finite dimensions.
It does not receive the transition table, the initial configuration, its
width, a candidate history, a target running time or a validity witness.
-/
namespace G3.TapeSource
open STape STape.Tm
open Encoding (answer pattern)
open Orbit (run)

variable {m n : Nat} {T : Machine m n} {x y : Config m n} {t : Tm}

def start (T : Machine m n) (x : Config m n) : Tm :=
  Encoding.seed (compile T) (encode x)

/-- A total function of a finite pure S tree with fixed size parameters. -/
def readout (m n : Nat) (t : Tm) : Option (Config m n) :=
  (answer (states m n) (n+1) t).map (decode m n)

def Computes (T : Machine m n) (x y : Config m n) : Prop :=
  ∃ s, run (step T) x s = y ∧ y.control.val = m

theorem stack_graph (T : Machine m n) (x y : Config m n) :
    Computes T x y ↔ ∃ q, Encoding.Result (compile T) (encode x) q ∧ decode m n q = y := by
  constructor
  · rintro ⟨s,rfl,e⟩
    exact ⟨_,⟨clock T x s,simulate T x s,(halt_code _).mpr e⟩,decode_encode _⟩
  · rintro ⟨_,⟨s,rfl,e⟩,rfl⟩
    obtain ⟨stop,_,eq⟩ := terminal T x e
    exact ⟨s,eq.symm,by rw [eq]; exact stop⟩

/-- Both directions at every individual reachable tree. -/
theorem readout_at (r : IRed (start T x) t) :
    readout m n t = some y ↔ pattern t ∧ Computes T x y := by
  rw [readout,Option.map_eq_some_iff,stack_graph]
  constructor
  · rintro ⟨q,h,e⟩
    obtain ⟨hit,res⟩ := (Encoding.answer_at r).mp h
    exact ⟨hit,q,res,e⟩
  · rintro ⟨hit,q,res,e⟩
    exact ⟨q,(Encoding.answer_at r).mpr ⟨hit,res⟩,e⟩

theorem readout_total_at_hit (r : IRed (start T x) t) (h : pattern t) :
    ∃ y, readout m n t = some y ∧ Computes T x y := by
  obtain ⟨q,_,res⟩ := Encoding.answer_on_hit r h
  have g := (stack_graph T x (decode m n q)).mpr ⟨q,res,rfl⟩
  exact ⟨_,(readout_at r).mpr ⟨h,g⟩,g⟩

theorem computes_ticks (T : Machine m n) (x y : Config m n) :
    Computes T x y ↔ ∃ k, readout m n (ticks k (start T x)) = some y := by
  constructor
  · intro ok
    obtain ⟨q,res,e⟩ := (stack_graph T x y).mp ok
    obtain ⟨k,h⟩ := (Encoding.answer_ticks _ _ _).mp res
    exact ⟨k,Option.map_eq_some_iff.mpr ⟨q,h,e⟩⟩
  · rintro ⟨k,e⟩
    exact ((readout_at (T := T) (x := x) (ired_ticks k _)).mp e).2

theorem computes_fair (T : Machine m n) (x y : Config m n)
    (r : IRun) (h : r.tree 0 = start T x) (f : r.Fair) :
    Computes T x y ↔ ∃ k, readout m n (r.tree k) = some y := by
  constructor
  · intro ok
    obtain ⟨q,res,e⟩ := (stack_graph T x y).mp ok
    obtain ⟨k,v⟩ := (Encoding.answer_fair _ _ _ r h f).mp res
    exact ⟨k,Option.map_eq_some_iff.mpr ⟨q,v,e⟩⟩
  · rintro ⟨k,e⟩
    have path : IRed (start T x) (r.tree k) := by
      rw [← h]
      exact r.ired_le (Nat.zero_le _)
    exact ((readout_at path).mp e).2

theorem computes_individual (T : Machine m n) (x y : Config m n) :
    Computes T x y ↔ ∃ t, IRed (start T x) t ∧ readout m n t = some y := by
  constructor
  · intro ok
    obtain ⟨k,h⟩ := (computes_ticks T x y).mp ok
    exact ⟨_,ired_ticks _ _,h⟩
  · rintro ⟨t,r,e⟩
    exact ((readout_at r).mp e).2

theorem initial_redex (T : Machine m n) (x : Config m n) :
    ∀ p u, Encoding.StepAt p (start T x) u ↔
      p = [] ∧ u = Encoding.firstTick (compile T) (encode x) :=
  (Encoding.fixed_pattern (compile T) (encode x)).1

theorem input_linear (T : Machine m n) (w : List (Symbol n)) :
    (start T (input m w)).size + 1 ≤ 2 * (SizeBound.intercept (compile T) +
      w.length * SizeBound.slope (compile T)) := by
  have e := SizeBound.seed_nodes (compile T) (encode (input m w))
  rw [SizeBound.inputLength,input_size] at e
  exact e

/-- A separate observation for instruction boundaries. The width is
    needed for the timestamp only. -/
def snapshot (m n d : Nat) (u : Tm) : Option (Nat × Config m n) :=
  (Encoding.decodeHole (states m n) (n+1) d u).map
    (fun p => (p.1,decode m n p.2.2.1))

/-- Even for a nonterminating run, each original tape configuration can
    be read at an event. Order of discovery need not be chronological. -/
theorem every_configuration (T : Machine m n) (x : Config m n) (s : Nat) :
    ∃ i u w, snapshot m n (Vertical.width (encode x)) u =
        some (clock T x s,run (step T) x s) ∧
      (∃ k, Inside (event i u w) (ticks k (start T x))) ∧
      (∀ r : IRun, r.tree 0 = start T x → r.Fair →
        ∃ k, Inside (event i u w) (r.tree k)) := by
  obtain ⟨u,w,e,_,tick,fair⟩ :=
    Encoding.decode_every_time (compile T) (encode x) (clock T x s)
  refine ⟨_,u,w,?_,tick,fair⟩
  rw [snapshot,e,Option.map_some]
  simp only [simulate,decode_encode]

/-- Fixed pure S evaluation computes the partial function of each
    deterministic tape program. A hit has the same meaning on every
    finite innermost history, including prefixes of unfair runs. -/
theorem emulation (T : Machine m n) (x : Config m n) :
    (∀ t, IRed (start T x) t →
      (pattern t ↔ ∃ y, readout m n t = some y) ∧
      (∀ y, readout m n t = some y → Computes T x y)) ∧
    (∀ y, Computes T x y ↔ ∃ k, readout m n (ticks k (start T x)) = some y) ∧
    (∀ r : IRun, r.tree 0 = start T x → r.Fair →
      ∀ y, Computes T x y ↔ ∃ k, readout m n (r.tree k) = some y) := by
  refine ⟨?_,computes_ticks T x,fun r h f y => computes_fair T x y r h f⟩
  intro t r
  refine ⟨⟨?_,?_⟩,fun _ e => ((readout_at r).mp e).2⟩
  · intro h
    obtain ⟨y,e,_⟩ := readout_total_at_hit r h
    exact ⟨y,e⟩
  · rintro ⟨_,e⟩
    exact ((readout_at r).mp e).1

end G3.TapeSource
