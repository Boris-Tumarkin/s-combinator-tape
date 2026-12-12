/-
Stage 5, part 4.  The output assertions of Theorem 1 for a Turing machine.

Theorem 1 of the paper: "... a finite-state path reading for its output.  On any finite
innermost reduct of E(w) the decoded trace is a prefix of the machine's trace on w.  On any
fair innermost evolution every finite machine prefix is eventually decoded and stays decoded.
The entire output on halting is then available.  In particular these statements hold for the
deterministic parallel ticks."

Definitions made here (this formalization's, not text of the paper):
* `TM.trace`: the machine's trace, the sequence of its transitions, each as the state and
  the scanned symbol (which fix the symbol written, the move and the next state).
* `TM.firsts`: of a sequence of crossings keep the first crossing of every transition
  (Section 1: "Issue the transition's output only on its first crossing").
* `TM.decode`: the decoded trace of a tree, the reader of Reader.lean for the crossing
  machine of the tape convention, restricted to first crossings.
-/
import STape.Reader
import STape.Theorems
namespace STape
open Tm

variable {k : Nat} {Q Qc : Type}

theorem prefix_antisymm {α : Type} {l₁ l₂ : List α} (h1 : l₁ <+: l₂) (h2 : l₂ <+: l₁) :
    l₁ = l₂ := by
  obtain ⟨a, rfl⟩ := h1
  obtain ⟨b, hb⟩ := h2
  have hl := congrArg List.length hb
  simp only [List.length_append] at hl
  have ha : a = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst ha
  simp

theorem Machine.trace_step (M : Machine k Qc) {c : Cfg k Qc} (hq : M.halts c.q = false)
    (n : Nat) : M.trace (n + 1) c = (c.q, M.readSym c) :: M.trace n (M.next c) := by
  simp [Machine.trace, hq]

namespace TM
variable (T : TM k Q)

/-- **The machine's trace**: the first `n` transitions from the configuration `c`, each as
the state and the scanned symbol.  It stops at a halting state. -/
def trace : Nat → Cfg k Q → List (Q × Fin k)
  | 0, _ => []
  | n + 1, c =>
    if T.halts c.q then [] else (c.q, (popStack T.blank c.right).1) :: trace n (T.step c)

theorem trace_step {c : Cfg k Q} (hq : T.halts c.q = false) (n : Nat) :
    T.trace (n + 1) c = (c.q, (popStack T.blank c.right).1) :: T.trace n (T.step c) := by
  simp [TM.trace, hq]

theorem trace_halted {c : Cfg k Q} (hq : T.halts c.q = true) (n : Nat) : T.trace n c = [] := by
  cases n with
  | zero => rfl
  | succ n => simp [TM.trace, hq]

/-- The traces of increasing length are initial segments of one another. -/
theorem trace_prefix : ∀ (n m : Nat) (c : Cfg k Q), n ≤ m → T.trace n c <+: T.trace m c
  | 0, _, _, _ => List.nil_prefix
  | n + 1, m, c, h => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    cases hq : T.halts c.q with
    | true => rw [T.trace_halted hq, T.trace_halted hq]; exact List.prefix_refl _
    | false =>
      obtain ⟨r, hr⟩ := trace_prefix n m (T.step c) (by omega)
      rw [T.trace_step hq, T.trace_step hq]
      exact ⟨r, by rw [List.cons_append, hr]⟩

/-- A halting computation has a last trace. -/
theorem trace_stable {c : Cfg k Q} (h : T.HaltsFrom c) :
    ∃ n0, ∀ n, n0 ≤ n → T.trace n c = T.trace n0 c := by
  induction h with
  | halt hq => exact ⟨0, fun n _ => T.trace_halted hq n⟩
  | step hq _ ih =>
    obtain ⟨n0, h0⟩ := ih
    refine ⟨n0 + 1, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [T.trace_step hq, T.trace_step hq, h0 n (by omega)]

/-- Keep the first crossing of every transition (the crossings in phase 0). -/
def firsts (l : List ((Q × Fin 3) × Fin k)) : List (Q × Fin k) :=
  l.filterMap fun e => if e.1.2.val = 0 then some (e.1.1, e.2) else none

theorem firsts_cons0 (q : Q) (s : Fin k) (l : List ((Q × Fin 3) × Fin k)) :
    firsts (((q, 0), s) :: l) = (q, s) :: firsts l := by
  simp [firsts]

theorem firsts_cons_pos (q : Q) (j : Fin 3) (hj : j.val ≠ 0) (s : Fin k)
    (l : List ((Q × Fin 3) × Fin k)) : firsts (((q, j), s) :: l) = firsts l := by
  have hj' : j ≠ 0 := fun h => hj (by rw [h]; rfl)
  simp [firsts, hj']

theorem firsts_prefix {l₁ l₂ : List ((Q × Fin 3) × Fin k)} (h : l₁ <+: l₂) :
    firsts l₁ <+: firsts l₂ := by
  obtain ⟨r, rfl⟩ := h
  exact ⟨firsts r, by simp [firsts, List.filterMap_append]⟩

/-- **The decoded trace** of a tree: the reader for the crossing machine of the tape
convention, started at the root in the state `q0`, restricted to first crossings. -/
def decode (q0 : Q) (t : Tm) : List (Q × Fin k) := firsts (T.toCrossing.read (q0, 0) t)

/-! ### The crossing machine's trace and the Turing machine's trace -/

theorem ahead_next0 (q : Q) (l r : List (Fin k)) :
    T.ahead (T.toCrossing.next ⟨(q, 0), l, r⟩) = T.step ⟨q, l, r⟩ := by
  rw [T.next_phase0, T.step_eq]
  rcases T.delta q (popStack T.blank r).1 with ⟨w, b, q'⟩
  cases b <;> rfl

theorem ahead_pos (q : Q) (j : Fin 3) (hj : j.val ≠ 0) (l r : List (Fin k)) :
    T.ahead (T.toCrossing.next ⟨(q, j), l, r⟩) = T.ahead ⟨(q, j), l, r⟩ := by
  rw [T.next_phase_pos q j hj]
  obtain ⟨j, hj3⟩ := j
  cases j with
  | zero => exact (hj rfl).elim
  | succ j => rfl

theorem ctrace_phase0 {q : Q} (hq : T.halts q = false) (m : Nat) (l r : List (Fin k)) :
    T.toCrossing.trace (m + 1) ⟨(q, 0), l, r⟩ =
      ((q, 0), (popStack T.blank r).1) ::
        T.toCrossing.trace m (T.toCrossing.next ⟨(q, 0), l, r⟩) := by
  have h1 : T.toCrossing.halts (q, (0 : Fin 3)) = false := by simp [toCrossing, hq]
  have h2 : T.toCrossing.readSym ⟨(q, (0 : Fin 3)), l, r⟩ = (popStack T.blank r).1 := by
    simp [Machine.readSym, toCrossing]
  rw [Machine.trace_step _ (c := ⟨(q, (0 : Fin 3)), l, r⟩) h1, h2]

theorem ctrace_pos (q : Q) (j : Fin 3) (hj : j.val ≠ 0) (m : Nat) (l r : List (Fin k)) :
    firsts (T.toCrossing.trace (m + 1) ⟨(q, j), l, r⟩) =
      firsts (T.toCrossing.trace m (T.toCrossing.next ⟨(q, j), l, r⟩)) := by
  have h1 : T.toCrossing.halts (q, j) = false := by simp [toCrossing, hj]
  rw [Machine.trace_step _ (c := ⟨(q, j), l, r⟩) h1, firsts_cons_pos q j hj]

/-- The first crossings of a trace of the crossing machine are a trace of the Turing
machine. -/
theorem firsts_ctrace : ∀ (m : Nat) (c : Cfg k (Q × Fin 3)),
    ∃ n, firsts (T.toCrossing.trace m c) = T.trace n (T.ahead c)
  | 0, _ => ⟨0, rfl⟩
  | m + 1, ⟨(q, j), l, r⟩ => by
    by_cases hj : j.val = 0
    · have hj' : j = 0 := Fin.ext hj
      subst hj'
      cases hq : T.halts q with
      | true =>
        refine ⟨0, ?_⟩
        rw [Machine.trace_halted _ (c := ⟨(q, (0 : Fin 3)), l, r⟩)
          (by simp [toCrossing, hq])]
        rfl
      | false =>
        obtain ⟨n, hn⟩ := firsts_ctrace m (T.toCrossing.next ⟨(q, 0), l, r⟩)
        refine ⟨n + 1, ?_⟩
        rw [T.ctrace_phase0 hq, firsts_cons0, hn, T.ahead_next0]
        exact (T.trace_step (c := ⟨q, l, r⟩) hq n).symm
    · obtain ⟨n, hn⟩ := firsts_ctrace m (T.toCrossing.next ⟨(q, j), l, r⟩)
      exact ⟨n, by rw [T.ctrace_pos q j hj, hn, T.ahead_pos q j hj]⟩

/-- Every trace of the Turing machine is the first crossings of a trace of the crossing
machine. -/
theorem trace_firsts : ∀ (n : Nat) (c : Cfg k (Q × Fin 3)),
    ∃ m, T.trace n (T.ahead c) = firsts (T.toCrossing.trace m c)
  | 0, _ => ⟨0, rfl⟩
  | n + 1, ⟨(q, ⟨j, hj⟩), l, r⟩ => by
    have h0 : ∀ (q : Q) (l r : List (Fin k)), ∃ m,
        T.trace (n + 1) ⟨q, l, r⟩ = firsts (T.toCrossing.trace m ⟨(q, 0), l, r⟩) := by
      intro q l r
      cases hq : T.halts q with
      | true => exact ⟨0, T.trace_halted (c := ⟨q, l, r⟩) hq _⟩
      | false =>
        obtain ⟨m, hm⟩ := trace_firsts n (T.toCrossing.next ⟨(q, 0), l, r⟩)
        refine ⟨m + 1, ?_⟩
        rw [T.ctrace_phase0 hq, firsts_cons0, ← hm, T.ahead_next0]
        exact T.trace_step (c := ⟨q, l, r⟩) hq n
    induction j generalizing l r with
    | zero => exact h0 q l r
    | succ j ih =>
      obtain ⟨m, hm⟩ := ih (by omega) (shiftL T.blank (l, r)).1 (shiftL T.blank (l, r)).2
      refine ⟨m + 1, ?_⟩
      rw [T.ctrace_pos q ⟨j + 1, hj⟩ (by simp), ← T.ahead_pos q ⟨j + 1, hj⟩ (by simp),
        T.next_phase_pos q ⟨j + 1, hj⟩ (by simp)]
      exact hm

/-! ### Theorem 1, output part -/

/-- **Theorem 1, output, soundness**: "On any finite innermost reduct of E(w) the decoded
trace is a prefix of the machine's trace on w."  No fairness is assumed. -/
theorem output_prefix (q0 : Q) (w : List (Fin k)) {t : Tm} (h : IRed (encode w) t) :
    ∃ n, T.decode q0 t = T.trace n ⟨q0, [], w⟩ := by
  obtain ⟨m, hm⟩ := T.toCrossing.read_prefix (q0, 0) w h
  obtain ⟨n, hn⟩ := T.firsts_ctrace m ⟨(q0, 0), [], w⟩
  exact ⟨n, by unfold decode; rw [hm]; exact hn⟩

/-- For every `n` some finite innermost reduct of `E(w)` has the first `n` transitions
decoded, and so has every further innermost reduct of it.  The machine need not halt. -/
theorem output_complete (q0 : Q) (w : List (Fin k)) (n : Nat) :
    ∃ t0, IRed (encode w) t0 ∧
      ∀ t, IRed t0 t → T.trace n ⟨q0, [], w⟩ <+: T.decode q0 t := by
  obtain ⟨m, hm⟩ := T.trace_firsts n ⟨(q0, 0), [], w⟩
  obtain ⟨t0, h0, hstay⟩ := T.toCrossing.read_complete (q0, 0) w m
  refine ⟨t0, h0, fun t ht => ?_⟩
  have e : T.trace n ⟨q0, [], w⟩ = firsts (T.toCrossing.trace m ⟨(q0, 0), [], w⟩) := hm
  rw [e]
  exact firsts_prefix (hstay t ht)

/-- **Theorem 1, output, fair schedules**: "On any fair innermost evolution every finite
machine prefix is eventually decoded and stays decoded." -/
theorem output_fair (q0 : Q) (w : List (Fin k)) (r : IRun) (h0 : r.tree 0 = encode w)
    (hf : r.Fair) (n : Nat) :
    ∃ N, ∀ m, N ≤ m → T.trace n ⟨q0, [], w⟩ <+: T.decode q0 (r.tree m) := by
  obtain ⟨t0, ht0, hstay⟩ := T.output_complete q0 w n
  obtain ⟨N, hN⟩ := r.cofinal hf (by rw [h0]; exact ht0)
  exact ⟨N, fun m hm => hstay _ (hN.trans (r.ired_le hm))⟩

/-- **Theorem 1, output, parallel ticks**: every finite machine prefix is eventually decoded
and stays decoded on the deterministic parallel ticks. -/
theorem output_ticks (q0 : Q) (w : List (Fin k)) (n : Nat) :
    ∃ N, ∀ m, N ≤ m → T.trace n ⟨q0, [], w⟩ <+: T.decode q0 (ticks m (encode w)) := by
  obtain ⟨t0, ht0, hstay⟩ := T.output_complete q0 w n
  obtain ⟨N, hN⟩ := ticks_cofinal ht0
  exact ⟨N, fun m hm => hstay _ (hN.trans (ired_ticks_le hm _))⟩

/-- On an innermost reduct on which the last trace is decoded, exactly it is decoded. -/
theorem decode_eq_full (q0 : Q) (w : List (Fin k)) {n0 : Nat}
    (hfull : ∀ n, n0 ≤ n → T.trace n ⟨q0, [], w⟩ = T.trace n0 ⟨q0, [], w⟩) {t : Tm}
    (ht : IRed (encode w) t) (hp : T.trace n0 ⟨q0, [], w⟩ <+: T.decode q0 t) :
    T.decode q0 t = T.trace n0 ⟨q0, [], w⟩ := by
  obtain ⟨n', hn'⟩ := T.output_prefix q0 w ht
  rw [hn'] at hp ⊢
  by_cases h : n0 ≤ n'
  · exact hfull n' h
  · exact prefix_antisymm (T.trace_prefix n' n0 _ (by omega)) hp

/-- **Theorem 1, output on halting**: "The entire output on halting is then available."  If
the machine halts on `w`, its trace is finite, and on every fair innermost schedule from
`E(w)` and on the parallel ticks, from some step on the decoded trace is exactly the whole
trace and the tree is in `H`. -/
theorem output_halting (q0 : Q) (w : List (Fin k)) (h : T.HaltsOn q0 w) :
    ∃ full : List (Q × Fin k), (∀ n, T.trace n ⟨q0, [], w⟩ <+: full) ∧
      (∀ r : IRun, r.tree 0 = encode w → r.Fair →
        ∃ N, ∀ m, N ≤ m → T.decode q0 (r.tree m) = full ∧ T.H q0 (r.tree m)) ∧
      (∃ N, ∀ m, N ≤ m →
        T.decode q0 (ticks m (encode w)) = full ∧ T.H q0 (ticks m (encode w))) := by
  obtain ⟨n0, hfull⟩ := T.trace_stable h
  refine ⟨T.trace n0 ⟨q0, [], w⟩, fun n => ?_, fun r h0 hf => ?_, ?_⟩
  · by_cases hn : n0 ≤ n
    · rw [hfull n hn]; exact List.prefix_refl _
    · exact T.trace_prefix n n0 _ (by omega)
  · obtain ⟨N1, h1⟩ := T.output_fair q0 w r h0 hf n0
    obtain ⟨N2, h2⟩ := T.theorem1_fair q0 w r h0 hf h
    refine ⟨N1 + N2, fun m hm => ⟨?_, h2 m (by omega)⟩⟩
    have hred : IRed (encode w) (r.tree m) := by
      have := r.ired_le (Nat.zero_le m)
      rwa [h0] at this
    exact T.decode_eq_full q0 w hfull hred (h1 m (by omega))
  · obtain ⟨N1, h1⟩ := T.output_ticks q0 w n0
    obtain ⟨N2, h2⟩ := T.theorem1_ticks_stay q0 w h
    exact ⟨N1 + N2, fun m hm =>
      ⟨T.decode_eq_full q0 w hfull (ired_ticks m _) (h1 m (by omega)), h2 m (by omega)⟩⟩

/-- **Theorem 1, output part, in one statement.**  For every input word `w`:
(1) on every finite innermost reduct of `E(w)` the decoded trace is an initial segment of
the machine's trace; (2) on every fair innermost schedule from `E(w)` every finite initial
segment of the machine's trace is decoded from some step on; (3) the same for the parallel
ticks; (4) if the machine halts, its whole trace is decoded from some step on, on every fair
innermost schedule and on the parallel ticks. -/
theorem theorem1_output (q0 : Q) (w : List (Fin k)) :
    (∀ t, IRed (encode w) t → ∃ n, T.decode q0 t = T.trace n ⟨q0, [], w⟩) ∧
    (∀ r : IRun, r.tree 0 = encode w → r.Fair → ∀ n,
      ∃ N, ∀ m, N ≤ m → T.trace n ⟨q0, [], w⟩ <+: T.decode q0 (r.tree m)) ∧
    (∀ n, ∃ N, ∀ m, N ≤ m → T.trace n ⟨q0, [], w⟩ <+: T.decode q0 (ticks m (encode w))) ∧
    (T.HaltsOn q0 w →
      ∃ full : List (Q × Fin k), (∀ n, T.trace n ⟨q0, [], w⟩ <+: full) ∧
        (∀ r : IRun, r.tree 0 = encode w → r.Fair →
          ∃ N, ∀ m, N ≤ m → T.decode q0 (r.tree m) = full ∧ T.H q0 (r.tree m)) ∧
        (∃ N, ∀ m, N ≤ m →
          T.decode q0 (ticks m (encode w)) = full ∧ T.H q0 (ticks m (encode w)))) :=
  ⟨fun _ ht => T.output_prefix q0 w ht, fun r h0 hf n => T.output_fair q0 w r h0 hf n,
    fun n => T.output_ticks q0 w n, fun h => T.output_halting q0 w h⟩

theorem map_prefix {α β : Type} (f : α → β) {l₁ l₂ : List α} (h : l₁ <+: l₂) :
    l₁.map f <+: l₂.map f := by
  obtain ⟨r, rfl⟩ := h
  exact ⟨r.map f, by simp⟩

/-- **Output on transitions.**  If the transition taken in the state `q` on the scanned
symbol `s` issues the output `out (q, s)`, the decoded output of a tree is the image of its
decoded trace and the machine's output is the image of its trace; the statements of
`theorem1_output` carry over. -/
theorem theorem1_output_map {β : Type} (out : Q × Fin k → β) (q0 : Q) (w : List (Fin k)) :
    (∀ t, IRed (encode w) t →
      ∃ n, (T.decode q0 t).map out = (T.trace n ⟨q0, [], w⟩).map out) ∧
    (∀ r : IRun, r.tree 0 = encode w → r.Fair → ∀ n, ∃ N, ∀ m, N ≤ m →
      (T.trace n ⟨q0, [], w⟩).map out <+: (T.decode q0 (r.tree m)).map out) ∧
    (∀ n, ∃ N, ∀ m, N ≤ m →
      (T.trace n ⟨q0, [], w⟩).map out <+: (T.decode q0 (ticks m (encode w))).map out) := by
  refine ⟨fun t ht => ?_, fun r h0 hf n => ?_, fun n => ?_⟩
  · obtain ⟨n, hn⟩ := T.output_prefix q0 w ht
    exact ⟨n, by rw [hn]⟩
  · obtain ⟨N, hN⟩ := T.output_fair q0 w r h0 hf n
    exact ⟨N, fun m hm => map_prefix out (hN m hm)⟩
  · obtain ⟨N, hN⟩ := T.output_ticks q0 w n
    exact ⟨N, fun m hm => map_prefix out (hN m hm)⟩

end TM
end STape
