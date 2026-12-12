/-
Stage 4, part 4.  Theorems 1 and 2 of the paper, for a deterministic Turing machine `T` with
finitely many states over the alphabet `{0,…,k-1}`, started in the state `q0` with the head
on the first symbol of the input word.

What is proved here (see README.md for the exact list of differences from the paper):

* `encode_leaves_le`: the encoding `E` has linear size; it depends only on the alphabet.
* `TM.H_regular`, `TM.Hplus_regular`: both detectors are regular tree languages.
* Theorem 1, halting part: `TM.theorem1_sound` (no false positive on any finite innermost
  reduct, fair or not), `TM.theorem1_fair` (on every fair innermost schedule a halting
  computation is eventually detected and stays detected), `TM.theorem1_ticks`,
  `TM.theorem1_ticks_stay` (the same for the parallel ticks), and the summary
  `TM.theorem1_halting`.
* Theorem 2: `TM.theorem2` and the summary `TM.theorem2_statement`.

Not formalized: the output reading of Theorem 1 and the statement that the decoded trace of
transitions is a prefix of the machine's trace (only its consequence for the halt test is
proved), and the recursively-enumerable-completeness corollaries for a universal machine.
-/
import STape.TM
import STape.Fair
import STape.Regular
import STape.Complete
namespace STape
open Tm

variable {k : Nat} {Q : Type}

/-! ### The encoding has linear size -/

theorem tagI_leaves (i : Nat) : (tagI i).leaves = 11 + 2 * i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [tagI, Tm.leaves, ih]; omega

theorem encodeEnv_leaves_le (w : List (Fin k)) :
    (encodeEnv w).tm.leaves ≤
      (P (6 * k)).leaves + w.length * ((P (6 * k)).leaves + 12 * k + 17) := by
  induction w with
  | nil => simp [encodeEnv, Env.tm]
  | cons s w ih =>
    have h := Tag.idx_lt (⟨s, .R, .E⟩ : Tag k)
    simp only [encodeEnv, Env.tm, wrapD, cellM, Tm.leaves, tagI_leaves, List.length_cons,
      Nat.add_mul, Nat.one_mul]
    omega

/-- **Linear size of the encoding**: `|E(w)| ≤ 2|P| + |w|·(|P| + 12k + 17)` leaves, where `P`
depends only on the alphabet size `k`. -/
theorem encode_leaves_le (w : List (Fin k)) :
    (encode w).leaves ≤
      2 * (P (6 * k)).leaves + w.length * ((P (6 * k)).leaves + 12 * k + 17) := by
  have h := encodeEnv_leaves_le w
  have e : (encode w).leaves = (P (6 * k)).leaves + (encodeEnv w).tm.leaves := rfl
  omega

/-- The start term `E(w) = P·X` fails (Lemma 1): it never returns under innermost reduction. -/
theorem encode_fails (w : List (Fin k)) : Fails (encode w) :=
  lemma1_sealed (P_normal _) (encodeEnv w).tm_normal (P_sealed _) (encodeEnv w).tm_inQ

/-- Every finite innermost reduct of `E(w)` has a further innermost step, so every innermost
schedule from `E(w)` is infinite. -/
theorem encode_reduct_steps {w : List (Fin k)} {t : Tm} (h : IRed (encode w) t) :
    ∃ u, IStep t u :=
  exists_istep_of_not_normal t ((encode_fails w).ired h).not_normal

namespace TM
variable (T : TM k Q)

/-- The plain detector `H` of the machine `T` started in the state `q0`. -/
def H (q0 : Q) (t : Tm) : Prop := T.toCrossing.accepts .plain (q0, 0) t = true

/-- The guarded detector `H⁺` of the machine `T` started in the state `q0`. -/
def Hplus (q0 : Q) (t : Tm) : Prop := T.toCrossing.accepts .guarded (q0, 0) t = true

/-- The crossing controls of a machine with the states `states`. -/
def crossingStates (states : List Q) : List (Q × Fin 3) :=
  states.flatMap fun q => [(q, 0), (q, 1), (q, 2)]

theorem mem_crossingStates {states : List Q} (hall : ∀ q, q ∈ states) (c : Q × Fin 3) :
    c ∈ crossingStates states := by
  obtain ⟨q, j, hj⟩ := c
  refine List.mem_flatMap.mpr ⟨q, hall q, ?_⟩
  have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases this with rfl | rfl | rfl
  · exact .head _
  · exact .tail _ (.head _)
  · exact .tail _ (.tail _ (.head _))

/-- `H` is a regular tree language. -/
theorem H_regular {states : List Q} (hall : ∀ q, q ∈ states) (q0 : Q) : Regular (T.H q0) :=
  T.toCrossing.accepts_regular (mem_crossingStates hall) .plain (q0, 0)

/-- `H⁺` is a regular tree language. -/
theorem Hplus_regular {states : List Q} (hall : ∀ q, q ∈ states) (q0 : Q) :
    Regular (T.Hplus q0) :=
  T.toCrossing.accepts_regular (mem_crossingStates hall) .guarded (q0, 0)

/-! ### Theorem 1 (halting part) -/

/-- **Theorem 1, soundness.**  If any finite innermost reduct of `E(w)` is in `H`, the
machine halts on `w`.  No fairness is assumed: "false positives are impossible even on unfair
innermost prefixes". -/
theorem theorem1_sound (q0 : Q) (w : List (Fin k)) {t : Tm} (ht : IRed (encode w) t)
    (h : T.H q0 t) : T.HaltsOn q0 w :=
  (T.halts_iff q0 w).mpr (sound_plain T.toCrossing (q0, 0) w ht h)

/-- A halting computation has a certified innermost reduct all of whose further innermost
reducts are in `H`. -/
theorem theorem1_witness (q0 : Q) (w : List (Fin k)) (h : T.HaltsOn q0 w) :
    ∃ t, IRed (encode w) t ∧ ∀ t', IRed t t' → T.H q0 t' :=
  complete_permanent T.toCrossing (q0, 0) w ((T.halts_iff q0 w).mp h)

/-- **Theorem 1, fair schedules.**  On every fair sequential innermost schedule from `E(w)`,
if the machine halts on `w` then from some step on every tree is in `H`. -/
theorem theorem1_fair (q0 : Q) (w : List (Fin k)) (r : IRun) (h0 : r.tree 0 = encode w)
    (hf : r.Fair) (h : T.HaltsOn q0 w) : ∃ n, ∀ m, n ≤ m → T.H q0 (r.tree m) := by
  obtain ⟨t, ht, hperm⟩ := T.theorem1_witness q0 w h
  obtain ⟨n, hn⟩ := r.cofinal hf (by rw [h0]; exact ht)
  exact ⟨n, fun m hm => hperm _ (hn.trans (r.ired_le hm))⟩

/-- On a fair innermost schedule from `E(w)`: the machine halts on `w` exactly if some tree
of the schedule is in `H`. -/
theorem theorem1_fair_iff (q0 : Q) (w : List (Fin k)) (r : IRun) (h0 : r.tree 0 = encode w)
    (hf : r.Fair) : T.HaltsOn q0 w ↔ ∃ n, T.H q0 (r.tree n) := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := T.theorem1_fair q0 w r h0 hf h
    exact ⟨n, hn n (Nat.le_refl n)⟩
  · rintro ⟨n, hn⟩
    have h1 : IRed (encode w) (r.tree n) := by
      have := r.ired_le (Nat.zero_le n)
      rwa [h0] at this
    exact T.theorem1_sound q0 w h1 hn

/-- **Theorem 1 for the parallel ticks** (the abstract's statement): the machine halts on `w`
exactly if some parallel-innermost iterate of `E(w)` belongs to `H`. -/
theorem theorem1_ticks (q0 : Q) (w : List (Fin k)) :
    T.HaltsOn q0 w ↔ ∃ n, T.H q0 (ticks n (encode w)) := by
  constructor
  · intro h
    obtain ⟨t, ht, hperm⟩ := T.theorem1_witness q0 w h
    obtain ⟨n, hn⟩ := ticks_cofinal ht
    exact ⟨n, hperm _ hn⟩
  · rintro ⟨n, hn⟩
    exact T.theorem1_sound q0 w (ired_ticks n _) hn

/-- Under the parallel ticks a halting computation stays detected. -/
theorem theorem1_ticks_stay (q0 : Q) (w : List (Fin k)) (h : T.HaltsOn q0 w) :
    ∃ n, ∀ m, n ≤ m → T.H q0 (ticks m (encode w)) := by
  obtain ⟨t, ht, hperm⟩ := T.theorem1_witness q0 w h
  obtain ⟨n, hn⟩ := ticks_cofinal ht
  exact ⟨n, fun m hm => hperm _ (hn.trans (ired_ticks_le hm _))⟩

/-- **Theorem 1, halting part, in one statement.**  For a Turing machine with finitely many
states there is a regular tree language `H` such that, for every input word `w`:
no finite innermost reduct of `E(w)` is in `H` unless the machine halts on `w`; and if it
halts, then every fair innermost schedule from `E(w)`, and the sequence of parallel ticks,
is in `H` from some step on. -/
theorem theorem1_halting {states : List Q} (hall : ∀ q, q ∈ states) (q0 : Q) :
    ∃ H : Tm → Prop, Regular H ∧
      (∀ (w : List (Fin k)) (t : Tm), IRed (encode w) t → H t → T.HaltsOn q0 w) ∧
      (∀ (w : List (Fin k)) (r : IRun), r.tree 0 = encode w → r.Fair → T.HaltsOn q0 w →
        ∃ n, ∀ m, n ≤ m → H (r.tree m)) ∧
      (∀ (w : List (Fin k)), T.HaltsOn q0 w → ∃ n, ∀ m, n ≤ m → H (ticks m (encode w))) :=
  ⟨T.H q0, T.H_regular hall q0, fun w _ ht h => T.theorem1_sound q0 w ht h,
    fun w r h0 hf h => T.theorem1_fair q0 w r h0 hf h, fun w h => T.theorem1_ticks_stay q0 w h⟩

/-! ### Theorem 2 -/

/-- **Theorem 2.**  The machine halts on `w` iff `E(w) →* t` for some `t` in `H⁺`, where `→`
permits the S rule at any address with arbitrary operands. -/
theorem theorem2 (q0 : Q) (w : List (Fin k)) :
    T.HaltsOn q0 w ↔ ∃ t, Red (encode w) t ∧ T.Hplus q0 t := by
  constructor
  · intro h
    obtain ⟨t, ht, ha⟩ := complete T.toCrossing .guarded (q0, 0) w ((T.halts_iff q0 w).mp h)
    exact ⟨t, ht.red, ha⟩
  · rintro ⟨t, ht, ha⟩
    exact (T.halts_iff q0 w).mpr (sound_guarded T.toCrossing (q0, 0) w ht ha)

/-- **Theorem 2 as stated in the paper.**  For each deterministic machine (with finitely many
states) there is a regular language `H⁺` of raw trees such that the machine halts on `w` iff
`E(w) →* t` for some `t` in `H⁺`. -/
theorem theorem2_statement {states : List Q} (hall : ∀ q, q ∈ states) (q0 : Q) :
    ∃ Hp : Tm → Prop, Regular Hp ∧
      ∀ w : List (Fin k), T.HaltsOn q0 w ↔ ∃ t, Red (encode w) t ∧ Hp t :=
  ⟨T.Hplus q0, T.Hplus_regular hall q0, fun w => T.theorem2 q0 w⟩

end TM
end STape
