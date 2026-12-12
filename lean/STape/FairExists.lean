/-
Stage 4, part 5.  Fair sequential innermost schedules exist.

From every term all of whose innermost reducts have an innermost step (in particular from
`E(w)`) there is a fair sequential innermost schedule, so the fairness hypothesis of
Theorem 1 is satisfiable.

Schedule: step `n` tries the address `target n`, where `target` runs through all addresses of
length ≤ 0, then ≤ 1, then ≤ 2, …, so every address comes up again after every step.  If the
tried address is an enabled innermost redex it is contracted; otherwise some enabled innermost
redex is contracted.  An enabled redex keeps its address until it fires (`lemma0_persist`).
-/
import STape.Theorems
namespace STape
open Tm

namespace FairSchedule

/-- All addresses of length ≤ k. -/
def allAddr : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => [] :: ((allAddr k).map (false :: ·) ++ (allAddr k).map (true :: ·))

theorem mem_allAddr : ∀ (k : Nat) (p : List Bool), p.length ≤ k → p ∈ allAddr k
  | 0, [], _ => by simp [allAddr]
  | 0, _ :: _, h => (Nat.not_succ_le_zero _ h).elim
  | k + 1, [], _ => by simp [allAddr]
  | k + 1, b :: p, h => by
    have hp := mem_allAddr k p (Nat.le_of_succ_le_succ h)
    cases b <;> simp [allAddr, hp]

/-- The state of the enumeration: the current length bound and the addresses still to try. -/
def st : Nat → Nat × List (List Bool)
  | 0 => (0, allAddr 0)
  | n + 1 =>
    match (st n).2 with
    | [] => ((st n).1 + 1, allAddr ((st n).1 + 1))
    | _ :: rest => ((st n).1, rest)

/-- The address tried at step `n`. -/
def target (n : Nat) : Option (List Bool) := (st n).2.head?

theorem st_succ_nil {n k : Nat} (h : st n = (k, [])) :
    st (n + 1) = (k + 1, allAddr (k + 1)) := by
  simp [st, h]

theorem st_succ_cons {n k : Nat} {a : List Bool} {rest : List (List Bool)}
    (h : st n = (k, a :: rest)) : st (n + 1) = (k, rest) := by
  simp [st, h]

theorem st_drain : ∀ (L : List (List Bool)) (n k : Nat), st n = (k, L) →
    st (n + L.length) = (k, [])
  | [], _, _, h => h
  | a :: rest, n, k, h => by
    have h2 := st_drain rest (n + 1) k (st_succ_cons h)
    have e : n + (a :: rest).length = n + 1 + rest.length := by
      show n + (rest.length + 1) = n + 1 + rest.length
      omega
    rw [e]
    exact h2

theorem st_reach : ∀ (K n : Nat), ∃ m k, n ≤ m ∧ K ≤ k ∧ st m = (k, allAddr k)
  | 0, n => by
    have h1 := st_drain (st n).2 n (st n).1 rfl
    exact ⟨n + (st n).2.length + 1, (st n).1 + 1, by omega, by omega, st_succ_nil h1⟩
  | K + 1, n => by
    obtain ⟨m, k, hm, hk, hst⟩ := st_reach K n
    have h1 := st_drain _ m k hst
    exact ⟨m + (allAddr k).length + 1, k + 1, by omega, by omega, st_succ_nil h1⟩

theorem st_find : ∀ (L : List (List Bool)) (n k : Nat) (p : List Bool), st n = (k, L) →
    p ∈ L → ∃ j, target (n + j) = some p
  | [], _, _, _, _, hp => by cases hp
  | a :: rest, n, k, p, h, hp => by
    by_cases e : a = p
    · exact ⟨0, by simp [target, h, e]⟩
    · have hp' : p ∈ rest := by
        rcases List.mem_cons.mp hp with h' | h'
        · exact (e h'.symm).elim
        · exact h'
      obtain ⟨j, hj⟩ := st_find rest (n + 1) k p (st_succ_cons h) hp'
      have e' : n + (j + 1) = n + 1 + j := by omega
      exact ⟨j + 1, by rw [e']; exact hj⟩

/-- Every address is tried again after every step. -/
theorem target_inf (p : List Bool) (n : Nat) : ∃ m, n ≤ m ∧ target m = some p := by
  obtain ⟨m, k, hm, hk, hst⟩ := st_reach p.length n
  obtain ⟨j, hj⟩ := st_find _ m k p hst (mem_allAddr k p hk)
  exact ⟨m + j, by omega, hj⟩

open Classical in
/-- Some enabled address of `t`, if there is one. -/
noncomputable def anyAddr (t : Tm) : List Bool :=
  if h : ∃ q, ∃ u, IStepAt q t u then Classical.choose h else []

open Classical in
/-- The address contracted: the tried one if it is enabled, otherwise any enabled one. -/
noncomputable def pick (t : Tm) : Option (List Bool) → List Bool
  | some p => if ∃ u, IStepAt p t u then p else anyAddr t
  | none => anyAddr t

open Classical in
noncomputable def fire (t : Tm) (a : List Bool) : Tm :=
  if h : ∃ u, IStepAt a t u then Classical.choose h else t

theorem anyAddr_enabled {t : Tm} (h : ∃ u, IStep t u) : ∃ u, IStepAt (anyAddr t) t u := by
  obtain ⟨u, hu⟩ := h
  have h' : ∃ q, ∃ u, IStepAt q t u := by
    obtain ⟨q, hq⟩ := istep_iff_at.mp hu
    exact ⟨q, u, hq⟩
  unfold anyAddr
  split
  · next h'' => exact Classical.choose_spec h''
  · next h'' => exact (h'' h').elim

theorem pick_enabled {t : Tm} (h : ∃ u, IStep t u) (w : Option (List Bool)) :
    ∃ u, IStepAt (pick t w) t u := by
  cases w with
  | none => exact anyAddr_enabled h
  | some p =>
    simp only [pick]
    split
    · next hp => exact hp
    · exact anyAddr_enabled h

theorem fire_spec {t : Tm} {a : List Bool} (h : ∃ u, IStepAt a t u) :
    IStepAt a t (fire t a) := by
  unfold fire
  split
  · next h' => exact Classical.choose_spec h'
  · next h' => exact (h' h).elim

/-- The trees of the schedule. -/
noncomputable def tr (t0 : Tm) : Nat → Tm
  | 0 => t0
  | n + 1 => fire (tr t0 n) (pick (tr t0 n) (target n))

/-- The addresses of the schedule. -/
noncomputable def ad (t0 : Tm) (n : Nat) : List Bool := pick (tr t0 n) (target n)

/-- Every innermost reduct has an innermost step. -/
def Live (t0 : Tm) : Prop := ∀ t, IRed t0 t → ∃ u, IStep t u

theorem tr_step {t0 : Tm} (hl : Live t0) : ∀ n,
    IRed t0 (tr t0 n) ∧ IStepAt (ad t0 n) (tr t0 n) (tr t0 (n + 1))
  | 0 => ⟨.refl, fire_spec (pick_enabled (hl t0 .refl) (target 0))⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := tr_step hl n
    have h3 : IRed t0 (tr t0 (n + 1)) := Star.tail h1 h2.istep
    exact ⟨h3, fire_spec (pick_enabled (hl _ h3) (target (n + 1)))⟩

/-- The schedule. -/
noncomputable def run {t0 : Tm} (hl : Live t0) : IRun :=
  ⟨tr t0, ad t0, fun n => (tr_step hl n).2⟩

theorem run_fair {t0 : Tm} (hl : Live t0) : (run hl).Fair := by
  intro n p u hu
  have hu0 : IStepAt p (tr t0 n) u := hu
  obtain ⟨m, hnm, hm⟩ := target_inf p n
  have key : ∀ j, (∃ m', n ≤ m' ∧ m' < n + j ∧ ad t0 m' = p) ∨
      (∃ u', IStepAt p (tr t0 (n + j)) u') := by
    intro j
    induction j with
    | zero => exact .inr ⟨u, hu0⟩
    | succ j ih =>
      rcases ih with ⟨m', h1, h2, h3⟩ | ⟨u', hu'⟩
      · exact .inl ⟨m', h1, by omega, h3⟩
      · by_cases e : ad t0 (n + j) = p
        · exact .inl ⟨n + j, by omega, by omega, e⟩
        · obtain ⟨c, _, hc⟩ := lemma0_persist hu' (tr_step hl (n + j)).2 (fun h => e h.symm)
          exact .inr ⟨c, hc⟩
  rcases key (m - n) with ⟨m', h1, _, h3⟩ | ⟨u', hu'⟩
  · exact ⟨m', h1, h3⟩
  · have e : n + (m - n) = m := by omega
    rw [e] at hu'
    refine ⟨m, hnm, ?_⟩
    show pick (tr t0 m) (target m) = p
    rw [hm]
    simp only [pick]
    split
    · rfl
    · next hp => exact (hp ⟨u', hu'⟩).elim

end FairSchedule

/-- **A fair sequential innermost schedule from `E(w)` exists.** -/
theorem fair_exists {k : Nat} (w : List (Fin k)) :
    ∃ r : IRun, r.tree 0 = encode w ∧ r.Fair :=
  ⟨FairSchedule.run (t0 := encode w) (fun _ ht => encode_reduct_steps ht), rfl,
    FairSchedule.run_fair _⟩

/-- The fair clause of Theorem 1 is not vacuous: if the machine halts on `w`, some fair
innermost schedule from `E(w)` exists, and it is in `H` from some step on. -/
theorem TM.theorem1_fair_nonvacuous {k : Nat} {Q : Type} (T : TM k Q) (q0 : Q)
    (w : List (Fin k)) (h : T.HaltsOn q0 w) :
    ∃ r : IRun, r.tree 0 = encode w ∧ r.Fair ∧ ∃ n, ∀ m, n ≤ m → T.H q0 (r.tree m) := by
  obtain ⟨r, h0, hf⟩ := fair_exists w
  exact ⟨r, h0, hf, T.theorem1_fair q0 w r h0 hf h⟩

end STape
