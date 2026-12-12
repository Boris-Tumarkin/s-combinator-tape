/-
Stage 4, part 2.  Fair sequential innermost schedules and the parallel ticks of Section 1.

Every finite innermost reduct of the start term is overtaken by every fair innermost schedule
(`IRun.cofinal`) and by the parallel ticks (`ticks_cofinal`).  Both follow from Lemma 0
(`lemma0_persist`): an enabled redex keeps its address and contents until it fires.
-/
import STape.Lemma0
namespace STape
open Tm

/-- Strip lemma.  Along an innermost reduction, an enabled innermost redex at address `p` has
either been contracted, or is still enabled at the end. -/
theorem istep_strip {p : List Bool} {a b c : Tm} (hp : IStepAt p a b) (hc : IRed a c) :
    IRed b c ∨ ∃ c', IStepAt p c c' ∧ IRed b c' := by
  induction hc generalizing b with
  | refl => exact .inr ⟨b, hp, .refl⟩
  | head h hrest ih =>
    obtain ⟨q, hq⟩ := istep_iff_at.mp h
    by_cases e : q = p
    · subst e
      rw [hp.det hq]
      exact .inl hrest
    · obtain ⟨d, h1, h2⟩ := lemma0_persist hp hq (fun h => e h.symm)
      rcases ih h2 with h3 | ⟨c', h3, h4⟩
      · exact .inl (.head h1.istep h3)
      · exact .inr ⟨c', h3, .head h1.istep h4⟩

/-! ### Sequential innermost schedules -/

/-- An infinite sequential innermost schedule: the successive trees and the address contracted
at each step. -/
structure IRun where
  tree : Nat → Tm
  addr : Nat → List Bool
  step : ∀ n, IStepAt (addr n) (tree n) (tree (n + 1))

namespace IRun

/-- Fairness (Section 1): every enabled innermost redex eventually fires.  An enabled redex
keeps its address and contents until it fires (Lemma 0), so it fires at the first later step
at its address. -/
def Fair (r : IRun) : Prop :=
  ∀ n p u, IStepAt p (r.tree n) u → ∃ m, n ≤ m ∧ r.addr m = p

theorem ired (r : IRun) : ∀ (n j : Nat), IRed (r.tree n) (r.tree (n + j))
  | _, 0 => .refl
  | n, j + 1 => (ired r n j).tail (r.step (n + j)).istep

theorem ired_le (r : IRun) {n m : Nat} (h : n ≤ m) : IRed (r.tree n) (r.tree m) := by
  have e : n + (m - n) = m := by omega
  have := r.ired n (m - n)
  rwa [e] at this

/-- A redex enabled at step `n` that fires `j` steps later: its contractum is overtaken. -/
theorem chase (r : IRun) {p : List Bool} : ∀ (j n : Nat) (c : Tm),
    IStepAt p (r.tree n) c → r.addr (n + j) = p → ∃ m, IRed c (r.tree m)
  | 0, n, c, hc, hj => by
    have hs := r.step n
    rw [show r.addr n = p from hj] at hs
    exact ⟨n + 1, by rw [hc.det hs]; exact .refl⟩
  | j + 1, n, c, hc, hj => by
    by_cases e : r.addr n = p
    · have hs := r.step n
      rw [e] at hs
      exact ⟨n + 1, by rw [hc.det hs]; exact .refl⟩
    · obtain ⟨d, h1, h2⟩ := lemma0_persist hc (r.step n) (fun h => e h.symm)
      have e' : n + 1 + j = n + (j + 1) := by omega
      obtain ⟨m, hm⟩ := chase r j (n + 1) d h2 (by rw [e']; exact hj)
      exact ⟨m, .head h1.istep hm⟩

/-- **A fair innermost schedule overtakes every finite innermost reduct of its start.** -/
theorem cofinal (r : IRun) (hf : r.Fair) {s : Tm} (h : IRed (r.tree 0) s) :
    ∃ n, IRed s (r.tree n) := by
  refine Star.tail_induction (motive := fun s => ∃ n, IRed s (r.tree n)) ⟨0, .refl⟩ ?_ h
  intro b c _ hbc ⟨n, hn⟩
  obtain ⟨p, hp⟩ := istep_iff_at.mp hbc
  rcases istep_strip hp hn with h1 | ⟨c', h1, h2⟩
  · exact ⟨n, h1⟩
  · obtain ⟨m, hnm, hm⟩ := hf n p c' h1
    have e : n + (m - n) = m := by omega
    obtain ⟨m', hm'⟩ := r.chase (m - n) n c' h1 (by rw [e]; exact hm)
    exact ⟨m', h2.trans hm'⟩

end IRun

/-! ### Parallel ticks -/

/-- After one innermost contraction the rest of the parallel tick can still be done. -/
theorem tick_overtakes {c c' : Tm} (h : IStep c c') : IRed c' (tick c) := by
  induction h with
  | @root a b z ha hb hz =>
    have h1 : nf (S ⬝ a ⬝ b) = true := normal_iff_nf.mp (.two ha hb)
    have h2 : nf z = true := normal_iff_nf.mp hz
    have e : tick (S ⬝ a ⬝ b ⬝ z) = a ⬝ z ⬝ (b ⬝ z) := by simp [tick, h1, h2]
    rw [e]
    exact .refl
  | @left l l' r h ih =>
    have hl : nf l = false := by
      cases e : nf l with
      | false => rfl
      | true => exact ((normal_iff_nf.mpr e).no_istep _ h).elim
    have e : tick (l ⬝ r) = tick l ⬝ tick r := by simp [tick, hl]
    rw [e]
    exact IRed.app ih (ired_tick r)
  | @right l r r' h ih =>
    have hr : nf r = false := by
      cases e : nf r with
      | false => rfl
      | true => exact ((normal_iff_nf.mpr e).no_istep _ h).elim
    have e : tick (l ⬝ r) = tick l ⬝ tick r := by simp [tick, hr]
    rw [e]
    exact IRed.app (ired_tick l) ih

theorem ticks_succ' (n : Nat) (t : Tm) : ticks (n + 1) t = tick (ticks n t) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => exact ih (tick t)

theorem ticks_add (n j : Nat) (t : Tm) : ticks (n + j) t = ticks j (ticks n t) := by
  induction n generalizing t with
  | zero => simp [ticks]
  | succ n ih =>
    have e : n + 1 + j = (n + j) + 1 := by omega
    rw [e]
    exact ih (tick t)

theorem ired_ticks_le {n m : Nat} (h : n ≤ m) (t : Tm) : IRed (ticks n t) (ticks m t) := by
  have e : n + (m - n) = m := by omega
  have := ired_ticks (m - n) (ticks n t)
  rwa [← ticks_add, e] at this

/-- **The parallel ticks overtake every finite innermost reduct.** -/
theorem ticks_cofinal {s t : Tm} (h : IRed s t) : ∃ n, IRed t (ticks n s) := by
  refine Star.tail_induction (motive := fun t => ∃ n, IRed t (ticks n s)) ⟨0, .refl⟩ ?_ h
  intro b c _ hbc ⟨n, hn⟩
  obtain ⟨p, hp⟩ := istep_iff_at.mp hbc
  rcases istep_strip hp hn with h1 | ⟨c', h1, h2⟩
  · exact ⟨n, h1⟩
  · exact ⟨n + 1, by rw [ticks_succ']; exact h2.trans (tick_overtakes h1.istep)⟩

end STape
