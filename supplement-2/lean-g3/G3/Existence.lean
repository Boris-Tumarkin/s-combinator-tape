import G3.Build

/-!
Fair schedules exist. At each time try the address encoded by the low
ternary digits of the clock, stopping at zero. Every finite address
recurs arbitrarily late. If it is unavailable, use any enabled step.
-/

namespace G3
open STape STape.Tm

private def target (n : Nat) : List Bool :=
  if n % 3 = 0 then [] else decide (n % 3 = 2) :: target (n / 3)
termination_by n
decreasing_by omega

private theorem recurrent (p : List Bool) (n : Nat) : ∃ m, n ≤ m ∧ target m = p := by
  induction p with
  | nil => exact ⟨3*n, by omega, by rw [target, ite_eq_left (by omega)]⟩
  | cons b p ih =>
    obtain ⟨m,hm,e⟩ := ih
    cases b with
    | false =>
      refine ⟨3*m+1, by omega, ?_⟩
      rw [target, ite_eq_right (by omega), show (3*m+1)%3 = 1 by omega,
        show (3*m+1)/3 = m by omega, e]
      rfl
    | true =>
      refine ⟨3*m+2, by omega, ?_⟩
      rw [target, ite_eq_right (by omega), show (3*m+2)%3 = 2 by omega,
        show (3*m+2)/3 = m by omega, e]
      rfl

private theorem fair_of_target (r : IRun)
    (priority : ∀ i u, IStepAt (target i) (r.tree i) u → r.addr i = target i) : r.Fair := by
  intro n p u hu
  apply Classical.byContradiction
  intro hn
  have persist : ∀ j, ∃ v, IStepAt p (r.tree (n+j)) v := by
    intro j
    induction j with
    | zero => exact ⟨u,hu⟩
    | succ j ih =>
      obtain ⟨v,hv⟩ := ih
      have ne : p ≠ r.addr (n+j) := fun e => hn ⟨n+j, by omega, e.symm⟩
      obtain ⟨w,_,hw⟩ := lemma0_persist hv (r.step (n+j)) ne
      exact ⟨w,hw⟩
  obtain ⟨m,hle,hm⟩ := recurrent p n
  obtain ⟨v,hv⟩ := persist (m-n)
  rw [Nat.add_sub_of_le hle, ← hm] at hv
  exact hn ⟨m,hle,(priority m v hv).trans hm⟩

/-- Every term having no finite innermost normal form admits a fair run. -/
theorem exists_fair {s : Tm} (h : Fails s) : ∃ r : IRun, r.tree 0 = s ∧ r.Fair := by
  classical
  let State := {t : Tm // IRed s t}
  have choose : ∀ i (x : State), ∃ (p : List Bool) (y : State), IStepAt p x.val y.val ∧
      (∀ u, IStepAt (target i) x.val u → p = target i) := by
    intro i x
    by_cases enabled : ∃ u, IStepAt (target i) x.val u
    · obtain ⟨u,hu⟩ := enabled
      exact ⟨_,⟨u,x.property.tail hu.istep⟩,hu,fun _ _ => rfl⟩
    obtain ⟨u,hu⟩ := exists_istep_of_not_normal x.val (h.ired x.property).not_normal
    obtain ⟨p,hp⟩ := istep_iff_at.mp hu
    exact ⟨p,⟨u,x.property.tail hu⟩,hp,fun v hv => (enabled ⟨v,hv⟩).elim⟩
  let go : Nat → State := Nat.rec ⟨s,.refl⟩ (fun i x => (choose i x).choose_spec.choose)
  let run : IRun := ⟨fun i => (go i).val, fun i => (choose i (go i)).choose,
    fun i => (choose i (go i)).choose_spec.choose_spec.1⟩
  exact ⟨run,rfl,fair_of_target run (fun i => (choose i (go i)).choose_spec.choose_spec.2)⟩

namespace Supply

theorem seed_fails (d : Nat) {L : Tm} (nL : Normal L) (E : Word) : Fails (seed d L E) :=
  lemma1_bad nG (nBase d nL E) rfl rfl

theorem seed_fair (d : Nat) {L : Tm} (nL : Normal L) (E : Word) :
    ∃ r : IRun, r.tree 0 = seed d L E ∧ r.Fair :=
  exists_fair (seed_fails d nL E)

/-- The universal fair observation for an enabled test is nonvacuous. -/
theorem seed_iff_fair (d : Nat) {L : Tm} (nL : Normal L) (E : Word) (P : Tm → Prop) :
    (∃ u, IRed (seed d L E) u ∧ Enabled P u) ↔
    ∀ r : IRun, r.tree 0 = seed d L E → r.Fair → ∃ i, Enabled P (r.tree i) := by
  constructor
  · rintro ⟨u,h,he⟩ r e hr
    rw [← e] at h
    exact enabled_fair r hr h he
  · intro h
    obtain ⟨r,e,hr⟩ := seed_fair d nL E
    obtain ⟨i,hi⟩ := h r e hr
    exact ⟨_,by rw [← e]; exact r.ired_le (Nat.zero_le i),hi⟩

end Supply
end G3
