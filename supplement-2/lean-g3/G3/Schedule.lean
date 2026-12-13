import STape.Fair

/-!
An observation tests the actual contents of an enabled innermost redex.
An arbitrary reduct can already have lost such an observation. We therefore
track reductions that avoid contracting any redex satisfying the test.
-/

namespace G3
open STape STape.Tm

/-- Subtree at a binary address. Only addresses witnessed by an `IStepAt`
are used for observations, so the default on a missing child is immaterial. -/
def focus : List Bool → Tm → Tm
  | [], t => t
  | false :: p, l ⬝ _ => focus p l
  | true :: p, _ ⬝ r => focus p r
  | _ :: _, S => S

/-- Somewhere in the tree an enabled redex satisfies `P`. -/
def Enabled (P : Tm → Prop) (t : Tm) : Prop :=
  ∃ p u, IStepAt p t u ∧ P (focus p t)

variable {P : Tm → Prop} {s t u v : Tm}

theorem Enabled.root {a b c : Tm} (ha : Normal a) (hb : Normal b) (hc : Normal c)
    (h : P (S ⬝ a ⬝ b ⬝ c)) : Enabled P (S ⬝ a ⬝ b ⬝ c) :=
  ⟨[], _, .root ha hb hc, h⟩

theorem Enabled.left (r : Tm) (h : Enabled P t) : Enabled P (t ⬝ r) := by
  obtain ⟨p, u, hp, hP⟩ := h
  exact ⟨_, _, .left r hp, hP⟩

theorem Enabled.right (l : Tm) (h : Enabled P t) : Enabled P (l ⬝ t) := by
  obtain ⟨p, u, hp, hP⟩ := h
  exact ⟨_, _, .right l hp, hP⟩

@[elab_as_elim]
theorem Enabled.induction {motive : Tm → Prop}
    (root : ∀ {a b c}, Normal a → Normal b → Normal c →
      P (S ⬝ a ⬝ b ⬝ c) → motive (S ⬝ a ⬝ b ⬝ c))
    (left : ∀ {l r}, motive l → motive (l ⬝ r))
    (right : ∀ {l r}, motive r → motive (l ⬝ r))
    (h : Enabled P t) : motive t := by
  obtain ⟨p, u, hp, hP⟩ := h
  induction hp with
  | root ha hb hc => exact root ha hb hc hP
  | left _ _ ih => exact left (ih hP)
  | right _ _ ih => exact right (ih hP)

/-- A competing contraction preserves the full contents of an enabled redex. -/
theorem focus_persist {p q : List Bool} (hp : IStepAt p t u) (hq : IStepAt q t v)
    (hne : p ≠ q) : focus p v = focus p t := by
  induction hp generalizing q v with
  | root ha hb hc =>
    cases hq with
    | root => exact (hne rfl).elim
    | left _ h => exact ((Normal.two ha hb).no_istep _ h.istep).elim
    | right _ h => exact (hc.no_istep _ h.istep).elim
  | left _ hl ih =>
    cases hq with
    | root ha hb _ => exact ((Normal.two ha hb).no_istep _ hl.istep).elim
    | left _ h => exact ih h (fun e => hne (by rw [e]))
    | right => rfl
  | right _ hr ih =>
    cases hq with
    | root _ _ hc => exact (hc.no_istep _ hr.istep).elim
    | left => rfl
    | right _ h => exact ih h (fun e => hne (by rw [e]))

private def Avoid (P : Tm → Prop) (t u : Tm) : Prop :=
  ∃ p, IStepAt p t u ∧ ¬ P (focus p t)

private theorem persist (h : Star (Avoid P) t u) (he : Enabled P t) : Enabled P u := by
  refine Star.preserve (P := Enabled P) ?_ h he
  rintro a b ⟨q, hq, hn⟩ ⟨p, c, hp, hP⟩
  have ne : p ≠ q := by rintro rfl; exact hn hP
  obtain ⟨d, _, hd⟩ := lemma0_persist hp hq ne
  exact ⟨p, d, hd, (focus_persist hp hq ne).symm ▸ hP⟩

/-- Commute one required step past an avoiding route. Each displaced step
still contracts exactly the same unmarked term. -/
private theorem strip {p : List Bool} (hp : IStepAt p s t) (h : Star (Avoid P) s u) :
    Star (Avoid P) t u ∨ ∃ v, IStepAt p u v ∧ Star (Avoid P) t v := by
  induction h generalizing t with
  | refl => exact .inr ⟨_, hp, .refl⟩
  | head h hrest ih =>
    obtain ⟨q, hq, hn⟩ := h
    by_cases e : p = q
    · subst q
      rw [hp.det hq]
      exact .inl hrest
    obtain ⟨d, h1, h2⟩ := lemma0_persist hp hq e
    have hd : Avoid P t d := ⟨q, h1, by rwa [focus_persist hq hp (Ne.symm e)]⟩
    rcases ih h2 with h3 | ⟨v, h3, h4⟩
    · exact .inl (.head hd h3)
    · exact .inr ⟨v, h3, .head hd h4⟩

/-- Any sequence omitting all observations would have to catch up with
the witness by an avoiding route, preserving its last observation. -/
private theorem must_see (f : Nat → Tm) (h : IRed (f 0) t) (he : Enabled P t)
    (advance : (∀ i, ¬ Enabled P (f i)) → ∀ i p u, IStepAt p (f i) u →
      ∃ j, Star (Avoid P) u (f j)) : ∃ i, Enabled P (f i) := by
  apply Classical.byContradiction
  intro hn
  have miss : ∀ i, ¬ Enabled P (f i) := fun i hi => hn ⟨i, hi⟩
  have catchup : ∃ i, Star (Avoid P) t (f i) := by
    refine Star.tail_induction (motive := fun b => ∃ i, Star (Avoid P) b (f i)) ⟨0, .refl⟩ ?_ h
    intro b c _ hbc hi
    obtain ⟨i, hi⟩ := hi
    obtain ⟨p, hp⟩ := istep_iff_at.mp hbc
    rcases strip hp hi with h1 | ⟨v, h1, h2⟩
    · exact ⟨i, h1⟩
    obtain ⟨j, hj⟩ := advance miss i p v h1
    exact ⟨j, h2.trans hj⟩
  obtain ⟨i, hi⟩ := catchup
  exact miss i (persist hi he)

private theorem chase (r : IRun) (miss : ∀ i, ¬ Enabled P (r.tree i)) {p : List Bool} :
    ∀ (j i : Nat) (c : Tm), IStepAt p (r.tree i) c → r.addr (i + j) = p →
      ∃ m, Star (Avoid P) c (r.tree m)
  | 0, i, c, hc, hj => by
    have h := r.step i
    rw [show r.addr i = p from hj] at h
    exact ⟨i + 1, by rw [hc.det h]; exact .refl⟩
  | j + 1, i, c, hc, hj => by
    by_cases e : r.addr i = p
    · have h := r.step i
      rw [e] at h
      exact ⟨i + 1, by rw [hc.det h]; exact .refl⟩
    obtain ⟨d, h1, h2⟩ := lemma0_persist hc (r.step i) (Ne.symm e)
    have hd : Avoid P c d := by
      refine ⟨_, h1, ?_⟩
      rw [focus_persist (r.step i) hc e]
      exact fun hP => miss i ⟨_, _, r.step i, hP⟩
    have eq : i + 1 + j = i + (j + 1) := by omega
    obtain ⟨m, hm⟩ := chase r miss j (i + 1) d h2 (by rw [eq]; exact hj)
    exact ⟨m, .head hd hm⟩

/-- Every fair sequential schedule sees every reachable enabled observation. -/
theorem enabled_fair (r : IRun) (hf : r.Fair)
    (h : IRed (r.tree 0) t) (he : Enabled P t) : ∃ n, Enabled P (r.tree n) := by
  refine must_see r.tree h he ?_
  intro miss i p c hc
  obtain ⟨m, hle, hm⟩ := hf i p c hc
  exact chase r miss (m - i) i c hc (by rw [Nat.add_sub_of_le hle]; exact hm)

/-- Finite maximal schedules also see the observation, strictly before
their final normal form. Only the first `n` steps of `f` matter. -/
theorem enabled_maximal (f : Nat → Tm) (n : Nat)
    (step : ∀ i, i < n → IStep (f i) (f (i + 1))) (stop : Normal (f n))
    (h : IRed (f 0) t) (he : Enabled P t) : ∃ i, i < n ∧ Enabled P (f i) := by
  apply Classical.byContradiction
  intro hn
  have route : ∀ i, i ≤ n → Star (Avoid P) (f 0) (f i) := by
    intro i
    induction i with
    | zero => exact fun _ => .refl
    | succ i ih =>
      intro hi
      obtain ⟨p, hp⟩ := istep_iff_at.mp (step i hi)
      exact (ih (Nat.le_of_succ_le hi)).tail ⟨p, hp, fun hP => hn ⟨i, hi, p, _, hp, hP⟩⟩
  have rest : Star (Avoid P) t (f n) := by
    refine Star.tail_induction (motive := fun b => Star (Avoid P) b (f n))
      (route n (Nat.le_refl n)) ?_ h
    intro b c _ hbc hb
    obtain ⟨p, hp⟩ := istep_iff_at.mp hbc
    rcases strip hp hb with hc | ⟨_, hc, _⟩
    · exact hc
    · exact (stop.no_istep _ hc.istep).elim
  obtain ⟨_, _, hp, _⟩ := persist rest he
  exact stop.no_istep _ hp.istep

private theorem avoid_app {l l' r r' : Tm} (hl : Star (Avoid P) l l') (hr : Star (Avoid P) r r') :
    Star (Avoid P) (l ⬝ r) (l' ⬝ r') := by
  refine Star.trans (Star.map (· ⬝ r) ?_ hl) (Star.map (l' ⬝ ·) ?_ hr)
  · rintro _ _ ⟨p, hp, hn⟩
    exact ⟨_, .left r hp, hn⟩
  · rintro _ _ ⟨p, hp, hn⟩
    exact ⟨_, .right l' hp, hn⟩

/-- Only redexes already enabled at the start are contracted in one tick. -/
private theorem avoid_tick : ∀ t, ¬ Enabled P t → Star (Avoid P) t (tick t)
  | S, _ => .refl
  | l ⬝ r, miss => by
    unfold tick
    split
    · next h =>
      simp only [Bool.and_eq_true] at h
      have hl := normal_iff_nf.mpr h.1
      have hr := normal_iff_nf.mpr h.2
      split
      · refine .single ⟨[], .root hl.of_two.1 hl.of_two.2 hr, ?_⟩
        exact fun hP => miss (.root hl.of_two.1 hl.of_two.2 hr hP)
      · exact .refl
    · exact avoid_app (avoid_tick l (fun h => miss (h.left r)))
        (avoid_tick r (fun h => miss (h.right l)))

private theorem nf_false (h : IStep t u) : nf t = false := by
  cases e : nf t with
  | false => rfl
  | true => exact ((normal_iff_nf.mpr e).no_istep _ h).elim

/-- Serialize the rest of a tick after any one chosen contraction.
The remaining contractions still avoid all marked redexes. -/
private theorem finish_tick (h : IStep t u) (miss : ¬ Enabled P t) :
    Star (Avoid P) u (tick t) := by
  induction h with
  | @root a b c ha hb hc =>
    have h1 := normal_iff_nf.mp (Normal.two ha hb)
    have h2 := normal_iff_nf.mp hc
    simp only [tick, h1, h2, Bool.and_self, ite_true]
    exact .refl
  | @left l l' r hl ih =>
    rw [show tick (l ⬝ r) = tick l ⬝ tick r by simp [tick, nf_false hl]]
    exact avoid_app (ih (fun h => miss (h.left r)))
      (avoid_tick r (fun h => miss (h.right l)))
  | @right l r r' hr ih =>
    rw [show tick (l ⬝ r) = tick l ⬝ tick r by simp [tick, nf_false hr]]
    exact avoid_app (avoid_tick l (fun h => miss (h.left r)))
      (ih (fun h => miss (h.right l)))

/-- A reachable enabled observation occurs at a parallel tick boundary. -/
theorem enabled_ticks (h : IRed s t) (he : Enabled P t) : ∃ n, Enabled P (ticks n s) := by
  refine must_see (fun n => ticks n s) h he ?_
  intro miss n p c hc
  exact ⟨n + 1, by rw [ticks_succ']; exact finish_tick hc.istep (miss n)⟩

end G3
