import G3.Observation

/- First birth of the bracketed right side of the raw pattern, Marker §2. -/
namespace G3
open STape STape.Tm
namespace Origin

variable {t u v x y z a b w : Tm} {m : Nat}

def Guarded (t : Tm) := ∀ l, Inside (l ⬝ br B) t → l = br G

theorem below (h : Inside t (x ⬝ y)) :
    t = (x ⬝ y) ∨ Inside t x ∨ Inside t y := by
  cases h with
  | here => exact Or.inl rfl
  | left _ e => exact .inr (.inl e)
  | right _ e => exact .inr (.inr e)

theorem Guarded.left (h : Guarded (x ⬝ y)) : Guarded x :=
  fun l e => h l (.left y e)

theorem Guarded.right (h : Guarded (x ⬝ y)) : Guarded y :=
  fun l e => h l (.right x e)

theorem Guarded.join (hx : Guarded x) (hy : Guarded y) (k : y ≠ br B) :
    Guarded (x ⬝ y) := by
  intro l e
  rcases below e with eq | l | r
  · exact (k (Tm.app.inj eq).2.symm).elim
  · exact hx _ l
  · exact hy _ r

theorem changed_large (h : IStep x y) (s : Safe m x) : m ≤ y.leaves := by
  cases h with
  | root ha hb hc =>
    have k := argument_bound s .here ha hb hc
    simp only [leaves]; omega
  | left r h =>
    cases s with
    | value n => exact (n.left.no_istep _ h).elim
    | node _ _ _ k => exact Nat.le_trans k (Nat.le_add_left _ _)
  | right l h =>
    cases s with
    | value n => exact (n.right.no_istep _ h).elim
    | node _ _ _ k => exact Nat.le_trans (Nat.le_trans k h.step.leaves_le) (Nat.le_add_left _ _)

theorem Guarded.preserve (hc : (br B).leaves < m) (h : IStep x y)
    (s : Safe m x) (q : Guarded x) : Guarded y := by
  induction h with
  | @root a b c ha hb hz =>
    have k := argument_bound s .here ha hb hz
    have ne : c ≠ br B := by intro e; rw [e] at k; omega
    have big : b ⬝ c ≠ br B := by
      intro e
      have p := congrArg leaves e
      rw [leaves] at p
      omega
    exact ((q.left.left.right.join q.right ne).join
      (q.left.right.join q.right ne) big)
  | @left a b r h ih =>
    apply Guarded.join (ih s.parts.1 q.left) q.right
    rintro rfl
    have e := q a .here
    subst a
    exact (Normal.one nG).no_istep _ h
  | right _ h ih =>
    apply Guarded.join q.left (ih s.parts.2 q.right)
    intro e
    have k := changed_large h s.parts.2
    rw [e] at k
    omega

/-- No step in such a tree can have a bracket as its whole result. -/
theorem no_bracket (s : Safe m x) (h : IStep x y) : y ≠ br w := by
  cases h with
  | root => intro p; cases p
  | left _ h =>
    intro p
    exact app_result h (Tm.app.inj p).1
  | right _ h =>
    intro p
    have e := (Tm.app.inj p).1
    subst_vars
    exact s.bracket.no_istep _ h

theorem birth (hc : (br B).leaves < m) (h : IStep x y) (s : Safe m x)
    (q : Guarded x) (seen : Inside (pair B (br w)) y) :
    Inside (pair B (br w)) x ∨ Inside (neg B ⬝ br w) x := by
  induction h with
  | @root a b c ha hb hz =>
    have k := argument_bound s .here ha hb hz
    have ne : a ⬝ c ≠ br B := by
      intro e
      have p := congrArg leaves e
      rw [leaves] at p
      omega
    rcases below seen with eq | l | r
    · exact (ne (Tm.app.inj eq).1.symm).elim
    · rcases below l with eq | l | l
      · have ea := (Tm.app.inj eq).1
        have forbidden := q.left.left S (by rw [← ea]; exact .here)
        cases forbidden
      · exact .inl (.left _ (.left _ (.right _ l)))
      · exact .inl (.right _ l)
    · rcases below r with eq | r | r
      · obtain ⟨eb,ec⟩ := Tm.app.inj eq
        subst b c
        have e := q.left (br a) .here
        have ag := (Tm.app.inj e).2
        subst a
        exact .inr .here
      · exact .inl (.left _ (.right _ r))
      · exact .inl (.right _ r)
  | left r h ih =>
    rcases below seen with eq | l | r'
    · exact (no_bracket s.parts.1 h (Tm.app.inj eq).1.symm).elim
    · exact (ih s.parts.1 q.left l).imp (.left _) (.left _)
    · exact .inl (.right _ r')
  | right l h ih =>
    rcases below seen with eq | l' | r
    · exact (no_bracket s.parts.2 h (Tm.app.inj eq).2.symm).elim
    · exact .inl (.left _ l')
    · exact (ih s.parts.2 q.right r).imp (.right _) (.right _)

theorem first_open (hc : (br B).leaves < m) (s : Safe m x) (q : Guarded x)
    (h : IRed x y) (seen : Inside (pair B (br w)) y) :
    Inside (pair B (br w)) x ∨ ∃ t, IRed x t ∧ IRed t y ∧ Inside (neg B ⬝ br w) t := by
  induction h with
  | refl => exact .inl seen
  | head step more ih =>
    rcases ih (s.step step) (q.preserve hc step s) seen with early | ⟨t,a,b,c⟩
    · rcases birth hc step s q early with e | e
      · exact .inl e
      · exact .inr ⟨_,.refl,.head step more,e⟩
    · exact .inr ⟨_,.head step a,b,c⟩

theorem nested (a : Inside t u) (b : Inside u v) : Inside t v := by
  induction b with
  | here => exact a
  | left x _ ih => exact .left x ih
  | right x _ ih => exact .right x ih

theorem from_event {i : Nat} (hc : (br B).leaves < m) (s : Safe m x) (q : Guarded x)
    (init : ∀ w, ¬ Inside (pair B (br w)) x) (h : IRed x y) (seen : Inside (event i t w) y) :
    ∃ u, IRed x u ∧ IRed u y ∧ Inside (neg B ⬝ br w) u :=
  (first_open hc s q h (nested (.right _ .here) seen)).resolve_left (init w)

end Origin
end G3
