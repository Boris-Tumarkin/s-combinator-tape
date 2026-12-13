/-
Stage 1, part 4.  The predicates Q, sealed, good and Lemma 1 (Section 2).
-/
import STape.Eval
namespace STape
open Tm

/-- `Q`: the value contains a pair.  (`S` no, `[a]` iff `a` does, `⟨a,b⟩` yes.) -/
@[simp] def inQ : Tm → Bool
  | S => false
  | app S a => inQ a
  | app (app S _) _ => true
  | app (app (app _ _) _) _ => false

/-- `⟨a,b⟩` is **sealed** if `a` is in Q or `b` is sealed.  Nothing else is sealed. -/
@[simp] def isSealed : Tm → Bool
  | S => false
  | app S _ => false
  | app (app S a) b => inQ a || isSealed b
  | app (app (app _ _) _) _ => false

/-- **Good** values: `S`, all `[a]`, and `D(g) = ⟨S,g⟩` for good `g`.  All other values are bad. -/
@[simp] def isGood : Tm → Bool
  | S => true
  | app S _ => true
  | app (app S S) g => isGood g
  | app (app S (app _ _)) _ => false
  | app (app (app _ _) _) _ => false

/-- `v` is a pair `⟨p,q⟩`. -/
def IsPair (v : Tm) : Prop := ∃ p q, v = S ⬝ p ⬝ q

theorem sealed_inQ : ∀ (z : Tm), isSealed z = true → inQ z = true
  | S, h => by simp at h
  | app S _, h => by simp at h
  | app (app S _) _, _ => by simp
  | app (app (app _ _) _) _, h => by simp at h

/-- "Sealed implies bad by induction." -/
theorem sealed_bad : ∀ (f : Tm), isSealed f = true → isGood f = false
  | S, h => by simp at h
  | app S _, h => by simp at h
  | app (app S S) b, h => by
    simp only [isSealed, inQ, Bool.false_or] at h
    simp [sealed_bad b h]
  | app (app S (app _ _)) _, _ => by simp
  | app (app (app _ _) _) _, h => by simp at h

/-- A returned value contains the original argument: an argument in Q gives a result in Q. -/
theorem Apply.argQ {f z v : Tm} (h : Apply f z v) (hz : inQ z = true) : inQ v = true := by
  induction h with
  | zero => simpa using hz
  | one => simp
  | two _ _ _ _ ih2 ih3 => exact ih3 (ih2 hz)

theorem Apply.ne_S {f z v : Tm} (h : Apply f z v) : v ≠ S := by
  induction h with
  | zero => intro e; cases e
  | one => intro e; cases e
  | two _ _ _ _ _ ih3 => exact ih3

/-- A returned call by any function other than S produces a pair. -/
theorem Apply.isPair {f z v : Tm} (h : Apply f z v) (hf : f ≠ S) : IsPair v := by
  induction h with
  | zero => exact (hf rfl).elim
  | one => exact ⟨_, _, rfl⟩
  | two h1 _ _ _ _ ih3 => exact ih3 h1.ne_S

/-- A returning pair call on an argument in Q produces a sealed value. -/
theorem Apply.pair_sealed {f z v : Tm} (h : Apply f z v) (hf : IsPair f) (hz : inQ z = true) :
    isSealed v = true := by
  induction h with
  | zero => obtain ⟨p, q, e⟩ := hf; cases e
  | one => obtain ⟨p, q, e⟩ := hf; injection e with e1 _; cases e1
  | @two a b z x y v h1 h2 h3 _ _ ih3 =>
    by_cases ha : a = S
    · subst ha
      cases h1
      cases h3
      simp [hz]
    · exact ih3 (h1.isPair ha) (h2.argQ hz)

/-- A returning call between two members of Q produces a sealed value. -/
theorem Apply.QQ_sealed {f z v : Tm} (h : Apply f z v) (hf : inQ f = true) (hz : inQ z = true) :
    isSealed v = true := by
  cases h with
  | zero => simp at hf
  | one => simp only [inQ] at hf; simp [hf]
  | two h1 h2 h3 => exact (Apply.two h1 h2 h3).pair_sealed ⟨_, _, rfl⟩ hz

/-- First assertion of Lemma 1, on return derivations. -/
theorem Apply.not_sealed_Q {f z v : Tm} (h : Apply f z v) (hf : isSealed f = true)
    (hz : inQ z = true) : False := by
  induction h with
  | zero => simp at hf
  | one => simp at hf
  | two h1 h2 _ _ ih2 ih3 =>
    simp only [isSealed, Bool.or_eq_true] at hf
    rcases hf with ha | hb
    · exact ih3 (h1.QQ_sealed ha hz) (h2.argQ hz)
    · exact ih2 hb hz

/-- Second assertion of Lemma 1, on return derivations. -/
theorem Apply.not_bad_sealed {f z v : Tm} (h : Apply f z v) (hf : isGood f = false)
    (hz : isSealed z = true) : False := by
  induction h with
  | zero => simp at hf
  | one => simp at hf
  | @two a b z x y v h1 h2 h3 ih1 ih2 _ =>
    have hq := sealed_inQ z hz
    by_cases ga : isGood a = false
    · exact ih1 ga hz
    by_cases gb : isGood b = false
    · exact ih2 gb hz
    -- both children are good, so the first child is not S
    have hx : isSealed x = true := by
      cases h1 with
      | zero => simp at hf; exact (gb hf).elim
      | one => simp [hz]
      | two k1 k2 k3 => exact (Apply.two k1 k2 k3).pair_sealed ⟨_, _, rfl⟩ hq
    exact h3.not_sealed_Q hx (h2.argQ hq)

/-- **Lemma 1, first sentence.**  A sealed function cannot return on any argument in Q. -/
theorem lemma1_sealed {f z : Tm} (hf : Normal f) (hz : Normal z) (hs : isSealed f = true)
    (hq : inQ z = true) : Fails (f ⬝ z) :=
  (fails_app_iff hf hz).mpr fun _ h => h.not_sealed_Q hs hq

/-- **Lemma 1, second sentence.**  A bad function cannot return on any sealed argument. -/
theorem lemma1_bad {f z : Tm} (hf : Normal f) (hz : Normal z) (hb : isGood f = false)
    (hs : isSealed z = true) : Fails (f ⬝ z) :=
  (fails_app_iff hf hz).mpr fun _ h => h.not_bad_sealed hb hs

end STape
