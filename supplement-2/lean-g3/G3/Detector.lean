import G3.Launch
import G3.Existence

/- Executable literal detector. No normality flags, no equality between
   the two holes and no traversal of a matched hole are required. -/
namespace G3
open STape STape.Tm

def atRoot (i : Nat) : Tm → Bool
  | (S ⬝ (S ⬝ a) ⬝ (S ⬝ _)) ⬝ (S ⬝ b ⬝ (S ⬝ _)) => decide (a = tag i ∧ b = B)
  | _ => false

def detects (i : Nat) : Tm → Bool
  | S => false
  | app l r => atRoot i (l ⬝ r) || detects i l || detects i r

variable {i : Nat} {t : Tm}

theorem atRoot_spec : atRoot i t = true ↔ Match i t := by
  constructor
  · unfold atRoot
    split
    · intro h
      obtain ⟨rfl,rfl⟩ := of_decide_eq_true h
      exact ⟨_,_,rfl⟩
    · simp
  · rintro ⟨t,w,rfl⟩
    change decide (tag i = tag i ∧ B = B) = true
    simp

theorem detects_spec : detects i t = true ↔ Raw i t := by
  induction t with
  | S =>
    constructor
    · simp [detects]
    · rintro ⟨_,_,h⟩
      cases h
  | app l r hl hr =>
    rw [detects, Bool.or_eq_true, Bool.or_eq_true, atRoot_spec, hl, hr]
    constructor
    · rintro ((⟨u,w,h⟩|⟨u,w,h⟩)|⟨u,w,h⟩)
      · rw [h]; exact ⟨_,_,.here⟩
      · exact ⟨_,_,.left r h⟩
      · exact ⟨_,_,.right l h⟩
    · rintro ⟨u,w,h⟩
      cases h with
      | here => exact .inl (.inl ⟨_,_,rfl⟩)
      | left _ e => exact .inl (.inr ⟨_,_,e⟩)
      | right _ e => exact .inr ⟨_,_,e⟩

namespace Supply

theorem raw_iff_fair (d : Nat) (ys : List Word) (A E : Word) (i : Nat) :
    (∃ t, IRed (start d ys A E) t ∧ Raw i t) ↔
    ∀ r : IRun, r.tree 0 = start d ys A E → r.Fair → ∃ n, Raw i (r.tree n) := by
  constructor
  · rintro ⟨_,h,e⟩
    exact raw_fair nG (nBase d (nMenu d ys A) (E ++ [Sign.minus])) h e
  · intro h
    obtain ⟨r,st,hf⟩ := seed_fair d (nMenu d ys A) (E ++ [Sign.minus])
    obtain ⟨n,hit⟩ := h r st hf
    exact ⟨_,by change IRed (seed _ _ _) _; rw [← st]; exact r.ired_le (Nat.zero_le n),hit⟩

theorem detector_schedules (d : Nat) (ys : List Word) (A E : Word) (i : Nat) :
    ((∃ t, IRed (start d ys A E) t ∧ detects i t = true) ↔
      (∃ n, detects i (ticks n (start d ys A E)) = true)) ∧
    ((∃ t, IRed (start d ys A E) t ∧ detects i t = true) ↔
      ∀ r : IRun, r.tree 0 = start d ys A E → r.Fair → ∃ n, detects i (r.tree n) = true) := by
  simp only [detects_spec]
  exact ⟨raw_iff_ticks d ys A E i, raw_iff_fair d ys A E i⟩

theorem toy_detects : ∃ n, detects 10 (ticks n (start 3 [toyY] toyA [])) = true := by
  simpa only [detects_spec] using toy_tick

end Supply
end G3
