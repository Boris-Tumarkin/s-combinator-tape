import G3.ExactSound
import G3.SizeBound

/-!
# Finding a concrete occurrence with a deterministic scan

Only the left hole needs to be returned. The right side is used
by the detector. The scan visits the root before the two children,
and chooses the first occurrence in that order.
-/
namespace G3.Encoding
open STape STape.Tm Supply
variable {i : Nat} {u w t : Tm}

def focus : Tm → Tm
  | (_ ⬝ (S ⬝ t)) ⬝ _ => t
  | _ => S

theorem focus_event (i : Nat) (u w : Tm) : focus (event i u w) = u := rfl

def findEvent (i : Nat) : Tm → Option Tm
  | S => none
  | app l r => if atRoot i (l ⬝ r) then some (focus (l ⬝ r)) else
      match findEvent i l with
      | some u => some u
      | none => findEvent i r

theorem findEvent_sound (h : findEvent i t = some u) :
    ∃ w, Inside (event i u w) t := by
  induction t with
  | S => cases h
  | app l r left right =>
    rw [findEvent] at h
    split at h
    · rename_i e
      obtain ⟨a,b,eq⟩ := atRoot_spec.mp e
      rw [eq,focus_event] at h
      cases h
      exact ⟨b,by rw [eq]; exact .here⟩
    · cases a : findEvent i l with
      | none =>
        rw [a] at h
        obtain ⟨w,k⟩ := right h
        exact ⟨w,.right _ k⟩
      | some x =>
        rw [a] at h
        cases h
        obtain ⟨w,k⟩ := left a
        exact ⟨w,.left _ k⟩

theorem findEvent_eq (i : Nat) (t : Tm) : (findEvent i t).isSome = detects i t := by
  induction t with
  | S => rfl
  | app l r hl hr =>
    rw [findEvent,detects,← hl,← hr]
    cases atRoot i (l ⬝ r) <;> cases findEvent i l <;> simp

theorem findEvent_iff (i : Nat) (t : Tm) : (∃ u, findEvent i t = some u) ↔ Raw i t := by
  rw [← detects_spec,← findEvent_eq]
  cases findEvent i t <;> simp

end G3.Encoding
