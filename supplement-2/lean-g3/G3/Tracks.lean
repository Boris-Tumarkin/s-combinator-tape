import G3.Build
import G3.Observation
import G3.Reading

namespace G3.Supply
open STape STape.Tm

def bit : Sign → Bool
| .minus => false
| .plus _ => true

/-- Physical spelling through pair fields, ending at the literal F(B). -/
inductive Spells : Tm → Word → Prop
| last {x} : Field (neg B) x → Spells x [.minus]
| minus {x t w} : Field (neg t) x → Spells t w → Spells x (.minus :: w)
| plus {x j t w} : Field (pos j t) x → Spells t w → Spells x (.plus j :: w)

variable {x y t : Tm} {a b w p q z : Word} {i : Nat}

theorem Spells.up (r : Spells t w) (f : Field t x) : Spells x w := by
  cases r with
  | last e => exact .last (e.trans f)
  | minus e r => exact .minus (e.trans f) r
  | plus e r => exact .plus (e.trans f) r

theorem Spells.active (r : Spells t w) : Active t := by
  cases r with
  | last e => exact .minus e
  | minus e _ => exact .minus e
  | plus e _ => exact .plus e

theorem Spells.prepend (r : Spells t w) (z : Word) : Spells (write z t) (z ++ w) := by
  induction z with
  | nil => exact r
  | cons s z ih =>
    cases s with
    | minus => exact .minus .self ih
    | plus j => rw [write_plus]; exact .plus .self ih

theorem terminal_spells (z : Word) : Spells (write (z ++ [.minus]) B) (z ++ [.minus]) := by
  rw [write_append]
  exact (Spells.last (x := neg B) .self).prepend z

theorem Spells.popN (r : Spells x (.minus :: w)) (hn : w ≠ []) :
    ∃ t, Field (neg t) x ∧ Spells t w := by
  cases r with
  | last => contradiction
  | minus e h => exact ⟨_,e,h⟩

theorem Spells.popP {j} (r : Spells x (.plus j :: w)) :
    ∃ t, Field (pos j t) x ∧ Spells t w := by
  cases r with
  | plus e h => exact ⟨_,e,h⟩

theorem Spells.stop (r : Spells x [.minus]) : Field (neg B) x := by
  cases r with
  | last e => exact e
  | minus _ r => cases r

theorem choose₂ (e : Field t y) (h : ReadingTo i x t) : ReadingTo i x y :=
  .swap (.choose e (.swap h))

/-- Transfer the string reading without assuming that a pair of neighboring
    signs is a direct subterm. The two endpoints are the unconsumed signs. -/
private theorem transfer {A D : Reading.Word} (r : Reading.Reads A D)
    (ha : a.map bit = A) (hb : b.map bit = D)
    (l : Spells x (a ++ .plus (some i) :: z))
    (k : Spells y (b ++ [.minus])) : ReadingTo i x y := by
  induction r generalizing a b x y with
  | nil =>
    simp at ha hb
    subst a b
    obtain ⟨_,e,_⟩ := Spells.popP l
    exact .choose e (choose₂ k.stop .stop)
  | left r ih =>
    cases a with
    | nil => contradiction
    | cons s a =>
      cases s with
      | minus => simp [bit] at ha
      | plus j =>
        obtain ⟨_,e,h⟩ := Spells.popP l
        exact .choose e (.discard (ih (List.cons.inj ha).2 hb h k))
  | right r ih =>
    cases b with
    | nil => contradiction
    | cons s b =>
      cases s with
      | minus => simp [bit] at hb
      | plus j =>
        obtain ⟨_,e,h⟩ := Spells.popP k
        exact .swap (.choose e (.discard (.swap (ih ha (List.cons.inj hb).2 l h))))
  | pair s _ ih =>
    cases a with
    | nil => contradiction
    | cons va a =>
      cases b with
      | nil => contradiction
      | cons vb b =>
        have ea := (List.cons.inj ha).2
        have eb := (List.cons.inj hb).2
        cases s <;> cases va <;> cases vb <;> simp [bit] at ha hb
        · obtain ⟨_,e,h⟩ := Spells.popN l (by simp)
          obtain ⟨_,g,j⟩ := Spells.popP k
          exact .choose e (.swap (.choose g (.pair h.active (.swap (ih ea eb h j)))))
        · obtain ⟨_,e,h⟩ := Spells.popP l
          obtain ⟨_,g,j⟩ := Spells.popN k (by simp)
          exact .choose e (choose₂ g (.pair j.active (ih ea eb h j)))

def Accepts (i : Nat) (w : Word) : Prop :=
  ∃ a b z : Word, w = a ++ .plus (some i) :: z ∧ w = b ++ [.minus] ∧
    Reading.Reads (a.map bit) (b.map bit)

theorem Spells.reading (s : Spells t w) (h : Accepts i w) : ReadingTo i t t := by
  obtain ⟨a,b,z,ha,hb,r⟩ := h
  exact transfer (z := z) r rfl rfl (ha ▸ s) (hb ▸ s)

theorem Spells.witness (s : Spells t w) (nt : Normal t) (h : Accepts i w) :
    Witness i (G ⬝ t) :=
  from_launch nt (s.reading h)

end G3.Supply
