import G3.Packets

namespace G3.Packets
open Exclude Supply Menu Lineage

variable {x y z : Data}

theorem down_inj (n : Nat) (h : down n x = down n y) : x = y := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih (Data.minus.inj h)

theorem down_size (n : Nat) (x : Data) : sizeOf x + n ≤ sizeOf (down n x) := by
  induction n with
  | zero => simp [down]
  | succ n ih => simp only [down,Data.minus.sizeOf_spec]; omega

theorem spell_size (w : Word) (z : Data) : sizeOf z ≤ sizeOf (spell w z) := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons s w ih =>
    cases s with
    | minus =>
      change _ ≤ sizeOf (Data.minus (spell w z))
      rw [Data.minus.sizeOf_spec]; omega
    | plus j =>
      change _ ≤ sizeOf (Data.plus j (spell w z))
      rw [Data.plus.sizeOf_spec]; omega

namespace Program
variable {P : Program} {i : Nat} {t : Word × Data}

/-- Only a single unwrapped block or the right child of the stored
    wrapper is followed. No choice among descendants of a free menu. -/
def Direct (P : Program) (z x : Data) :=
  z = down P.k x ∨ ∃ r, z = .union r (down P.k x)

theorem Direct.unique (a : P.Direct z x) (b : P.Direct z y) : x = y := by
  rcases a with rfl | ⟨_,rfl⟩ <;> rcases b with h | ⟨_,h⟩
  · exact down_inj P.k h
  · cases h
  · cases h
  · exact down_inj P.k (Data.union.inj h).2

def Step (P : Program) (z : Data) (t : Word × Data) :=
  P.Body P.saved t.2 t.1 ∧ P.Direct z (spell t.1 t.2)

theorem Step.decrease (h : P.Step z t) : sizeOf t.2 < sizeOf z := by
  have s := spell_size t.1 t.2
  have a := down_size P.k (spell t.1 t.2)
  have pos : 0 < P.k := Nat.succ_pos _
  rcases h.2 with rfl | ⟨r,rfl⟩
  · omega
  · rw [Data.union.sizeOf_spec]; omega

open Classical in
noncomputable def future (P : Program) (z : Data) : Word :=
  if h : ∃ t, P.Step z t then
    front P.k h.choose.1 ++ P.future h.choose.2
  else if z = .stop then [] else P.endWord ++ [.minus]
termination_by sizeOf z
decreasing_by exact Step.decrease h.choose_spec

theorem future_stop (P : Program) : P.future .stop = [] := by
  rw [future]
  split
  · rename_i h
    obtain ⟨t,_,v⟩ := h
    rcases v with e | ⟨_,e⟩ <;> cases e
  · simp

theorem follow (s : P.Direct z x) (a : P.world.body x) :
    ∃ y w, P.Body P.saved y w ∧ x = spell w y ∧
      P.future z = front P.k w ++ P.future y := by
  obtain ⟨y,w,u,rfl⟩ := a
  have h : ∃ t, P.Step z t := ⟨(w,y),u,s⟩
  rw [future,dite_eq_left h]
  exact ⟨_,_,h.choose_spec.1,s.unique h.choose_spec.2,rfl⟩

/-- At an unavailable continuation the overestimate supplies a terminal
    packet. It can only create more word-level readings. -/
inductive Tail (P : Program) : Word → Prop
  | last : Tail P (P.endWord ++ [.minus])
  | more {w v : Word} : w ∈ P.ys → Tail P v → Tail P (front P.k w ++ v)

theorem future_tail (P : Program) (z : Data) (ne : z ≠ .stop) : P.Tail (P.future z) := by
  rw [future]
  split
  · rename_i h
    have sp := h.choose_spec
    rcases sp.1 with ⟨s,mem⟩ | ⟨e,q⟩
    · exact .more mem (future_tail P h.choose.2 (noStop s))
    · rw [e,q,future_stop,List.append_nil]
      simpa [endWord,front] using Tail.last (P := P)
  · simpa [ne] using Tail.last (P := P)
termination_by sizeOf z
decreasing_by exact Step.decrease sp

/-- Strengthen the maximal payment rule by retaining the actual saved
    wrapper in the premise for the paired case. -/
theorem top {I : Data → Prop} (e : Ends P.world I) (a : P.world.grant y)
    (s : Stored P.world z)
    (entry : ∀ x, P.Direct z x → P.world.body x → I (.union (down P.ell y) x)) :
    Valid P.world I (.union (up P.k (down P.ell y)) z) := by
  have aux : ∀ {h x}, Lock P.world h x →
      (z = down h x ∨ ∃ r, z = .union r (down h x)) →
      Wait P.world (Dest P.world I) h x (up P.k (down P.ell y)) := by
    intro h x l part
    refine .pay (.s a) (Nat.le_refl _) ?_
    intro j hj
    cases l with
    | restore r =>
      exact .inl (.short (.mk (.s a) (by change P.g + 1 + j ≤ P.g + 7 at hj; change j ≤ P.g + 7; omega)
        (by change P.g + 1 + j ≤ P.g + 7 at hj; change j ≤ P.g + 6; omega)) (e.stored r))
    | readBody r =>
      change P.k + j ≤ P.k at hj
      have : j = 0 := by omega
      subst j
      exact .inr (entry _ part r)
    | readGrant r =>
      exact .inr (e.two r a (by change P.g + 5 + j ≤ P.g + 7 at hj; omega))
  cases s with
  | free f => exact .inl (.mix (.token (.mk (.s a) (Nat.le_refl _) (Nat.le_refl _))) f)
  | bare l => exact .inr (.inl ⟨_,_,l.pos,l.exit e,.mix (aux l (.inl rfl)) .lock⟩)
  | wrapped r l =>
    exact .inr (.inl ⟨_,_,l.pos,l.exit e,
      .mix (aux l (.inr ⟨_,rfl⟩)) (.mix (.buffer r) .lock)⟩)

end Program
end G3.Packets
