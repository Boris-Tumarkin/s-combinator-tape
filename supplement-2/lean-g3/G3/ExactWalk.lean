import G3.Halting

/-!
# A single descent through the represented word

Each step inspects a bounded part of the current node and recurses on
one proper subtree. The fixed G test looks at five leaves. There is no
test on the length of a tower or on the contents of a saved term.
-/
namespace G3.WithTail
open STape STape.Tm Supply Exclude

private def bracket : Tm → Bool
  | S ⬝ _ => true
  | _ => false

private def more (r : Reading.Word × Nat) : Reading.Word × Nat :=
  (r.1, r.2+1)

private def put (s : Bool) (r : Reading.Word × Nat) : Reading.Word × Nat :=
  (s :: r.1, r.2+1)

/-- The second component counts visits, including the last node. -/
def visit : Tm → Reading.Word × Nat
  | S ⬝ l ⬝ (S ⬝ y) =>
      if l = G then put false (visit y)
      else if bracket l then put true (visit y)
      else more (visit l)
  | S ⬝ _ ⬝ r => more (visit r)
  | _ => ([],1)

def walk (t : Tm) : Reading.Word := (visit t).1
def cost (t : Tm) : Nat := (visit t).2

variable {c : Config} {t l r w' : Tm} {z x : Data} {w : Word}

private theorem shape (s : Sealed t) : ∃ a b, t = pair a b := by
  cases s.norm with
  | leaf => exact Bool.noConfusion s.closed
  | one => exact Bool.noConfusion s.closed
  | two => exact ⟨_,_,rfl⟩

private theorem left_wrap (h : Sealed t) : walk (pair t (br w')) = walk t := by
  have ne : t ≠ G := by
    intro he
    rw [he] at h
    exact Bool.noConfusion h.closed
  have miss : bracket t = false := by
    obtain ⟨a,b,rfl⟩ := shape h
    rfl
  simp only [walk, pair, br, visit, ite_eq_right ne, miss, Bool.false_eq_true, ite_false, more]

private theorem right_merge (h : Sealed r) : walk (pair l r) = walk r := by
  obtain ⟨a,b,rfl⟩ := shape h
  rfl

private def Viewed (c : Config) (bits : Reading.Word) (z : Data) : Prop :=
    match z with
    | .stop => bits = []
    | .minus p => ∃ a, Rep c a p ∧ bits = false :: walk a
    | .plus _ p => ∃ a, Rep c a p ∧ bits = true :: walk a
    | .union _ q => ∃ a, Rep c a q ∧ bits = walk a
    | _ => True

private theorem view (h : Rep c t z) : Viewed c (walk t) z := by
  induction h with
  | bot => rfl
  | o | tag8 | reserve | wr => trivial
  | neg h => exact ⟨_,h,rfl⟩
  | pos h => exact ⟨_,h,rfl⟩
  | merge _ h => exact ⟨_,h,right_merge h.sealedVal⟩
  | wrap h _ ih => rw [left_wrap h.sealedVal]; exact ih
  | d h ih => unfold D; rw [right_merge h.sealedVal]; exact ih

theorem walk_stop (h : Rep c t .stop) : walk t = [] := view h

private theorem one_sign {s : Sign} (h : Rep c t ((Letter.sign s).add z)) :
    ∃ a, Rep c a z ∧ walk t = bit s :: walk a := by
  cases s <;> exact view h

theorem walk_spell (h : Rep c t (Packets.spell w z)) :
    ∃ a, Rep c a z ∧ walk t = w.map Supply.bit ++ walk a := by
  induction w generalizing t with
  | nil => exact ⟨_,h,rfl⟩
  | cons s w ih =>
    obtain ⟨u,r,eq⟩ := one_sign (s := s) (z := Packets.spell w z) h
    obtain ⟨a,r',e⟩ := ih r
    exact ⟨a,r',by rw [eq,e]; rfl⟩

private theorem walk_front {n : Nat} (h : Rep c t (Menu.down n x)) :
    ∃ a, Rep c a x ∧ walk t = Reading.run n false ++ walk a := by
  induction n generalizing t with
  | zero => exact ⟨_,h,rfl⟩
  | succ n ih =>
    obtain ⟨u,r,eq⟩ := one_sign (s := .minus) (z := Menu.down n x) h
    obtain ⟨a,r',e⟩ := ih r
    exact ⟨a,r',by rw [eq,e]; rfl⟩

theorem walk_direct {P : Packets.Program} (h : Rep c t z) (d : P.Direct z x) :
    ∃ a, Rep c a x ∧ walk t = Reading.run P.k false ++ walk a := by
  rcases d with rfl | ⟨q,rfl⟩
  · exact walk_front h
  · have cut : ∃ a, Rep c a (Menu.down P.k x) ∧ walk t = walk a := view h
    obtain ⟨u,r,eq⟩ := cut
    rw [eq]
    exact walk_front r

/-- A visit emits at most one bit and moves to one proper subtree.
The last visit emits nothing, even on an ill-formed input. -/
theorem visit_bounds (t : Tm) :
    (walk t).length < cost t ∧ cost t ≤ t.leaves := by
  unfold walk cost
  induction t using visit.induct with
  | case1 y ih =>
    rw [visit]
    simp only [ite_true,put,leaves,List.length_cons]
    omega
  | case2 l y ne yes ih =>
    rw [visit]
    simp only [ite_eq_right ne,yes,ite_true,put,leaves,List.length_cons]
    omega
  | case3 l y ne no ih =>
    rw [visit]
    simp only [ite_eq_right ne,ite_eq_right no,more,leaves]
    omega
  | case4 l r hr ih =>
    rw [visit]
    · simp only [more,leaves]
      omega
    · exact hr
  | case5 t h₁ h =>
    rw [visit]
    · exact ⟨Nat.zero_lt_one,leaves_pos t⟩
    · exact h₁
    · exact h

theorem cost_le_leaves (t : Tm) : cost t ≤ t.leaves := (visit_bounds t).2

end G3.WithTail
