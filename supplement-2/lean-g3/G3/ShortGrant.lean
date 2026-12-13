import G3.Private

/-!
# The short grant entrance

If the two initial origins survive, one path has at most two available
positives before its negative run. The other path is too short to pay
that run before it needs a third positive of its own. This works even
when a path stops just before the final sign of a dummy.
-/
namespace G3.Lineage
open Supply

variable {i j L m n : Nat} {x y w : Word}

def BFront (i : Nat) (w : Word) : Prop :=
  w = [.plus none,.minus,.minus] ∨
    ∃ head tail : Word, w = head ++ tail ∧ head.length ≤ 7 ∧ 3 ≤ negatives head ∧
      .plus (some i) ∉ head

theorem BFront.dummy (i : Nat) : BFront i [.plus none,.minus,.minus] := .inl rfl

private theorem counts (w : Word) :
    (w.map bit).count false = negatives w ∧
    (w.map bit).count true + negatives w = w.length := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons s w ih =>
    cases s <;> simp [bit,negatives] at ih ⊢ <;> omega

private theorem pays {a b : Reading.Word} (h : Reading.Reads a b) :
    a.count false ≤ b.count true := by
  induction h with
  | nil => simp
  | left _ ih | right _ ih => simp at ih ⊢ <;> omega
  | pair s _ ih => cases s <;> simp at ih ⊢ <;> omega

private def Obstacle (m n : Nat) (w : Reading.Word) :=
  ∃ h t : Reading.Word, w = h ++ t ∧ m ≤ h.count false ∧ h.count true ≤ n

private theorem conflict {a b : Reading.Word} (h : Reading.Reads a b)
    (ha : Obstacle (m+1) n a) (hb : Obstacle (n+1) m b ∨ b.count true ≤ m) : False := by
  obtain ⟨u,x,rfl,hu,bu⟩ := ha
  rcases hb with ⟨v,y,rfl,hv,bv⟩ | short
  · rcases h.cut with ⟨p,q,rfl,r,_⟩ | ⟨p,q,rfl,r,_⟩
    · have := pays r
      rw [List.count_append] at bv
      omega
    · have := pays r.swap
      rw [List.count_append] at bu
      omega
  · have := pays h
    rw [List.count_append] at this
    omega

private def Shield (i m n : Nat) (w : Word) :=
  ∃ h t : Word, w = h ++ t ∧ .plus (some i) ∉ h ∧
    (h.map bit).count true ≤ n ∧ (m ≤ (h.map bit).count false ∨ t = [])

private theorem Shield.mark {z : Word} (h : Shield i m n (x ++ .plus (some i) :: z)) :
    Obstacle m n (x.map bit) := by
  obtain ⟨u,v,e,absent,low,big⟩ := h
  have count : m ≤ (u.map bit).count false := by
    rcases big with ok | rfl
    · exact ok
    · rw [List.append_nil] at e
      rw [← e] at absent
      simp at absent
  have split : ∃ a, x = u ++ a := by
    rcases List.append_eq_append_iff.mp e with ⟨a,ea,h⟩ | ⟨a,ea,_⟩
    · cases a with
      | nil => exact ⟨[],by simpa using ea.symm⟩
      | cons s a =>
        have := (List.cons.inj h).1
        subst s
        rw [ea] at absent
        simp at absent
    · exact ⟨a,ea⟩
  obtain ⟨a,rfl⟩ := split
  exact ⟨_,_,List.map_append,count,low⟩

private theorem Shield.final (h : Shield i m n (x ++ [.minus])) :
    Obstacle m n (x.map bit) ∨ (x.map bit).count true ≤ n := by
  obtain ⟨u,v,e,_,low,big⟩ := h
  rcases List.append_eq_append_iff.mp e with ⟨a,ea,_⟩ | ⟨a,ea,endEq⟩
  · rw [ea,List.map_append,List.count_append] at low
    exact .inr (by omega)
  · rcases big with ok | rfl
    · subst x
      exact .inl ⟨_,_,List.map_append,ok,low⟩
    · simp at endEq

private theorem BFront.shield (h : BFront i w) : Shield i 3 4 w := by
  rcases h with rfl | ⟨head,tail,rfl,size,big,miss⟩
  · exact ⟨[.plus none,.minus,.minus],[],rfl,by simp,by decide,.inr rfl⟩
  · obtain ⟨x,y⟩ := counts head
    exact ⟨head,tail,rfl,miss,by omega,.inl (by omega)⟩

private theorem short_shield (hj : j ≤ 2) (hl : 5 ≤ L) :
    Shield i 5 2 (padded j (List.replicate L .minus ++ y)) := by
  refine ⟨padded j (List.replicate L .minus),y,by simp [padded],by simp [padded],?_,.inl ?_⟩
  · simpa [padded,bit,List.count_replicate] using hj
  · simpa [padded,bit,List.count_replicate] using hl

private theorem impossible (a : Shield i (m+1) n x) (b : Shield i (n+1) m y) :
    ¬ AcceptsFrom i x y := by
  rintro ⟨u,v,z,rfl,rfl,h⟩
  exact conflict h a.mark b.final

/-- The continuation of the short grant is arbitrary. It can be the
terminal dummy, a real lock and its successors, or an empty suffix. -/
theorem b_excludes (front : BFront i x) (hj : j ≤ 2) (hl : 5 ≤ L) :
    ¬ AcceptsFrom i x (padded j (List.replicate L .minus ++ y)) ∧
    ¬ AcceptsFrom i (padded j (List.replicate L .minus ++ y)) x :=
  ⟨impossible front.shield (short_shield hj hl),impossible (short_shield hj hl) front.shield⟩

private theorem first_four {u : Reading.Word} (h : Reading.Lock u) :
    (u.take 4).count false = 2 := by
  obtain ⟨paired,len⟩ := h
  cases paired with
  | nil => contradiction
  | cons s p =>
    cases p with
    | nil => simp at len
    | cons t p => cases s <;> cases t <;> rfl

/-- A real lock only needs the first four signs after the prelude.
Everything following those four can include arbitrary marks. -/
theorem BFront.lock (h : Reading.Lock (w.map bit)) (absent : .plus (some i) ∉ w.take 4)
    (tail : Word) : BFront i (.plus none :: .minus :: (w ++ tail)) := by
  have neg : negatives (w.take 4) = 2 := by
    rw [← (counts _).1,List.map_take]
    exact first_four h
  refine .inr ⟨.plus none :: .minus :: w.take 4,w.drop 4 ++ tail,?_,?_,?_,?_⟩
  · simp [← List.append_assoc]
  · simp; omega
  · simp [negatives] at neg ⊢
    omega
  · simpa using absent

end G3.Lineage

