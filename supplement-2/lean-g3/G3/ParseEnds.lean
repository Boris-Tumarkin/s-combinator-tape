import G3.ParseFrame

namespace G3.Encoding.Parse
open PacketRows
open Orbit (Machine)
open RowWord (pen last Q D)
open Vertical (roleA)
variable {m n : Nat} {M : Machine m n} {c : Chunk m n} {a : Token m n}

theorem Chunk.boundary (c : Chunk m n) (o : Option (Token m n)) :
    2 ≤ (c.strip o).width ∧
    pen (c.strip o) = (c.endPair.getD (fixed m n)).1 ∧
    last (c.strip o) = (c.endPair.getD (fixed m n)).2.1 := by
  have z : 2 ≤ c.base.width ∧
      pen c.base = (c.endPair.getD (fixed m n)).1 ∧
      last c.base = (c.endPair.getD (fixed m n)).2.1 := by
    unfold Chunk.base
    induction c.pairs with
    | nil => exact ⟨Nat.le_refl _,rfl,rfl⟩
    | cons p ps ih =>
      let t := ps.foldr prepend (endStrip c.endPair)
      have w : 2 ≤ t.width := ih.1
      refine ⟨by change 2 ≤ t.width+2; omega, ?_, ?_⟩
      · apply Eq.trans _ ih.2.1
        change (prepend p t).atPos (t.width+2-2) = t.atPos (t.width-2)
        rw [show t.width+2-2 = t.width-2+2 by omega]
        rfl
      · apply Eq.trans _ ih.2.2
        change (prepend p t).atPos (t.width+2-1) = t.atPos (t.width-1)
        rw [show t.width+2-1 = t.width-1+2 by omega]
        rfl
  cases o with
  | none => exact z
  | some h =>
    have w := z.1
    refine ⟨by change 2 ≤ c.base.width+1; omega, ?_, ?_⟩
    · apply Eq.trans _ z.2.1
      change (addHead h c.base).atPos (c.base.width+1-2) = c.base.atPos (c.base.width-2)
      rw [show c.base.width+1-2 = c.base.width-2+1 by omega]
      rfl
    · apply Eq.trans _ z.2.2
      change (addHead h c.base).atPos (c.base.width+1-1) = c.base.atPos (c.base.width-1)
      rw [show c.base.width+1-1 = c.base.width-1+1 by omega]
      rfl

theorem Chunk.terminal (M : Machine m n) (h : c.endPair = none) (o : Option (Token m n)) :
    Terminal M (c.strip o) := by
  change (pen (c.strip o)).A = _ ∧ (last (c.strip o)).B M = _
  rw [(c.boundary o).2.1,(c.boundary o).2.2,h]
  exact ⟨rfl,rfl⟩

private theorem end_role {o : Option (Token m n)} (s : Solid M (c.strip o)) :
    roleA (c.endPair.getD (fixed m n)).1.kind 0 = ((c.strip o).atPos 0).role := by
  obtain ⟨w,e,_⟩ := c.boundary o
  rw [← e,Token.role,s.head0,RowWord.pen,s.kind (by omega),s.kind s.pos]

theorem Chunk.d_end (h : c.Valid M) (head : HeaderOK M (some a))
    (s : Solid M (c.strip (some a))) :
    ∃ p, c.endPair = some p ∧ p.2.2 = none := by
  have e := end_role s
  change roleA (c.endPair.getD (fixed m n)).1.kind 0 = a.role at e
  rw [head.2.1] at e
  cases u : c.endPair with
  | none =>
    rw [u] at e
    have bad : roleA .F 0 = false := e
    contradiction
  | some p =>
    have t := (h.last p u).1.2.2.2.2.2.2.2
    rw [u] at e
    change roleA p.1.kind 0 = false at e
    simp [e] at t
    exact ⟨_,rfl,t⟩

theorem Chunk.q_end (h : c.Valid M) (s : Solid M (c.strip none)) :
    (c.endPair = none ∧ Terminal M (c.strip none) ∧ c.rest = []) ∨
    ∃ p a, c.endPair = some p ∧ p.2.2 = some a ∧ HeaderOK M (some a) ∧
      ∀ d : Chunk m n, Advances (c.strip none) (d.strip (some a)) := by
  cases u : c.endPair with
  | none => exact .inl ⟨rfl,Chunk.terminal M u none,h.done u⟩
  | some p =>
    have e : roleA p.1.kind 0 = true := by
      have t := end_role s
      rw [u] at t
      exact t.trans (Chunk.base_frame h).2
    have t := (h.last p u).1.2.2.2.2.2.2.2
    rw [ite_eq_left ⟨(h.last p u).2,e⟩] at t
    cases g : p.2.2 with
    | none => rw [g] at t; contradiction
    | some a =>
      rw [g] at t
      obtain ⟨l,r,b,k⟩ := t
      refine .inr ⟨p,a,rfl,g,⟨l,r,b⟩,?_⟩
      intro d
      change (last (c.strip none)).kind.Next a.kind
      rw [(c.boundary none).2.2,u]
      change p.2.1.kind.Next a.kind
      rw [← (h.last p u).1.2.2.2.2.2.1.1]
      exact k

end G3.Encoding.Parse
