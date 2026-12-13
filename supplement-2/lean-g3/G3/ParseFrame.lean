import G3.Parse
import G3.RowExit
import G3.SeamsFrame

namespace G3.Encoding.Parse
open PacketRows
open Orbit (Machine Config)
open RowWord (pen last Q D)
variable {m n : Nat} {M : Machine m n} {c : Chunk m n} {o : Option (Token m n)}

private theorem allowed_shape {p : Packet m n} (h : Allowed M p) :
    p.1.shape ≠ .last ∧ p.2.1.shape ≠ .header := by
  obtain ⟨_,_,_,r,_,⟨_,e⟩,_⟩ := h
  have a : p.1.shape ≠ .last := by intro t; rw [Token.role,t] at r; contradiction
  refine ⟨a,?_⟩
  intro t
  rw [Token.src,t,Token.dst] at e
  cases z : p.1.shape <;> simp [z] at e
  · split at e <;> contradiction
  · contradiction

private theorem two {p : Packet m n} (h : Allowed M p) (f : p.2.1.shape = .last) :
    Frame M (endStrip (some p)) ∧ Q (endStrip (some p)) := by
  obtain ⟨a,b⟩ := allowed_shape h
  obtain ⟨_,l,r,x,y,g,e,_⟩ := h
  refine ⟨⟨Nat.succ_pos _,?_,?_,?_,?_,?_⟩,x⟩
  · intro i hi
    change i < 2 at hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl|rfl
    · exact l
    · exact r
  · intro i hi
    change i < 2 at hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl|rfl
    · intro t; exact False.elim (by change p.1.role = false at t; rw [x] at t; contradiction)
    · exact fun _ => iff_of_false b (by decide)
  · intro i hi
    change i < 2 at hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl|rfl
    · exact iff_of_false a (by change 1 ≠ 2; decide)
    · exact iff_of_true f rfl
  · intro i hi
    change i+1 < 2 at hi
    have : i = 0 := by omega
    subst i
    change p.2.1.role = !p.1.role
    rw [x,y]
    rfl
  · intro i hi _
    change i+1 < 2 at hi
    have : i = 0 := by omega
    subst i
    exact ⟨g,e⟩

private theorem bottom (M : Machine m n) :
    Frame M (endStrip none) ∧ Q (endStrip (m := m) (n := n) none) := by
  refine ⟨⟨Nat.succ_pos _,?_,?_,?_,?_,?_⟩,rfl⟩
  · intro i hi
    change i < 2 at hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl|rfl <;> exact True.intro
  · intro i hi
    change i < 2 at hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl|rfl
    · exact fun t => False.elim (by change true = false at t; contradiction)
    · exact fun _ => iff_of_false (by change Shape.last ≠ .header; decide) (by decide)
  · intro i hi
    change i < 2 at hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl|rfl
    · exact iff_of_false (by change Shape.pen ≠ .last; decide) (by change 1 ≠ 2; decide)
    · exact iff_of_true rfl rfl
  · intro i hi
    change i+1 < 2 at hi
    have : i = 0 := by omega
    subst i
    rfl
  · intro i hi _
    change i+1 < 2 at hi
    have : i = 0 := by omega
    subst i
    exact ⟨⟨rfl,rfl⟩,rfl⟩

private theorem extend {p : Packet m n} {z : Strip m n} (h : Allowed M p)
    (f : p.2.1.shape ≠ .last) (s : Frame M z) (q : Q z) :
    Frame M (prepend p z) ∧ Q (prepend p z) := by
  obtain ⟨a,b⟩ := allowed_shape h
  obtain ⟨_,l,r,x,y,g,e,_⟩ := h
  have w := s.pos
  unfold Q at q
  refine ⟨⟨Nat.succ_pos _,?_,?_,?_,?_,?_⟩,x⟩
  · rintro (_|(_|i)) hi
    · exact l
    · exact r
    · exact s.legal i (by change i+2 < z.width+2 at hi; omega)
  · rintro (_|(_|i)) hi t
    · exact False.elim (by change p.1.role = false at t; rw [x] at t; contradiction)
    · exact iff_of_false b (by decide)
    · change (z.atPos i).role = false at t
      have u := s.head i (by change i+2 < z.width+2 at hi; omega) t
      have nz : i ≠ 0 := fun k => by subst i; rw [q] at t; contradiction
      exact iff_of_false (fun h => nz (u.mp h)) (by omega)
  · rintro (_|(_|i)) hi
    · exact iff_of_false a (by change 1 ≠ z.width+2; omega)
    · exact iff_of_false f (by change 2 ≠ z.width+2; omega)
    · change (z.atPos i).shape = .last ↔ i+2+1 = z.width+2
      rw [s.last _ (by change i+2 < z.width+2 at hi; omega)]
      omega
  · rintro (_|(_|i)) hi
    · change p.2.1.role = !p.1.role
      rw [x,y]; rfl
    · change (z.atPos 0).role = !p.2.1.role
      rw [q,y]; rfl
    · exact s.flip i (by change i+2+1 < z.width+2 at hi; omega)
  · rintro (_|(_|i)) hi t
    · exact ⟨g,e⟩
    · change p.2.1.role = true at t; rw [y] at t; contradiction
    · exact s.packet i (by change i+2+1 < z.width+2 at hi; omega) t

theorem Chunk.base_frame (h : c.Valid M) : Frame M c.base ∧ Q c.base := by
  have r : Frame M (endStrip c.endPair) ∧ Q (endStrip c.endPair) := by
    cases e : c.endPair with
    | none => exact bottom M
    | some p =>
      obtain ⟨u,v⟩ := h.last p e
      exact two u v
  have a := h.ordinary
  unfold Chunk.base
  generalize c.pairs = ps at a ⊢
  induction ps with
  | nil => exact r
  | cons p ps ih =>
    have t := a p (.head _)
    exact extend t.1 t.2.1 (ih (fun _ k => a _ (.tail _ k))).1
      (ih (fun _ k => a _ (.tail _ k))).2

theorem Chunk.frame (h : c.Valid M) (head : HeaderOK M o) : Frame M (c.strip o) := by
  obtain ⟨s,q⟩ := Chunk.base_frame h
  cases o with
  | none => exact s
  | some t =>
    obtain ⟨l,r,e⟩ := head
    have w := s.pos
    unfold Q at q
    refine ⟨Nat.succ_pos _,?_,?_,?_,?_,?_⟩
    · rintro (_|i) hi
      · exact l
      · exact s.legal i (Nat.lt_of_succ_lt_succ hi)
    · rintro (_|i) hi y
      · exact iff_of_true e rfl
      · have ne : i ≠ 0 := by
          change (c.base.atPos i).role = false at y
          intro z; subst i; rw [q] at y; contradiction
        exact iff_of_false (fun b => ne ((s.head _ (Nat.lt_of_succ_lt_succ hi) y).mp b))
          (by omega)
    · rintro (_|i) hi
      · exact iff_of_false (by change t.shape ≠ .last; rw [e]; decide)
          (by change 1 ≠ c.base.width+1; omega)
      · change (c.base.atPos i).shape = .last ↔ i+1+1 = c.base.width+1
        rw [s.last i (Nat.lt_of_succ_lt_succ hi)]
        omega
    · rintro (_|i) hi
      · change (c.base.atPos 0).role = !t.role
        rw [q,r]; rfl
      · exact s.flip _ (Nat.lt_of_succ_lt_succ hi)
    · rintro (_|i) hi y
      · change t.role = true at y; rw [r] at y; contradiction
      · exact s.packet _ (Nat.lt_of_succ_lt_succ hi) y

end G3.Encoding.Parse
