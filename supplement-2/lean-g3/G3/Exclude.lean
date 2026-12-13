import G3.Observation

/- Local rules in the direction required for soundness. Each statement is
   about *all* individual histories, including intermediate computations. -/
namespace G3.Exclude
open STape STape.Tm
variable {i n : Nat} {l r x y z u v f t a b c : Tm}

def Clear (i : Nat) : Nat → Tm → Prop
  | 0, _ => True
  | n+1, x => ¬ Enabled (Match i) x ∧ ∀ y, IStep x y → Clear i n y

theorem all_clear (h : ∀ n, Clear i n x) (r : IRed x y) : ¬ Enabled (Match i) y := by
  induction r with
  | refl => exact (h 1).1
  | head e _ ih => exact ih (fun n => (h (n+1)).2 _ e)

theorem clear_zero : Clear i 0 x := trivial

theorem Clear.down (h : Clear i (n+1) x) : Clear i n x := by
  induction n generalizing x with
  | zero => exact clear_zero
  | succ n ih => exact ⟨h.1,fun y e => ih (h.2 y e)⟩

theorem quiet (h : Normal x) : Clear i n x := by
  cases n with
  | zero => exact clear_zero
  | succ n =>
    refine ⟨?_, fun y e => (h.no_istep y e).elim⟩
    rintro ⟨p,u,e,_⟩
    exact h.no_istep _ e.istep

theorem top_exclusion (nx : Normal x) (ny : Normal y) (miss : ¬ Match i (x ⬝ y)) :
    ¬ Enabled (Match i) (x ⬝ y) := by
  rintro ⟨p,u,h,e⟩
  cases h with
  | root => exact miss e
  | left _ s => exact nx.no_istep _ s.istep
  | right _ s => exact ny.no_istep _ s.istep

theorem root (na : Normal a) (nb : Normal b) (nz : Normal z)
    (miss : ¬ Match i (pair a b ⬝ z)) (k : Clear i n (a ⬝ z ⬝ (b ⬝ z))) :
    Clear i (n+1) (pair a b ⬝ z) := by
  refine ⟨top_exclusion (.two na nb) nz miss, ?_⟩
  intro _ h
  cases h with
  | root => exact k
  | left _ e => exact ((Normal.two na nb).no_istep _ e).elim
  | right _ e => exact (nz.no_istep _ e).elim

theorem root' (na : Normal a) (nb : Normal b) (nz : Normal z)
    (miss : ¬ Match i (pair a b ⬝ z)) (k : Clear i n (a ⬝ z ⬝ (b ⬝ z))) :
    Clear i n (pair a b ⬝ z) := (root na nb nz miss k).down

theorem split_blocked (f : Fails l ∨ Fails r)
    (hl : Clear i n l) (hr : Clear i n r) : Clear i n (l ⬝ r) := by
  induction n generalizing l r with
  | zero => exact clear_zero
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · rintro ⟨p,u,h,e⟩
      cases h with
      | root a b c =>
        exact f.elim (fun v => v.not_normal (.two a b)) (fun v => v.not_normal c)
      | left _ h => exact hl.1 ⟨_,_,h,e⟩
      | right _ h => exact hr.1 ⟨_,_,h,e⟩
    · intro u h
      cases h with
      | root a b c =>
        exact (f.elim (fun v => v.not_normal (.two a b)) (fun v => v.not_normal c)).elim
      | left _ e =>
        exact ih (f.imp_left fun v => v.ired (.single e)) (hl.2 _ e) hr.down
      | right _ e =>
        exact ih (f.imp_right fun v => v.ired (.single e)) hl.down (hr.2 _ e)

/-- Exactly one reducible left branch with a normal waiting argument. -/
theorem left_step (na : Normal a) (nb : Normal b) (nz : Normal z) (nr : Normal r)
    (miss : ¬ Match i (pair a b ⬝ z)) (k : Clear i n (a ⬝ z ⬝ (b ⬝ z) ⬝ r)) :
    Clear i n (pair a b ⬝ z ⬝ r) := by
  apply Clear.down
  refine ⟨?_, ?_⟩
  · rintro ⟨p,u,h,e⟩
    cases h with
    | left _ h => exact top_exclusion (.two na nb) nz miss ⟨_,_,h,e⟩
    | right _ h => exact nr.no_istep _ h.istep
  · intro _ h
    cases h with
    | left _ h =>
      cases h with
      | root => exact k
      | left _ e => exact ((Normal.two na nb).no_istep _ e).elim
      | right _ e => exact (nz.no_istep _ e).elim
    | right _ h => exact (nr.no_istep _ h).elim

structure Sealed (x : Tm) : Prop where
  norm : Normal x
  closed : isSealed x = true

theorem Sealed.large (s : Sealed x) : inQ x = true := sealed_inQ x s.closed
theorem Sealed.blocks (s : Sealed x) (n : Normal y) (h : inQ y = true) :
    Fails (x ⬝ y) := lemma1_sealed s.norm n s.closed h

theorem Sealed.noBracket (s : Sealed x) : x ≠ br t := by
  rintro rfl
  exact Bool.noConfusion s.closed

theorem join (s : Sealed x) (ny : Normal y) : Sealed (pair x y) :=
  ⟨.two s.norm ny, by simp [pair,s.large]⟩
theorem rightSeal (nx : Normal x) (s : Sealed y) : Sealed (pair x y) :=
  ⟨.two nx s.norm, by simp [pair,s.closed]⟩

theorem m_step (nu : Normal u) (nt : Normal t) (nz : Normal z)
    (miss : ¬ Match i (M u t ⬝ z)) (ne : u ≠ br (tag i))
    (k : Clear i n (u ⬝ pair t z ⬝ (z ⬝ pair t z))) :
    Clear i (n+1) (M u t ⬝ z) := by
  apply root (.one nu) (.one nt) nz miss
  apply root' nu nz (.two nt nz) _ k
  rintro ⟨a,b,e⟩
  exact ne (Tm.app.inj (Tm.app.inj (Tm.app.inj e).1).1).2

theorem e_step (nu : Normal u) (nz : Normal z)
    (k : Clear i n (u ⬝ br z ⬝ (z ⬝ br z))) :
    Clear i (n+1) (E u ⬝ z) := by
  apply root (.one nu) .leaf nz
  · rintro ⟨a,b,e⟩; cases e
  apply root' nu nz (.one nz) _ k
  rintro ⟨a,b,e⟩; cases e

theorem g_blocks (s : Sealed z) : Fails (G ⬝ z) :=
  lemma1_bad nG s.norm rfl s.closed

theorem g_reflect (s : Sealed z) (k : Clear i n (pair S z ⬝ pair S z)) :
    Clear i (n+1) (G ⬝ z) := by
  apply root (.one .leaf) (.one .leaf) s.norm _ k
  rintro ⟨a,b,e⟩; cases e

theorem d_miss : ¬ Match i (pair S x ⬝ z) := by rintro ⟨a,b,e⟩; cases e

theorem negative (nt : Normal t) (s : Sealed z)
    (k : Clear i n (pair S z ⬝ pair S z)) : Clear i (n+1) (neg t ⬝ z) := by
  apply root nG (.one nt) s.norm
  · rintro ⟨a,b,e⟩; cases e
  exact split_blocked (.inl (g_blocks s)) (g_reflect s k).down (quiet (.two nt s.norm))

theorem sNeg (h : Normal t) : Sealed (neg t) := ⟨nNeg h,rfl⟩

/-- Exact reduction of F(t) applied to [w], including both blocked g returns. -/
theorem open_step (st : Sealed t) (sw : Sealed w)
    (k : Clear i n (w ⬝ pair t (br w))) : Clear i (n+1) (neg t ⬝ br w) := by
  let c := br w
  let g := pair S c
  let e := pair t c
  have nc : Normal c := .one sw.norm
  have ng : Normal g := .two .leaf nc
  have se : Sealed e := join st nc
  have nw : Fails (w ⬝ e) := sw.blocks se.norm rfl
  have ret : Clear i n (g ⬝ e) :=
    root' .leaf nc se.norm d_miss (quiet (.two se.norm (.two sw.norm se.norm)))
  have missG : ¬ Match i (G ⬝ c) := by rintro ⟨a,b,eq⟩; cases eq
  have miss1 : ¬ Match i (pair g (pair w g) ⬝ e) := by
    rintro ⟨a,b,eq⟩
    have bad : g = br (tag i) := (Tm.app.inj (Tm.app.inj (Tm.app.inj eq).1).1).2
    exact Tm.noConfusion (Tm.app.inj bad).1
  have miss2 : ¬ Match i (pair w g ⬝ e) := by
    rintro ⟨a,b,eq⟩
    exact sw.noBracket (Tm.app.inj (Tm.app.inj (Tm.app.inj eq).1).1).2
  apply root nG (.one st.norm) nc
  · rintro ⟨a,b,eq⟩; cases eq
  apply left_step (.one .leaf) (.one .leaf) nc se.norm missG
  apply left_step .leaf nc ng se.norm d_miss
  apply root' ng (.two sw.norm ng) se.norm miss1
  apply split_blocked (.inr ((join sw ng).blocks se.norm rfl)) ret
  exact root' sw.norm ng se.norm miss2 (split_blocked (.inl nw) k ret)

end G3.Exclude
