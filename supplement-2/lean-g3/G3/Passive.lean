import G3.Exclude
namespace G3.Exclude
open STape STape.Tm
variable {i n : Nat} {x y z t w f : Tm}

theorem sO : Sealed O := ⟨nO,rfl⟩
theorem sTag (j : Nat) : Sealed (tag j) := ⟨nTag j,rfl⟩
theorem sActor (j : Option Nat) : Sealed (actor j) := by
  cases j
  · exact sO
  · exact sTag _
theorem sM (su : Sealed x) (nt : Normal t) : Sealed (M x t) :=
  ⟨nM su.norm nt,by simp [M,br,pair,su.large]⟩

def D (x : Tm) := pair S x
theorem sD (s : Sealed x) : Sealed (D x) := rightSeal .leaf s

inductive Wrap (t : Tm) : Tm → Prop
| self : Wrap t t
| d {a} : Wrap t a → Wrap t (D a)

/-- The spare from O only reflects its own negative. -/
theorem spin (nt : Normal t) (hz : Sealed z) (sw : Wrap (neg t) z) :
    Clear i n (z ⬝ z) := by
  induction n generalizing z with
  | zero => exact clear_zero
  | succ n ih =>
    suffices ∀ f, Wrap (neg t) f → Normal f → Clear i (n+1) (f ⬝ z) from
      this _ sw hz.norm
    intro f h
    induction h with
    | self => exact fun _ => negative nt hz (ih (sD hz) (.d sw))
    | @d a h k =>
      intro nf
      have s : Sealed a := by
        have aux : ∀ p, Wrap (neg t) p → Sealed p := by
          intro p hp
          induction hp with
          | self => exact sNeg nt
          | d _ r => exact sD r
        exact aux _ h
      exact root' .leaf nf.right hz.norm d_miss
        (split_blocked (.inr (s.blocks hz.norm hz.large))
          (quiet (.one hz.norm)) (k nf.right))

theorem passive_O (nz : Normal z) (req : Clear i n (z ⬝ br z)) :
    Clear i (n+1) (O ⬝ z) := by
  have q : Sealed (M G G) := ⟨nM nG nG,rfl⟩
  apply e_step q.norm nz
  have h : Fails (M G G ⬝ br z) := by
    have h' : Fails (neg z ⬝ neg z) := (sNeg nz).blocks (nNeg nz) rfl
    exact (lemma4_step (Step.root _ _ _)).mpr h'
  apply split_blocked (.inl h) _ req
  apply root' (.one nG) (.one nG) (.one nz)
  · rintro ⟨_,_,e⟩; cases e
  exact spin nz (sNeg nz) .self

theorem tower_quiet (j : Nat) (nz : Normal z) : Clear i n (tower j ⬝ z) := by
  cases j with
  | zero => exact quiet (.one nz)
  | succ j => exact quiet (.two (nTower j) nz)

theorem passive_tag (j : Nat) (nz : Normal z) (large : inQ z = true)
    (req : Clear i n (z ⬝ br z)) : Clear i (n+1) (tag j ⬝ z) := by
  apply root nO (nTower j) nz
  · rintro ⟨_,_,e⟩; cases e
  exact split_blocked (.inl (sO.blocks nz large)) (passive_O nz req).down (tower_quiet j nz)

theorem passive_actor (j : Option Nat) (nz : Normal z) (large : inQ z = true)
    (req : Clear i n (z ⬝ br z)) : Clear i (n+1) (actor j ⬝ z) := by
  cases j with
  | none => exact passive_O nz req
  | some j => exact passive_tag j nz large req

theorem safe_M (su : Sealed x) (nt : Normal t) (nz : Normal z)
    (miss : ¬ Match i (M x t ⬝ z)) (h : Clear i n (x ⬝ pair t z))
    (k : Clear i n (z ⬝ pair t z)) : Clear i (n+1) (M x t ⬝ z) :=
  m_step su.norm nt nz miss su.noBracket
    (split_blocked (.inl (su.blocks (.two nt nz) rfl)) h k)

theorem safe_join (sx : Sealed x) (sy : Sealed y) (nz : Normal z)
    (large : inQ z = true) (h : Clear i n (x ⬝ z)) (k : Clear i n (y ⬝ z)) :
    Clear i (n+1) (pair x y ⬝ z) := by
  apply root sx.norm sy.norm nz
  · rintro ⟨_,_,e⟩
    exact sx.noBracket (Tm.app.inj (Tm.app.inj (Tm.app.inj e).1).1).2
  exact split_blocked (.inl (sx.blocks nz large)) h k

theorem safe_wrap (sx : Sealed x) (nw : Normal w) (nz : Normal z)
    (large : inQ z = true) (h : Clear i n (x ⬝ z)) :
    Clear i (n+1) (pair x (br w) ⬝ z) := by
  apply root sx.norm (.one nw) nz
  · rintro ⟨_,_,e⟩
    exact sx.noBracket (Tm.app.inj (Tm.app.inj (Tm.app.inj e).1).1).2
  exact split_blocked (.inl (sx.blocks nz large)) h (quiet (.two nw nz))

theorem safe_D (sx : Sealed x) (nz : Normal z) (large : inQ z = true)
    (h : Clear i n (x ⬝ z)) : Clear i (n+1) (D x ⬝ z) :=
  root .leaf sx.norm nz d_miss
    (split_blocked (.inr (sx.blocks nz large)) (quiet (.one nz)) h)

end G3.Exclude
