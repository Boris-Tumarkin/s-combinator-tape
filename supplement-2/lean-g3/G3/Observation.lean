import G3.Realize
import G3.Schedule

/- Raw matching and fair occurrence, without any assumption about the
   sign generator or the truth of the proposed machine history. -/
namespace G3
open STape STape.Tm
variable {t u v w x y z a b f : Tm} {m i : Nat}

def Raw (i : Nat) (x : Tm) : Prop := ∃ t w, Inside (event i t w) x

/-- Every nonnormal application has a non-leaf left child and a right
    child of at least m leaves. The condition holds at every depth. -/
inductive Safe (m : Nat) : Tm → Prop
| value {t : Tm} : Normal t → Safe m t
| node {x y : Tm} : Safe m x → Safe m y → x ≠ S → m ≤ y.leaves → Safe m (x ⬝ y)

theorem Safe.parts (s : Safe m (x ⬝ y)) : Safe m x ∧ Safe m y := by
  cases s with
  | value n => exact ⟨.value n.left,.value n.right⟩
  | node a b _ _ => exact ⟨a,b⟩

theorem Safe.bracket (s : Safe m (br t)) : Normal t := by
  cases s with
  | value n => exact n.right
  | node _ _ h _ => exact (h rfl).elim

theorem Safe.cut (h : Inside x y) (s : Safe m y) : Safe m x := by
  induction h with
  | here => exact s
  | left _ _ ih => exact ih s.parts.1
  | right _ _ ih => exact ih s.parts.2

theorem Safe.apply (na : Normal a) (nz : Normal z) (hz : m ≤ z.leaves) :
    Safe m (a ⬝ z) := by
  by_cases h : a = S
  · subst a; exact .value (.one nz)
  · exact .node (.value na) (.value nz) h hz

theorem app_result (h : IStep x y) : y ≠ S := by
  cases h <;> simp

theorem Safe.step (s : Safe m x) (h : IStep x y) : Safe m y := by
  induction h with
  | @root a b c na nb nc =>
    cases s with
    | value n => exact (n.no_istep _ (.root na nb nc)).elim
    | node _ _ _ h =>
      exact .node (Safe.apply na nc h) (Safe.apply nb nc h) (by simp)
        (Nat.le_trans h (Nat.le_add_left _ _))
  | left r h ih =>
    cases s with
    | value n => exact (n.left.no_istep _ h).elim
    | node l k _ e => exact .node (ih l) k (app_result h) e
  | right l h ih =>
    cases s with
    | value n => exact (n.right.no_istep _ h).elim
    | node k r e p => exact .node k (ih r) e (Nat.le_trans p h.step.leaves_le)

theorem safe_history (nf : Normal f) (nx : Normal x) (h : IRed (f ⬝ x) t) :
    Safe x.leaves t :=
  Star.preserve (P := Safe x.leaves) (R := IStep) (fun _ _ e s => Safe.step s e) h (Safe.apply nf nx (Nat.le_refl _))

theorem argument_bound (s : Safe m t) (e : Inside (pair a b ⬝ z) t)
    (ha : Normal a) (hb : Normal b) (hz : Normal z) : m ≤ z.leaves := by
  cases s.cut e with
  | value n => exact (n.no_istep _ (.root ha hb hz)).elim
  | node _ _ _ h => exact h

theorem raw_of_enabled (h : Enabled (Match i) x) : Raw i x := by
  refine Enabled.induction (motive := Raw i) ?_ ?_ ?_ h
  · intro a b c _ _ _ he
    obtain ⟨t,w,e⟩ := he
    rw [e]
    exact ⟨t,w,.here⟩
  · rintro l r ⟨t,w,k⟩
    exact ⟨t,w,.left _ k⟩
  · rintro l r ⟨t,w,k⟩
    exact ⟨t,w,.right _ k⟩

theorem Inside.enabled {P : Tm → Prop} (h : Inside x y) (e : Enabled P x) :
    Enabled P y := by
  induction h with
  | here => exact e
  | left r _ ih => exact ih.left r
  | right l _ ih => exact ih.right l

/-- The wildcard holes are unrestricted. Their normality is a consequence. -/
theorem enabled_of_raw (s : Safe m x) (h : Raw i x) : Enabled (Match i) x := by
  obtain ⟨t,w,h⟩ := h
  have v := s.cut h
  have nt : Normal t := v.parts.1.parts.2.bracket
  have nw : Normal w := v.parts.2.parts.2.bracket
  exact h.enabled ⟨[],_,event_enabled i nt nw,t,w,rfl⟩

theorem hit_iff_enabled (nf : Normal f) (nx : Normal x) (h : IRed (f ⬝ x) t) :
    Raw i t ↔ Enabled (Match i) t :=
  ⟨enabled_of_raw (safe_history nf nx h),raw_of_enabled⟩

theorem witness_reached (h : Witness i x) : ∃ t, IRed x t ∧ Raw i t := by
  obtain ⟨u,w,_,_,y,h,e⟩ := h
  exact ⟨y,h,u,w,e⟩

theorem iff_tick (nf : Normal f) (nx : Normal x) (i : Nat) :
    (∃ u, IRed (f ⬝ x) u ∧ Raw i u) ↔ ∃ n, Raw i (ticks n (f ⬝ x)) := by
  constructor
  · rintro ⟨u,h,e⟩
    obtain ⟨n,r⟩ := enabled_ticks h ((hit_iff_enabled nf nx h).mp e)
    exact ⟨n,raw_of_enabled r⟩
  · rintro ⟨n,e⟩
    exact ⟨_,ired_ticks n _,e⟩

theorem raw_fair (nf : Normal f) (nx : Normal x)
    (h : IRed (f ⬝ x) u) (e : Raw i u)
    (r : IRun) (start : r.tree 0 = f ⬝ x) (hf : r.Fair) : ∃ n, Raw i (r.tree n) := by
  have en := (hit_iff_enabled nf nx h).mp e
  rw [← start] at h
  obtain ⟨n,q⟩ := enabled_fair r hf h en
  exact ⟨n,raw_of_enabled q⟩

/-- Arbitrary finite maximal routes also encounter the raw event. -/
theorem raw_maximal (nf : Normal f) (nx : Normal x)
    (h : IRed (f ⬝ x) u) (e : Raw i u) (r : Nat → Tm)
    (start : r 0 = f ⬝ x) (n : Nat) (st : ∀ k, k<n → IStep (r k) (r (k+1)))
    (stop : Normal (r n)) : ∃ k, k<n ∧ Raw i (r k) := by
  have en := (hit_iff_enabled nf nx h).mp e
  rw [← start] at h
  obtain ⟨k,hk,q⟩ := enabled_maximal r n st stop h en
  exact ⟨k,hk,raw_of_enabled q⟩

theorem reading_tick (nx : Normal x) (rd : ReadingTo i x x) :
    ∃ n, Raw i (ticks n (G ⬝ x)) :=
  (iff_tick nG nx i).mp (witness_reached (from_launch nx rd))

theorem reading_fair (nx : Normal x) (rd : ReadingTo i x x)
    (r : IRun) (start : r.tree 0 = G ⬝ x) (hf : r.Fair) :
    ∃ n, Raw i (r.tree n) := by
  obtain ⟨_,h,e⟩ := witness_reached (from_launch nx rd)
  exact raw_fair nG nx h e r start hf

end G3
