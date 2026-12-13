import G3.ExactDefs

/-!
# Individual occurrences with a specified left tail

We use the existing representation of sealed terms and their data.
For this exclusion the observation keeps the entire left tail.
All local branches propagate the same specified term. Only the ordinary
positive case needs the stronger information from the representation.
-/

namespace G3.ExactLow
open STape STape.Tm Supply Exclude

def Target (i : Nat) (bad x : Tm) : Prop := ∃ w, x = event i bad w

variable {bad : Tm}

section LocalRules
variable {i n : Nat} {l r x y z u v f t a b c : Tm}

def Clear (i : Nat) (bad : Tm) : Nat → Tm → Prop
  | 0, _ => True
  | n+1, x => ¬ Enabled (Target i bad) x ∧ ∀ y, IStep x y → Clear i bad n y

theorem all_clear (h : ∀ n, Clear i bad n x) (r : IRed x y) : ¬ Enabled (Target i bad) y := by
  induction r with
  | refl => exact (h 1).1
  | head e _ ih => exact ih (fun n => (h (n+1)).2 _ e)

theorem clear_zero : Clear i bad 0 x := trivial

theorem Clear.down (h : Clear i bad (n+1) x) : Clear i bad n x := by
  induction n generalizing x with
  | zero => exact clear_zero
  | succ n ih => exact ⟨h.1,fun y e => ih (h.2 y e)⟩

theorem quiet (h : Normal x) : Clear i bad n x := by
  cases n with
  | zero => exact clear_zero
  | succ n =>
    refine ⟨?_, fun y e => (h.no_istep y e).elim⟩
    rintro ⟨p,u,e,_⟩
    exact h.no_istep _ e.istep

theorem top_exclusion (nx : Normal x) (ny : Normal y) (miss : ¬ Target i bad (x ⬝ y)) :
    ¬ Enabled (Target i bad) (x ⬝ y) := by
  rintro ⟨p,u,h,e⟩
  cases h with
  | root => exact miss e
  | left _ s => exact nx.no_istep _ s.istep
  | right _ s => exact ny.no_istep _ s.istep

theorem root (na : Normal a) (nb : Normal b) (nz : Normal z)
    (miss : ¬ Target i bad (pair a b ⬝ z)) (k : Clear i bad n (a ⬝ z ⬝ (b ⬝ z))) :
    Clear i bad (n+1) (pair a b ⬝ z) := by
  refine ⟨top_exclusion (.two na nb) nz miss, ?_⟩
  intro _ h
  cases h with
  | root => exact k
  | left _ e => exact ((Normal.two na nb).no_istep _ e).elim
  | right _ e => exact (nz.no_istep _ e).elim

theorem root' (na : Normal a) (nb : Normal b) (nz : Normal z)
    (miss : ¬ Target i bad (pair a b ⬝ z)) (k : Clear i bad n (a ⬝ z ⬝ (b ⬝ z))) :
    Clear i bad n (pair a b ⬝ z) := (root na nb nz miss k).down

theorem split_blocked (f : Fails l ∨ Fails r)
    (hl : Clear i bad n l) (hr : Clear i bad n r) : Clear i bad n (l ⬝ r) := by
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
    (miss : ¬ Target i bad (pair a b ⬝ z)) (k : Clear i bad n (a ⬝ z ⬝ (b ⬝ z) ⬝ r)) :
    Clear i bad n (pair a b ⬝ z ⬝ r) := by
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

theorem m_step (nu : Normal u) (nt : Normal t) (nz : Normal z)
    (miss : ¬ Target i bad (M u t ⬝ z)) (ne : u ≠ br (tag i))
    (k : Clear i bad n (u ⬝ pair t z ⬝ (z ⬝ pair t z))) :
    Clear i bad (n+1) (M u t ⬝ z) := by
  apply root (.one nu) (.one nt) nz miss
  apply root' nu nz (.two nt nz) _ k
  rintro ⟨_,e⟩
  exact ne (Tm.app.inj (Tm.app.inj (Tm.app.inj e).1).1).2

theorem e_step (nu : Normal u) (nz : Normal z)
    (k : Clear i bad n (u ⬝ br z ⬝ (z ⬝ br z))) :
    Clear i bad (n+1) (E u ⬝ z) := by
  apply root (.one nu) .leaf nz
  · rintro ⟨_,e⟩; cases e
  apply root' nu nz (.one nz) _ k
  rintro ⟨_,e⟩; cases e

theorem g_reflect (s : Sealed z) (k : Clear i bad n (pair S z ⬝ pair S z)) :
    Clear i bad (n+1) (G ⬝ z) := by
  apply root (.one .leaf) (.one .leaf) s.norm _ k
  rintro ⟨_,e⟩; cases e

theorem d_miss : ¬ Target i bad (pair S x ⬝ z) := by rintro ⟨_,e⟩; cases e

theorem negative (nt : Normal t) (s : Sealed z)
    (k : Clear i bad n (pair S z ⬝ pair S z)) : Clear i bad (n+1) (neg t ⬝ z) := by
  apply root nG (.one nt) s.norm
  · rintro ⟨_,e⟩; cases e
  exact split_blocked (.inl (g_blocks s)) (g_reflect s k).down (quiet (.two nt s.norm))

/-- Exact reduction of F(t) applied to [w], including both blocked g returns. -/
theorem open_step (st : Sealed t) (sw : Sealed w)
    (k : Clear i bad n (w ⬝ pair t (br w))) : Clear i bad (n+1) (neg t ⬝ br w) := by
  let c := br w
  let g := pair S c
  let e := pair t c
  have nc : Normal c := .one sw.norm
  have ng : Normal g := .two .leaf nc
  have se : Sealed e := join st nc
  have nw : Fails (w ⬝ e) := sw.blocks se.norm rfl
  have ret : Clear i bad n (g ⬝ e) :=
    root' .leaf nc se.norm d_miss (quiet (.two se.norm (.two sw.norm se.norm)))
  have missG : ¬ Target i bad (G ⬝ c) := by rintro ⟨_,eq⟩; cases eq
  have miss1 : ¬ Target i bad (pair g (pair w g) ⬝ e) := by
    rintro ⟨_,eq⟩
    have bad : g = br (tag i) := (Tm.app.inj (Tm.app.inj (Tm.app.inj eq).1).1).2
    exact Tm.noConfusion (Tm.app.inj bad).1
  have miss2 : ¬ Target i bad (pair w g ⬝ e) := by
    rintro ⟨_,eq⟩
    exact sw.noBracket (Tm.app.inj (Tm.app.inj (Tm.app.inj eq).1).1).2
  apply root nG (.one st.norm) nc
  · rintro ⟨_,eq⟩; cases eq
  apply left_step (.one .leaf) (.one .leaf) nc se.norm missG
  apply left_step .leaf nc ng se.norm d_miss
  apply root' ng (.two sw.norm ng) se.norm miss1
  apply split_blocked (.inr ((join sw ng).blocks se.norm rfl)) ret
  exact root' sw.norm ng se.norm miss2 (split_blocked (.inl nw) k ret)


end LocalRules

section Passive
variable {i n : Nat} {x y z t w f : Tm}


/-- The spare from O only reflects its own negative. -/
theorem spin (nt : Normal t) (hz : Sealed z) (sw : Wrap (neg t) z) :
    Clear i bad n (z ⬝ z) := by
  induction n generalizing z with
  | zero => exact clear_zero
  | succ n ih =>
    suffices ∀ f, Wrap (neg t) f → Normal f → Clear i bad (n+1) (f ⬝ z) from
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

theorem passive_O (nz : Normal z) (req : Clear i bad n (z ⬝ br z)) :
    Clear i bad (n+1) (O ⬝ z) := by
  have q : Sealed (M G G) := ⟨nM nG nG,rfl⟩
  apply e_step q.norm nz
  have h : Fails (M G G ⬝ br z) := by
    have h' : Fails (neg z ⬝ neg z) := (sNeg nz).blocks (nNeg nz) rfl
    exact (lemma4_step (Step.root _ _ _)).mpr h'
  apply split_blocked (.inl h) _ req
  apply root' (.one nG) (.one nG) (.one nz)
  · rintro ⟨_,e⟩; cases e
  exact spin nz (sNeg nz) .self

theorem tower_quiet (j : Nat) (nz : Normal z) : Clear i bad n (tower j ⬝ z) := by
  cases j with
  | zero => exact quiet (.one nz)
  | succ j => exact quiet (.two (nTower j) nz)

theorem passive_tag (j : Nat) (nz : Normal z) (large : inQ z = true)
    (req : Clear i bad n (z ⬝ br z)) : Clear i bad (n+1) (tag j ⬝ z) := by
  apply root nO (nTower j) nz
  · rintro ⟨_,e⟩; cases e
  exact split_blocked (.inl (sO.blocks nz large)) (passive_O nz req).down (tower_quiet j nz)

theorem passive_actor (j : Option Nat) (nz : Normal z) (large : inQ z = true)
    (req : Clear i bad n (z ⬝ br z)) : Clear i bad (n+1) (actor j ⬝ z) := by
  cases j with
  | none => exact passive_O nz req
  | some j => exact passive_tag j nz large req

theorem safe_M (su : Sealed x) (nt : Normal t) (nz : Normal z)
    (miss : ¬ Target i bad (M x t ⬝ z)) (h : Clear i bad n (x ⬝ pair t z))
    (k : Clear i bad n (z ⬝ pair t z)) : Clear i bad (n+1) (M x t ⬝ z) :=
  m_step su.norm nt nz miss su.noBracket
    (split_blocked (.inl (su.blocks (.two nt nz) rfl)) h k)

theorem safe_join (sx : Sealed x) (sy : Sealed y) (nz : Normal z)
    (large : inQ z = true) (h : Clear i bad n (x ⬝ z)) (k : Clear i bad n (y ⬝ z)) :
    Clear i bad (n+1) (pair x y ⬝ z) := by
  apply root sx.norm sy.norm nz
  · rintro ⟨_,e⟩
    exact sx.noBracket (Tm.app.inj (Tm.app.inj (Tm.app.inj e).1).1).2
  exact split_blocked (.inl (sx.blocks nz large)) h k

theorem safe_wrap (sx : Sealed x) (nw : Normal w) (nz : Normal z)
    (large : inQ z = true) (h : Clear i bad n (x ⬝ z)) :
    Clear i bad (n+1) (pair x (br w) ⬝ z) := by
  apply root sx.norm (.one nw) nz
  · rintro ⟨_,e⟩
    exact sx.noBracket (Tm.app.inj (Tm.app.inj (Tm.app.inj e).1).1).2
  exact split_blocked (.inl (sx.blocks nz large)) h (quiet (.two nw nz))

theorem safe_D (sx : Sealed x) (nz : Normal z) (large : inQ z = true)
    (h : Clear i bad n (x ⬝ z)) : Clear i bad (n+1) (D x ⬝ z) :=
  root .leaf sx.norm nz d_miss
    (split_blocked (.inr (sx.blocks nz large)) (quiet (.one nz)) h)


end Passive

section Branches

structure Rules (c : Config) (i : Nat) (bad : Tm) (C : Data → Prop) (n : Nat) : Prop where
  use : ∀ {f z p q}, Rep c f p → Rep c z q → C q → Can c i bad C p q → Clear i bad n (f ⬝ z)
  req : ∀ {f z p q}, Rep c f p → Rep c z q → C q → Part p q → Clear i bad n (f ⬝ br z)

variable {c : Config} {i n : Nat} {C : Data → Prop} {p q : Data} {t u f z : Tm}

theorem Can.sub (h : Can c i bad C p q) {a} (e : Part a p) : Can c i bad C a q :=
  fun _ x => h _ (x.trans e)

theorem Rules.request (h : Rules c i bad C n) (r : Rep c z q) (k : C q) :
    Clear i bad n (z ⬝ br z) := h.req r r k .self

theorem noM {x : Tm} (ne : u ≠ tag i) : ¬ Target i bad (M u t ⬝ x) := by
  rintro ⟨_,e⟩
  exact ne (Tm.app.inj (Tm.app.inj (Tm.app.inj (Tm.app.inj e).1).1).2).2

theorem noPos {j : Option Nat} (rt : Rep c t p) (rz : Rep c z q)
    (k : j = some i → q = .stop → ¬ Rep c bad p) :
    ¬ Target i bad (M (actor j) t ⬝ z) := by
  rintro ⟨w,e⟩
  have eq : actor j = tag i :=
    (Tm.app.inj (Tm.app.inj (Tm.app.inj (Tm.app.inj e).1).1).2).2
  have tail : t = bad := (Tm.app.inj (Tm.app.inj (Tm.app.inj e).1).2).2
  exact k (actor_ne j eq) (rz.arg (Tm.app.inj e).2) (tail ▸ rt)

theorem noReq : ¬ Target i bad (M u t ⬝ br z) := by
  rintro ⟨_,e⟩; cases e

theorem Rules.build (h : Rules c i bad C n) (cl : Closed c i bad C) (r : Rep c z p)
    {ls : List Letter} (s : Printed C ls p) :
    Clear i bad n (Build (encoding c ls) ⬝ z) := by
  induction ls using snocInd generalizing z p with
  | nil =>
    have k : C p := s [] [] rfl
    have rd := Rep.d r
    exact (g_reflect r.sealedVal (h.use rd rd k (cl.ordinary _ k))).down
  | append_singleton ls a ih =>
    have v := valuations c ls
    let u := Build (encoding c ls)
    let b := a.code c
    have nu : Normal u := nBuild v
    have nb : Normal b := (values_cons.mp (valuations c [a])).1
    have nz := r.sealedVal
    have ss : Printed C ls (a.add p) := by
      intro l l' eq
      subst ls
      simpa [run,List.foldr_append] using s l (l' ++ [a]) (List.append_assoc ..)
    have k := ih (r.attach a) ss
    have cp : C p := s _ [] (List.append_nil _).symm
    obtain ⟨q,ne,fail⟩ := code_large (i := i) c ls
    have sm : Sealed (M u b) := ⟨nM nu nb,by simp [M,br,pair,u,q]⟩
    have se := (r.attach a).sealedVal
    have eq : Build (encoding c (ls ++ [a])) = Push u b := by
      simp [Build,encoding,List.foldl_append,u,b]
    rw [eq]
    apply Clear.down
    apply e_step sm.norm nz.norm
    refine split_blocked (.inl (sm.blocks (.one nz.norm) nz.large)) ?_ (h.request r cp)
    apply Clear.down
    apply m_step nu nb (.one nz.norm) noReq ne
    exact split_blocked (.inl (fail _ se)) k (quiet (.two nz.norm se.norm))

theorem Rules.menuSafe (h : Rules c i bad C n) (cl : Closed c i bad C) (r : Rep c z p)
    (s : Written c C p) : Clear i bad n (c.L ⬝ z) := by
  suffices ∀ ys, (∀ y ∈ ys, Printed C (c.prep y) p) →
      Clear i bad n (menu c.d ys c.A ⬝ z) from this c.ys s.2
  intro ys
  induction ys with
  | nil =>
    intro _
    have h' := h.build cl r s.1
    rw [enc_emit] at h'
    exact h'
  | cons a ls ih =>
    intro g
    have ha := h.build cl r (g a (.head _))
    rw [enc_prep] at ha
    have m := (menu_safe c ls).1
    have w := (built _ (values_writer c.d a) (by simp [writerCode])).1
    exact (safe_join w m r.sealedVal.norm r.sealedVal.large ha
      (ih (fun _ u => g _ (.tail _ u)))).down

theorem Rules.stockSafe (h : Rules c i bad C n) (cl : Closed c i bad C) (r : Rep c z p)
    (s : Printed C c.stock p) : Clear i bad n (c.h ⬝ z) := by
  have h' := h.build cl r s
  rw [enc_stock] at h'
  exact h'


end Branches

variable {i n : Nat} {c : Config} {C : Data → Prop}
  {p q : Data} {f z x : Tm}

theorem Rules.succ (h : Rules c i bad C n) (cl : Closed c i bad C) : Rules c i bad C (n+1) := by
  constructor
  · intro f z p q rf rz cq can
    have sz := rz.sealedVal
    have hself := h.request rz cq
    cases rf with
    | bot => exact passive_tag 9 sz.norm sz.large hself
    | o => exact passive_O sz.norm hself
    | tag8 => exact passive_tag 8 sz.norm sz.large hself
    | d r => exact safe_D r.sealedVal sz.norm sz.large (h.use r rz cq can)
    | wrap r nw => exact safe_wrap r.sealedVal nw.norm sz.norm sz.large (h.use r rz cq can)
    | merge l r =>
      exact safe_join l.sealedVal r.sealedVal sz.norm sz.large
        (h.use l rz cq (can.sub (.left .self))) (h.use r rz cq (can.sub (.right .self)))
    | neg r =>
      exact negative r.sealedVal.norm sz
        (h.use (.d rz) (.d rz) cq (cl.ordinary _ cq))
    | @pos j t p r =>
      have req := can _ .self
      have k : C (.union p q) := req.2
      have rt := Rep.merge r rz
      rw [pos_eq]
      exact safe_M (sActor j) r.sealedVal.norm sz.norm (noPos r rz req.1)
        (passive_actor j rt.sealedVal.norm rt.sealedVal.large (h.request rt k)).down
        (h.use rz rt k ((cl.ordinary _ k).sub (.right .self)))
    | wr r =>
      have req := can _ .self
      have rt := Rep.merge r rz
      exact safe_M (menu_safe c c.ys).1 r.sealedVal.norm sz.norm
        (noM ((menu_safe c c.ys).2 i)) (h.menuSafe cl rt req.2)
        (h.use rz rt req.1 ((cl.ordinary _ req.1).sub (.right .self)))
    | reserve =>
      have req := can _ .self
      have rt := Rep.merge Rep.tag8 rz
      exact safe_M (stock_safe c).1 (nTag 8) sz.norm
        (noM ((stock_safe c).2 i)) (h.stockSafe cl rt req.2)
        (h.use rz rt req.1 ((cl.ordinary _ req.1).sub (.right .self)))
  · intro f z p q rf rz cq part
    have sz := rz.sealedVal
    have nb : Normal (br z) := .one sz.norm
    have lb : inQ (br z) = true := sz.large
    have k : Clear i bad n (br z ⬝ br (br z)) := quiet (.two sz.norm (.one nb))
    cases rf with
    | bot => exact passive_tag 9 nb lb k
    | o => exact passive_O nb k
    | tag8 => exact passive_tag 8 nb lb k
    | d r => exact safe_D r.sealedVal nb lb (h.req r rz cq part)
    | wrap r nw => exact safe_wrap r.sealedVal nw.norm nb lb (h.req r rz cq part)
    | merge l r =>
      exact safe_join l.sealedVal r.sealedVal nb lb
        (h.req l rz cq (Part.trans (.left .self) part))
        (h.req r rz cq (Part.trans (.right .self) part))
    | neg r =>
      have req := cl.ask _ cq _ part
      exact open_step r.sealedVal sz (h.use rz (.wrap r sz) req.1 req.2)
    | @pos j t p r =>
      have req : C p := cl.ask _ cq _ part
      have rt := Rep.wrap r sz
      rw [pos_eq]
      exact safe_M (sActor j) r.sealedVal.norm nb noReq
        (passive_actor j rt.sealedVal.norm rt.sealedVal.large (h.request rt req)).down
        (quiet (.two sz.norm rt.sealedVal.norm))
    | wr r =>
      have req := cl.ask _ cq _ part
      have rt := Rep.wrap r sz
      exact safe_M (menu_safe c c.ys).1 r.sealedVal.norm nb noReq
        (h.menuSafe cl rt req.2) (quiet (.two sz.norm rt.sealedVal.norm))
    | reserve =>
      have req := cl.ask _ cq _ part
      have rt := Rep.wrap (Rep.tag8 (c := c)) sz
      exact safe_M (stock_safe c).1 (nTag 8) nb noReq
        (h.stockSafe cl rt req.2) (quiet (.two sz.norm rt.sealedVal.norm))

theorem rules (cl : Closed c i bad C) (n : Nat) : Rules c i bad C n := by
  induction n with
  | zero => constructor <;> intros <;> exact clear_zero
  | succ n ih => exact ih.succ cl

theorem exclusion (cl : Closed c i bad C) (r : Rep c x p) (cp : C p)
    (h : IRed (G ⬝ x) z) (w : Tm) : ¬ Inside (event i bad w) z := by
  intro hit
  have s := (safe_history nG r.sealedVal.norm h).cut hit
  have enabled : Enabled (Target i bad) z :=
    hit.enabled ⟨[],_,event_enabled i s.parts.1.parts.2.bracket s.parts.2.parts.2.bracket,w,rfl⟩
  apply all_clear _ h enabled
  intro n
  exact (g_reflect r.sealedVal ((rules cl n).use (.d r) (.d r) cp (cl.ordinary _ cp))).down

/-- The same left tail is excluded at every address of every reduct. -/
theorem no_hit {u : Tm} (cl : Closed c i u C) (E : Word) (init : C (Exclude.initial E))
    (h : IRed (start c.d c.ys c.A E) z) (w : Tm) : ¬ Inside (event i u w) z :=
  exclusion cl (initial_rep c E) init h w

end G3.ExactLow
