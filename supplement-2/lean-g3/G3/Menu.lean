import G3.EveryBranch

/- The menu permits arbitrarily many simultaneous payments. Only the
   number of positives on a particular strand matters. -/
namespace G3.Menu
open Exclude Supply

def up : Nat → Data → Data
  | 0, t => t
  | n+1, t => .plus none (up n t)
def down : Nat → Data → Data
  | 0, t => t
  | n+1, t => .minus (down n t)

structure World where
  g : Nat
  saved : Data → Prop
  body : Data → Prop
  grant : Data → Prop

def World.d (w : World) := w.g + 2
def World.k (w : World) := w.g + 7
def World.ell (w : World) := w.g + 6
def World.guard (w : World) (z : Data) := down w.d z

/-- The two stored block types and a reserve. The bound is local to
    each type, so a K or J cannot participate in the last two rows. -/
inductive Coin (w : World) : Nat → Data → Prop
  | j {z} : w.saved z → Coin w w.d (.wr (w.guard z))
  | k {x} : w.body x → Coin w (w.d+1) (down w.k x)
  | s {x} : w.grant x → Coin w w.k (down (w.ell-1) x)

inductive Token (w : World) (limit : Nat) : Data → Prop
  | mk {b t n} : Coin w b t → n ≤ b → n ≤ limit → Token w limit (up n (.minus t))

inductive Buffer (w : World) : Data → Prop
  | stop : Buffer w .stop
  | pass : Buffer w .pass
  | passive : Buffer w .passive
  | guard {z} : w.saved z → Buffer w (w.guard z)

inductive Free (w : World) : Data → Prop
  | buffer {p} : Buffer w p → Free w p
  | h : Free w .h
  | wr {z} : w.saved z → Free w (.wr (w.guard z))
  | token {p} : Token w w.k p → Free w p
  | mix {p q} : Free w p → Free w q → Free w (.union p q)

inductive Lock (w : World) : Nat → Data → Prop
  | restore {z} : w.saved z → Lock w (w.g+1) z
  | readBody {x} : w.body x → Lock w w.k x
  | readGrant {x} : w.grant x → Lock w (w.g+5) x

inductive Stored (w : World) : Data → Prop
  | free {p} : Free w p → Stored w p
  | bare {h x} : Lock w h x → Stored w (down h x)
  | wrapped {p h x} : Buffer w p → Lock w h x → Stored w (.union p (down h x))

/-- Short contributions can be added freely to a stored input. A full
    contribution at a true body requires a separate check below. -/
inductive Return (w : World) : Data → Prop
  | alone {z} : Stored w z → Return w z
  | short {p z} : Token w w.ell p → Stored w z → Return w (.union p z)

def Dest (w : World) (I : Data → Prop) (t : Data) := Return w t ∨ I t

/-- At a waiting field of length h, record every possible remainder
    after at least h payments from this particular contributor. -/
inductive Wait (w : World) (D : Data → Prop) (h : Nat) (x : Data) : Data → Prop
  | lock : Wait w D h x (down h x)
  | buffer {p} : Buffer w p → Wait w D h x p
  | pay {n b t} : Coin w b t → n ≤ b →
      (∀ j, h + j ≤ n → D (.union (up j (.minus t)) x)) →
      Wait w D h x (up n (.minus t))
  | mix {p q} : Wait w D h x p → Wait w D h x q → Wait w D h x (.union p q)

def Valid (w : World) (I : Data → Prop) (p : Data) :=
  Free w p ∨ (∃ h x, 0 < h ∧ Dest w I x ∧ Wait w (Dest w I) h x p) ∨ I p

structure Ends (w : World) (I : Data → Prop) : Prop where
  stored : ∀ {z}, w.saved z → Stored w z
  body : ∀ {x}, w.body x → I x
  grant : ∀ {x}, w.grant x → I x
  two : ∀ {x y j}, w.grant x → w.grant y → j ≤ 2 →
    I (.union (up j (down w.ell y)) x)

variable {w : World} {I D : Data → Prop} {x p q z t : Data} {h b n : Nat}

theorem Coin.bound (a : Coin w b t) : b ≤ w.k := by
  cases a <;> simp [World.d,World.k]

theorem Token.inc (a : Token w n p) (e : n ≤ h) : Token w h p := by
  cases a with | mk u v l => exact .mk u v (Nat.le_trans l e)

theorem Lock.pos (l : Lock w h x) : 0 < h := by
  cases l <;> simp [World.k]

theorem Lock.exit (l : Lock w h x) (e : Ends w I) : Dest w I x := by
  cases l with
  | restore s => exact .inl (.alone (e.stored s))
  | readBody s => exact .inr (e.body s)
  | readGrant s => exact .inr (e.grant s)

theorem Lock.short (l : Lock w h x) (e : Ends w I) (a : Token w w.ell p) :
    Wait w (Dest w I) h x p := by
  cases a with
  | @mk b t n u v le =>
    refine .pay u v ?_
    intro j hj
    cases l with
    | restore s => exact .inl (.short (.mk u (by omega) (by omega)) (e.stored s))
    | readBody s => unfold World.k at hj; unfold World.ell at le; omega
    | readGrant s =>
      cases u with
      | j _ => unfold World.d at v; omega
      | k _ => unfold World.d at v; omega
      | s a =>
        unfold World.ell at le
        exact .inr (e.two s a (by omega))

theorem Return.valid (a : Return w p) (e : Ends w I) : Valid w I p := by
  cases a with
  | alone s =>
    cases s with
    | free f => exact .inl f
    | bare l => exact .inr (.inl ⟨_,_,l.pos,l.exit e,.lock⟩)
    | wrapped r l => exact .inr (.inl ⟨_,_,l.pos,l.exit e,.mix (.buffer r) .lock⟩)
  | short tok s =>
    cases s with
    | free f => exact .inl (.mix (.token (tok.inc (Nat.le_succ _))) f)
    | bare l => exact .inr (.inl ⟨_,_,l.pos,l.exit e,.mix (l.short e tok) .lock⟩)
    | wrapped r l =>
      exact .inr (.inl ⟨_,_,l.pos,l.exit e,.mix (l.short e tok) (.mix (.buffer r) .lock)⟩)

theorem Dest.valid (a : Dest w I p) (e : Ends w I) : Valid w I p :=
  a.elim (fun r => r.valid e) (fun i => .inr (.inr i))

/-- A full grant above a stored input only needs a paired reading at
    the true body actually offered by that input. -/
def Offers (w : World) (z x : Data) := w.body x ∧ Part (down w.k x) z

theorem full (e : Ends w I) (a : w.grant t) (s : Stored w z)
    (entry : ∀ x, Offers w z x → I (.union (down w.ell t) x)) :
    Valid w I (.union (up w.k (down w.ell t)) z) := by
  have aux : ∀ {h x}, Lock w h x → Part (down h x) z →
      Wait w (Dest w I) h x (up w.k (down w.ell t)) := by
    intro h x l part
    refine .pay (.s a) (Nat.le_refl _) ?_
    intro j hj
    cases l with
    | restore r =>
      exact .inl (.short (.mk (.s a) (by omega)
        (by unfold World.k at hj; unfold World.ell; omega)) (e.stored r))
    | readBody r =>
      have : j = 0 := by omega
      subst j
      exact .inr (entry _ ⟨r,part⟩)
    | readGrant r => exact .inr (e.two r a (by unfold World.k at hj; omega))
  cases s with
  | free f => exact .inl (.mix (.token (.mk (.s a) (Nat.le_refl _) (Nat.le_refl _))) f)
  | bare l => exact .inr (.inl ⟨_,_,l.pos,l.exit e,.mix (aux l .self) .lock⟩)
  | wrapped r l =>
    exact .inr (.inl ⟨_,_,l.pos,l.exit e,.mix (aux l (.right .self)) (.mix (.buffer r) .lock)⟩)

end G3.Menu
