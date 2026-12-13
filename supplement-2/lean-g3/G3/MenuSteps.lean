import G3.Menu
namespace G3.Menu
open Exclude Supply

variable {w : World} {I D : Data → Prop} {x p q z t : Data} {h b n i : Nat} {c : Config}

def Snapshot (w : World) (p : Data) := Stored w p ∧ p ≠ .stop

/-- Only these calls enter a private compiler. -/
structure Sites (c : Config) (w : World) (I : Data → Prop) : Prop where
  stock : ∀ {p}, Snapshot w p → Printed (Valid w I) c.stock p
  writes : ∀ {p}, Snapshot w p → Written c (Valid w I) p

inductive Opened (w : World) : Data → Prop
  | reserve {z : Data} : w.saved z → Opened w (.wr (w.guard z))
  | debt {n : Nat} {x : Data} : Lock w n x → Opened w (down n x)

theorem Coin.opened (a : Coin w b t) : Opened w t := by
  cases a with
  | j s => exact .reserve s
  | k s => exact .debt (.readBody s)
  | s s => exact .debt (.readGrant s)

theorem Opened.stored (a : Opened w p) : Stored w p := by
  cases a with
  | reserve r => exact .free (.wr r)
  | debt l => exact .bare l

theorem Opened.add (a : Opened w p) (r : Buffer w q) : Stored w (.union q p) := by
  cases a with
  | reserve s => exact .free (.mix (.buffer r) (.wr s))
  | debt l => exact .wrapped r l

def Ready (w : World) (p : Data) := Free w p ∨ Opened w p

theorem Ready.stored (a : Ready w p) : Stored w p := a.elim Stored.free Opened.stored

theorem Ready.add (a : Ready w p) (r : Buffer w q) : Stored w (.union q p) :=
  a.elim (fun f => .free (.mix (.buffer r) f)) (fun l => l.add r)

theorem Free.split (a : Free w p) {l r} (eq : p = .union l r) : Free w l ∧ Free w r := by
  cases a with
  | buffer v => cases v <;> cases eq
  | token v => cases v with | @mk _ _ j => cases j <;> cases eq
  | mix l r => cases eq; exact ⟨l,r⟩
  | _ => cases eq

theorem Wait.split (a : Wait w D (h+1) x p) {l r} (eq : p = .union l r) :
    Wait w D (h+1) x l ∧ Wait w D (h+1) x r := by
  cases a with
  | buffer v => cases v <;> cases eq
  | @pay j => cases j <;> cases eq
  | mix l r => cases eq; exact ⟨l,r⟩
  | lock => cases eq

theorem Free.part (a : Free w p) (r : Part q p) : Free w q := by
  induction r with
  | self => exact a
  | left _ ih => exact ih (a.split rfl).1
  | right _ ih => exact ih (a.split rfl).2

theorem Wait.part (a : Wait w D (h+1) x p) (r : Part q p) : Wait w D (h+1) x q := by
  induction r with
  | self => exact a
  | left _ ih => exact ih (a.split rfl).1
  | right _ ih => exact ih (a.split rfl).2

/-- The K₀ opening is outside the k leading minuses of its body.
    Even the largest partner has strictly fewer than k positives
    after that opening. This also applies when switching strands. -/
theorem Coin.after_partner (a : Coin w b t) (le : n+1 ≤ b) : n < w.k := by
  have h := a.bound
  omega

theorem Token.short (a : Coin w b t) (le : n+1 ≤ b) : Token w w.ell (up n (.minus t)) :=
  .mk a (by omega) (by
    have h := a.after_partner le
    unfold World.k at h
    unfold World.ell
    omega)

theorem freeCan (e : Ends w I) (s : Sites c w I) (f : Free w p) (v : Ready w q) :
    Can c i (Valid w I) p q := by
  intro a ha
  cases f.part ha with
  | buffer r => cases r <;> trivial
  | h =>
    have y := v.add .passive
    exact ⟨(Return.alone y).valid e, s.stock ⟨y,by intro h; cases h⟩⟩
  | wr z =>
    have y := v.add (.guard z)
    exact ⟨(Return.alone y).valid e, s.writes ⟨y,by intro h; cases h⟩⟩
  | token tok =>
    cases tok with
    | @mk b t n coin le _ =>
      cases n with
      | zero => trivial
      | succ n => exact ⟨by simp, (Return.short (Token.short coin le) v.stored).valid e⟩
  | mix => trivial

theorem waitCan (e : Ends w I) (a : Wait w (Dest w I) (h+1) x p) (o : Opened w q) :
    Can c i (Valid w I) p q := by
  intro b hb
  cases a.part hb with
  | lock => trivial
  | buffer r => cases r <;> trivial
  | @pay n _ _ coin le _ =>
    cases n with
    | zero => trivial
    | succ n => exact ⟨by simp, (Return.short (Token.short coin le) o.stored).valid e⟩
  | mix => trivial

theorem Free.rules (e : Ends w I) (s : Sites c w I) (f : Free w p) :
    Can c i (Valid w I) p p ∧ ∀ a, Part a p → Requested c i (Valid w I) p a := by
  refine ⟨freeCan e s f (.inl f), ?_⟩
  have op : ∀ {q}, Opened w q → Requested c i (Valid w I) p (.minus q) :=
    fun o => ⟨(Return.alone o.stored).valid e,freeCan e s f (.inr o)⟩
  intro a ha
  cases f.part ha with
  | buffer r =>
    cases r with
    | guard j => exact op (.debt (.restore j))
    | _ => trivial
  | h => exact ⟨.inl (.buffer .passive),s.stock ⟨.free (.buffer .passive),by intro h; cases h⟩⟩
  | wr z => exact ⟨.inl (.buffer (.guard z)),s.writes ⟨.free (.buffer (.guard z)),by intro h; cases h⟩⟩
  | token tok =>
    cases tok with
    | @mk b t n coin le _ =>
      cases n with
      | zero => exact op coin.opened
      | succ n => exact Or.inl (Free.token (.mk coin (by omega) (by have := coin.bound; omega)))
  | mix => trivial

theorem Wait.advance (e : Ends w I) (a : Wait w (Dest w I) (h+1) x p)
    (dest : Dest w I x) : Requested c i (Valid w I) p (.minus (down h x)) := by
  constructor
  · cases h with
    | zero => exact dest.valid e
    | succ h => exact .inr (.inl ⟨_,_,Nat.succ_pos h,dest,.lock⟩)
  intro b hb
  cases a.part hb with
  | lock => trivial
  | buffer v => cases v <;> trivial
  | @pay n b t coin le rem =>
    cases n with
    | zero => trivial
    | succ n =>
      refine ⟨by simp,?_⟩
      cases h with
      | zero => exact (rem n (by omega)).valid e
      | succ h =>
        exact .inr (.inl ⟨_,_,Nat.succ_pos h,dest,.mix
          (.pay coin (by omega) (fun j hj => rem j (by omega))) .lock⟩)
  | mix => trivial

theorem Wait.rules (e : Ends w I) (a : Wait w (Dest w I) (h+1) x p)
    (dest : Dest w I x) :
    Can c i (Valid w I) p p ∧ ∀ b, Part b p → Requested c i (Valid w I) p b := by
  constructor
  · intro b hb
    cases a.part hb with
    | lock => trivial
    | buffer v => cases v <;> trivial
    | @pay n b t coin le rem =>
      cases n with
      | zero => trivial
      | succ n =>
        exact ⟨by simp,.inr (.inl ⟨_,_,Nat.succ_pos h,dest,.mix
          (.pay coin (by omega) (fun j hj => rem j (by omega))) a⟩)⟩
    | mix => trivial
  · have op : ∀ {q}, Opened w q → Requested c i (Valid w I) p (.minus q) :=
      fun o => ⟨(Return.alone o.stored).valid e,waitCan e a o⟩
    intro b hb
    cases a.part hb with
    | lock => exact a.advance e dest
    | buffer v =>
      cases v with
      | guard j => exact op (.debt (.restore j))
      | _ => trivial
    | @pay n _ _ coin le _ =>
      cases n with
      | zero => exact op coin.opened
      | succ n => exact Or.inl (Free.token (.mk coin (by omega) (by have := coin.bound; omega)))
    | mix => trivial

theorem closed (e : Ends w I) (s : Sites c w I)
    (interior : ∀ p, I p → Can c i (Valid w I) p p ∧
      ∀ a, Part a p → Requested c i (Valid w I) p a) : Closed c i (Valid w I) := by
  suffices ∀ p, Valid w I p → Can c i (Valid w I) p p ∧
      ∀ a, Part a p → Requested c i (Valid w I) p a from
    ⟨fun p h => (this p h).1,fun p h => (this p h).2⟩
  rintro p (f | ⟨h,x,hp,d,a⟩ | k)
  · exact f.rules e s
  · cases h with
    | zero => omega
    | succ h => exact a.rules e d
  · exact interior p k

end G3.Menu
