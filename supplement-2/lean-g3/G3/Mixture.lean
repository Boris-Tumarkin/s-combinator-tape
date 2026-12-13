import G3.Passive
import G3.Launch

/- A symbolic vocabulary for all branches of the compiled S generator.
   The inert wrappers in Rep are erased only after they have been checked
   as normal S values with a permanently failing active field. -/
namespace G3.Exclude
open STape STape.Tm Supply

structure Config where
  d : Nat
  ys : List Word
  A : Word
  nonempty : A ≠ []

def Config.L (c : Config) := menu c.d c.ys c.A
def Config.h (c : Config) := Build (reserveCode c.d c.L)

inductive Data
| stop
| pass
| passive
| h
| wr (g : Data)
| minus (tail : Data)
| plus (j : Option Nat) (tail : Data)
| union (l r : Data)

inductive Letter
| sign (s : Sign)
| make

def Letter.code (c : Config) : Letter → Tm
| .sign s => instr s
| .make => br c.L

def Letter.add : Letter → Data → Data
| .sign .minus => Data.minus
| .sign (.plus j) => Data.plus j
| .make => Data.wr

def run (cs : List Letter) (x : Data) := cs.foldr Letter.add x
def emit (Y : Word) : List Letter := Y.map Letter.sign
def encoding (c : Config) (cs : List Letter) := cs.map (Letter.code c)

def pluses (n : Nat) := List.replicate n (Letter.sign (.plus none))
def minuses (n : Nat) := List.replicate n (Letter.sign .minus)
def Config.prep (c : Config) (Y : Word) :=
  pluses (negatives Y+c.d+2) ++ .sign .minus :: emit Y
def Config.stock (c : Config) :=
  pluses (c.d+1) ++ .sign .minus :: .make :: minuses c.d

theorem enc_emit (c : Config) (Y : Word) : encoding c (emit Y) = codes Y := by
  simp [encoding,emit,codes,List.map_map,Function.comp_def,Letter.code]
theorem enc_prep (c : Config) (Y : Word) : encoding c (c.prep Y) = writerCode c.d Y := by
  simp [encoding,Config.prep,writerCode,pluses,emit,codes,List.map_map,Function.comp_def,
    Letter.code,instr,actor]
theorem enc_stock (c : Config) : encoding c c.stock = reserveCode c.d c.L := by
  simp [encoding,Config.stock,reserveCode,pluses,minuses,Letter.code,instr,actor]

inductive Part (a : Data) : Data → Prop
| self : Part a a
| left {l r} : Part a l → Part a (.union l r)
| right {l r} : Part a r → Part a (.union l r)

variable {m n i : Nat} {a b f g z t x w : Tm} {p q r : Data} {c : Config}

theorem Part.trans (h : Part p q) (k : Part q r) : Part p r := by
  induction k with
  | self => exact h
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem nL (c : Config) : Normal c.L := nMenu _ _ _
theorem nh (c : Config) : Normal c.h := nBuild (values_reserve _ (nL c))
theorem sPush (nu : Normal a) (nb : Normal b) : Sealed (Push a b) :=
  ⟨nPush nu nb,rfl⟩
theorem tower_unsealed (n : Nat) : isSealed (tower n) = false := by
  cases n <;> rfl

theorem built (cs : List Tm) (vs : Values cs) (hne : cs ≠ []) :
    Sealed (Build cs) ∧ ∀ j, Build cs ≠ tag j := by
  obtain ⟨r,b,e⟩ : ∃ r b, cs = r ++ [b] := by
    cases eq : cs.reverse with
    | nil => exact (hne (by simpa using congrArg List.reverse eq)).elim
    | cons b r => exact ⟨r.reverse,b,by simpa using congrArg List.reverse eq⟩
  subst cs
  obtain ⟨hr,hb⟩ := values_append.mp vs
  have := (values_cons.mp hb).1
  unfold Build
  rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
  exact ⟨sPush (nBuild hr) this,by intro j e; cases e⟩

theorem menu_safe (c : Config) (ys : List Word) :
    Sealed (menu c.d ys c.A) ∧ ∀ j, menu c.d ys c.A ≠ tag j := by
  induction ys with
  | nil =>
    exact built _ (values_codes c.A) (by simpa [codes] using c.nonempty)
  | cons y _ ih =>
    refine ⟨rightSeal (nBuild (values_writer _ _)) ih.1, ?_⟩
    intro j e
    have eq : _ = tower j := (Tm.app.inj e).2
    have hs := ih.1.closed
    unfold menu at hs
    rw [eq,tower_unsealed] at hs
    contradiction

theorem stock_safe (c : Config) : Sealed c.h ∧ ∀ j, c.h ≠ tag j :=
  built _ (values_reserve c.d (nL c)) (by simp [reserveCode])

inductive Rep (c : Config) : Tm → Data → Prop
| bot : Rep c B .stop
| o : Rep c O .pass
| tag8 : Rep c (tag 8) .passive
| reserve : Rep c (M c.h (tag 8)) .h
| wr {g : Tm} {p : Data} : Rep c g p → Rep c (M c.L g) (.wr p)
| neg {t : Tm} {p : Data} : Rep c t p → Rep c (G3.neg t) (.minus p)
| pos {j : Option Nat} {t : Tm} {p : Data} : Rep c t p → Rep c (G3.pos j t) (.plus j p)
| merge {l r : Tm} {p q : Data} : Rep c l p → Rep c r q → Rep c (pair l r) (.union p q)
| wrap {t : Tm} {p : Data} {w : Tm} : Rep c t p → Sealed w → Rep c (pair t (br w)) p
| d {t : Tm} {p : Data} : Rep c t p → Rep c (D t) p

theorem Rep.sealedVal (h : Rep c t p) : Sealed t := by
  induction h with
  | bot => exact sTag 9
  | o => exact sO
  | tag8 => exact sTag 8
  | reserve => exact sM (stock_safe c).1 (nTag 8)
  | wr _ ih => exact sM (menu_safe c c.ys).1 ih.norm
  | neg _ ih => exact sNeg ih.norm
  | @pos j _ _ _ ih => rw [pos_eq]; exact sM (sActor j) ih.norm
  | merge _ _ l r => exact join l r.norm
  | wrap _ nw ih => exact join ih (.one nw.norm)
  | d _ ih => exact sD ih

theorem Rep.bottom (h : Rep c t p) (e : t = B) : p = .stop := by
  cases h with
  | bot => rfl
  | o => cases e
  | tag8 => cases e
  | reserve => cases e
  | wr => cases e
  | neg => cases e
  | @pos j _ _ _ => rw [pos_eq] at e; cases e
  | merge l r =>
    have eq : _ = tower 9 := (Tm.app.inj e).2
    exact (r.sealedVal.noBracket (t := tower 8) eq).elim
  | wrap _ sw =>
    have eq : br _ = br (tower 8) := (Tm.app.inj e).2
    exact (sw.noBracket (t := tower 7) (Tm.app.inj eq).2).elim
  | d => cases e

theorem Rep.arg (h : Rep c t p) (e : t = pair B (br w)) : p = .stop := by
  cases h with
  | bot => cases e
  | o => cases e
  | tag8 => cases e
  | reserve => cases e
  | wr => cases e
  | neg => cases e
  | @pos j _ _ _ => rw [pos_eq] at e; cases e
  | merge l r => exact (r.sealedVal.noBracket (Tm.app.inj e).2).elim
  | wrap h _ => exact h.bottom (Tm.app.inj (Tm.app.inj e).1).2
  | d => cases e

theorem Rep.attach (r : Rep c t p) (l : Letter) :
    Rep c (pair (l.code c) (br t)) (l.add p) := by
  cases l with
  | make => exact .wr r
  | sign s =>
    cases s with
    | minus => exact .neg r
    | plus j =>
      have h := Rep.pos (j := j) r
      rw [pos_eq] at h
      exact h

theorem Rep.spelling (h : Rep c t p) (Y : Word) :
    Rep c (write Y t) (run (emit Y) p) := by
  induction Y with
  | nil => exact h
  | cons s Y ih => exact ih.attach (.sign s)

end G3.Exclude
