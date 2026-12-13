import STape.Lemma1

/- Exact contractions in Local, Marker and Trace. All paths here are paths
   inside an individual innermost history, with ordinary binary application. -/
namespace G3
open STape STape.Tm

def br (x : Tm) := S ⬝ x
def pair (x y : Tm) := S ⬝ x ⬝ y
def M (x y : Tm) := pair (br x) (br y)
def E (x : Tm) := pair (br x) S
def G := M S S
def O := E (M G G)
def tower : Nat → Tm
| 0 => S
| n+1 => br (tower n)
def tag (n : Nat) := pair O (tower n)
def B := tag 9
def neg (t : Tm) := pair G (br t)
def pos (j : Option Nat) (t : Tm) := M (match j with
  | none => O
  | some n => tag n) t
def event (j : Nat) (t w : Tm) := pos (some j) t ⬝ pair B (br w)
def Match (j : Nat) (u : Tm) : Prop := ∃ t w, u = event j t w
abbrev HaltPattern := Match 10

variable {x y z a b c f g u v t w : Tm}
theorem nM (x : Normal a) (y : Normal b) : Normal (M a b) :=
  .two (.one x) (.one y)
theorem nE (x : Normal a) : Normal (E a) := .two (.one x) .leaf
theorem nG : Normal G := nM .leaf .leaf
theorem nO : Normal O := nE (nM nG nG)
theorem nTower (n : Nat) : Normal (tower n) := by
  induction n with
  | zero => exact .leaf
  | succ n ih => exact .one ih
theorem nTag (n : Nat) : Normal (tag n) := .two nO (nTower n)
theorem nB : Normal B := nTag 9
theorem nNeg (x : Normal t) : Normal (neg t) := .two nG (.one x)
def actor : Option Nat → Tm
| none => O
| some n => tag n
theorem nActor (j) : Normal (actor j) := by
  cases j with
  | none => exact nO
  | some j => exact nTag j
theorem nPos (j) (x : Normal t) : Normal (pos j t) := by
  cases j with
  | none => exact nM nO x
  | some j => exact nM (nTag j) x

/-- Descend through one or more real splits, keeping the unchosen siblings. -/
inductive Inside (x : Tm) : Tm → Prop
| here : Inside x x
| left {l} (r : Tm) : Inside x l → Inside x (l ⬝ r)
| right (l : Tm) {r} : Inside x r → Inside x (l ⬝ r)

def Route (x y : Tm) : Prop := ∃ u, IRed x u ∧ Inside y u

theorem Inside.lift (h : Inside y x) (r : Route y z) : Route x z := by
  induction h with
  | here => exact r
  | left v _ ih =>
    obtain ⟨u,hu,e⟩ := ih
    exact ⟨_, hu.app .refl, .left v e⟩
  | right v _ ih =>
    obtain ⟨u,hu,e⟩ := ih
    exact ⟨_, IRed.app .refl hu, .right v e⟩

theorem Route.trans (r : Route x y) (s : Route y z) : Route x z := by
  obtain ⟨_,h,i⟩ := r
  obtain ⟨_,k,j⟩ := i.lift s
  exact ⟨_, h.trans k, j⟩

theorem Route.refl (t : Tm) : Route t t := ⟨_,.refl,.here⟩
theorem Route.ofRed (r : IRed x y) : Route x y := ⟨_,r,.here⟩
theorem Route.left (r : IRed x (a ⬝ b)) : Route x a := ⟨_,r,.left _ .here⟩
theorem Route.right (r : IRed x (a ⬝ b)) : Route x b := ⟨_,r,.right _ .here⟩

theorem splitM (ha : Normal a) (hb : Normal b) (hx : Normal x) :
    IRed (M a b ⬝ x) ((a ⬝ pair b x) ⬝ (x ⬝ pair b x)) :=
  .head (.root (.one ha) (.one hb) hx)
    (.single (.root ha hx (.two hb hx)))

theorem splitE (ha : Normal a) (hx : Normal x) :
    IRed (E a ⬝ x) ((a ⬝ br x) ⬝ (x ⬝ br x)) :=
  .head (.root (.one ha) .leaf hx) (.single (.root ha hx (.one hx)))

theorem event_enabled (j : Nat) (ht : Normal t) (hw : Normal w) :
    IStepAt [] (event j t w)
      (pair (tag j) (pair B (br w)) ⬝ pair t (pair B (br w))) :=
  .root (.one (nTag j)) (.one ht) (.two nB (.one hw))

theorem event_action (j : Nat) (ht : Normal t) (hw : Normal w) :
    let e := pair B (br w)
    IRed (event j t w) ((tag j ⬝ pair t e) ⬝ (e ⬝ pair t e)) :=
  splitM (nTag j) ht (.two nB (.one hw))

theorem tag_request (j) (hz : Normal z) :
    Route (actor j ⬝ z) (z ⬝ br z) := by
  have r : Route (O ⬝ z) (z ⬝ br z) :=
    Route.right (splitE (nM nG nG) hz)
  cases j with
  | none => exact r
  | some j =>
    exact (Route.left (Star.single (IStep.root nO (nTower j) hz))).trans r

theorem reflectG (hz : Normal z) :
    IRed (G ⬝ z) (pair S z ⬝ pair S z) :=
  .single (.root (.one .leaf) (.one .leaf) hz)

theorem negativeReflect (ht : Normal t) (hz : Normal z) :
    Route (neg t ⬝ z) (pair S z ⬝ pair S z) :=
  (Route.left (.single (.root nG (.one ht) hz))).trans (.ofRed (reflectG hz))

/-- The opening, including the returning helper on the bracket. -/
theorem opening (ht : Normal t) (hw : Normal w) :
    Route (neg t ⬝ br w) (w ⬝ pair t (br w)) := by
  let d := pair S (br w)
  let e := pair t (br w)
  have hd : Normal d := .two .leaf (.one hw)
  have he : Normal e := .two ht (.one hw)
  have hg : IRed (G ⬝ br w) (pair d (pair w d)) :=
    (reflectG (.one hw)).tail (.root .leaf (.one hw) hd)
  have h : IRed (neg t ⬝ br w) (pair d (pair w d) ⬝ e) :=
    .head (.root nG (.one ht) (.one hw)) (hg.app .refl)
  exact (Route.right (h.tail (.root hd (.two hw hd) he))).trans
    (.left (.single (.root hw hd he)))

/-- A field reachable by descending pair operands, with no change to the argument. -/
inductive Field (a : Tm) : Tm → Prop
| self : Field a a
| left {l} (r) : Field a l → Field a (pair l r)
| right (l) {r} : Field a r → Field a (pair l r)

theorem Field.norm (h : Field a x) (hx : Normal x) : Normal a := by
  induction h with
  | self => exact hx
  | left _ _ ih => exact ih hx.of_two.1
  | right _ _ ih => exact ih hx.of_two.2

theorem Field.trans (ha : Field a x) (hx : Field x y) : Field a y := by
  induction hx with
  | self => exact ha
  | left r _ ih => exact .left r ih
  | right l _ ih => exact .right l ih

theorem Field.select (h : Field a x) (hx : Normal x) (hz : Normal z) :
    Route (x ⬝ z) (a ⬝ z) := by
  induction h with
  | self => exact .refl _
  | left r _ ih =>
    obtain ⟨hl,hr⟩ := hx.of_two
    exact (Route.left (.single (.root hl hr hz))).trans (ih hl)
  | right l _ ih =>
    obtain ⟨hl,hr⟩ := hx.of_two
    exact (Route.right (.single (.root hl hr hz))).trans (ih hr)

end G3
