import G3.Realize
import G3.Schedule

/-!
Supply §§1–2. The compiler takes a list of normal S terms. Its main route
builds the letters from right to left. At each Push the other branch can
request the suffix already built. The routes retain all unchosen siblings.
-/

namespace G3.Supply
open STape STape.Tm

variable {a b c u v t x y z w L : Tm} {cs ds : List Tm}

def Push (u b : Tm) := E (M u b)
def Build (cs : List Tm) := cs.foldl Push G
def assemble (cs : List Tm) (x : Tm) := cs.foldr (fun b t => pair b (br t)) x
def Values (cs : List Tm) := ∀ b ∈ cs, Normal b

theorem nPush (nu : Normal u) (nb : Normal b) : Normal (Push u b) :=
  nE (nM nu nb)

theorem push_main (nu : Normal u) (nb : Normal b) (nx : Normal x) :
    Route (Push u b ⬝ x) (u ⬝ pair b (br x)) :=
  (Route.left (splitE (nM nu nb) nx)).trans (.left (splitM nu nb (.one nx)))

theorem push_spare (nu : Normal u) (nb : Normal b) (nx : Normal x) :
    Route (Push u b ⬝ x) (x ⬝ br x) := Route.right (splitE (nM nu nb) nx)

@[simp] theorem values_nil : Values [] := by simp [Values]

@[simp] theorem values_cons : Values (b :: cs) ↔ Normal b ∧ Values cs := by
  simp [Values]

@[simp] theorem values_append : Values (cs ++ ds) ↔ Values cs ∧ Values ds := by
  simp [Values, or_imp, forall_and]

theorem values_replicate (n : Nat) (nb : Normal b) : Values (List.replicate n b) := by
  intro c hc
  exact (List.mem_replicate.mp hc).2.symm ▸ nb

theorem Values.assemble (h : Values cs) (nx : Normal x) : Normal (assemble cs x) := by
  induction cs with
  | nil => exact nx
  | cons _ _ ih =>
    obtain ⟨nb, nh⟩ := values_cons.mp h
    exact .two nb (.one (ih nh))

private theorem nFold (h : Values cs) (nu : Normal u) : Normal (cs.foldl Push u) := by
  induction cs generalizing u with
  | nil => exact nu
  | cons _ _ ih =>
    obtain ⟨nb, nh⟩ := values_cons.mp h
    exact ih nh (nPush nu nb)

theorem nBuild (h : Values cs) : Normal (Build cs) := nFold h nG

theorem assemble_append (cs ds : List Tm) (x : Tm) :
    assemble (cs ++ ds) x = assemble cs (assemble ds x) := List.foldr_append

/-- Stop at an arbitrary compiler prefix, carrying the exact assembled suffix. -/
private theorem unwind (h : Values cs) (nu : Normal u) (nx : Normal x) :
    Route (cs.foldl Push u ⬝ x) (u ⬝ assemble cs x) := by
  induction cs generalizing u with
  | nil => exact .refl _
  | cons _ _ ih =>
    obtain ⟨nb, nh⟩ := values_cons.mp h
    exact (ih nh (nPush nu nb)).trans (push_main nu nb (nh.assemble nx))

theorem build_route (h : Values cs) (nx : Normal x) :
    Route (Build cs ⬝ x) (G ⬝ assemble cs x) := unwind h nG nx

/-- Every proper suffix, including the empty suffix, supplies a request. -/
theorem build_spare (h : Values (cs ++ b :: ds)) (nx : Normal x) :
    Route (Build (cs ++ b :: ds) ⬝ x) (assemble ds x ⬝ br (assemble ds x)) := by
  obtain ⟨hc, hd⟩ := values_append.mp h
  obtain ⟨nb, hd⟩ := values_cons.mp hd
  unfold Build
  rw [List.foldl_append, List.foldl_cons]
  have nu := nBuild hc
  exact (unwind hd (nPush nu nb) nx).trans (push_spare nu nb (hd.assemble nx))

/-- The request at entry is available at any nonempty site. -/
theorem build_request (h : Values cs) (hne : cs ≠ []) (nx : Normal x) :
    Route (Build cs ⬝ x) (x ⬝ br x) := by
  cases e : cs.reverse with
  | nil => exact (hne (by simpa using congrArg List.reverse e)).elim
  | cons b ds =>
    have eq : cs = ds.reverse ++ [b] := by simpa using congrArg List.reverse e
    subst cs
    exact build_spare (cs := ds.reverse) (ds := []) (b := b) h nx

inductive Sign
  | minus
  | plus (j : Option Nat)
  deriving DecidableEq, Repr

abbrev Word := List Sign

def instr : Sign → Tm
  | .minus => G
  | .plus j => br (actor j)

def codes (Y : Word) := Y.map instr
def write (Y : Word) (x : Tm) := assemble (codes Y) x
def negatives (Y : Word) := Y.count .minus

theorem values_codes (Y : Word) : Values (codes Y) := by
  intro b hb
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hb
  cases s with
  | minus => exact nG
  | plus j => exact .one (nActor j)

theorem nWrite (Y : Word) (nx : Normal x) : Normal (write Y x) := (values_codes Y).assemble nx

@[simp] theorem write_nil (x : Tm) : write [] x = x := rfl
@[simp] theorem write_minus (Y : Word) (x : Tm) : write (.minus :: Y) x = neg (write Y x) := rfl
@[simp] theorem write_plus (j : Option Nat) (Y : Word) (x : Tm) :
    write (.plus j :: Y) x = pos j (write Y x) := by rw [pos_eq]; rfl

theorem write_append (Y Z : Word) (x : Tm) : write (Y ++ Z) x = write Y (write Z x) := by
  unfold write codes
  rw [List.map_append, assemble_append]

def pad (n : Nat) (x : Tm) := assemble (List.replicate n (br O)) x
def guard (d : Nat) (z : Tm) := assemble (List.replicate d G) z

@[simp] theorem pad_zero (x : Tm) : pad 0 x = x := rfl
@[simp] theorem pad_succ (n : Nat) (x : Tm) : pad (n+1) x = pos none (pad n x) := by
  unfold pad
  rw [List.replicate_succ]
  rfl

@[simp] theorem guard_zero (z : Tm) : guard 0 z = z := rfl
@[simp] theorem guard_succ (d : Nat) (z : Tm) : guard (d+1) z = neg (guard d z) := by
  unfold guard
  rw [List.replicate_succ]
  rfl

theorem nPad (n : Nat) (nx : Normal x) : Normal (pad n x) :=
  (values_replicate n (.one nO)).assemble nx
theorem nGuard (d : Nat) (nz : Normal z) : Normal (guard d z) :=
  (values_replicate d nG).assemble nz

/-! The ordinary and reserve writers, palette join and closed seed. -/

def writerCode (d : Nat) (Y : Word) :=
  List.replicate (negatives Y + d + 2) (br O) ++ G :: codes Y
def writer (d : Nat) (Y : Word) := Build (writerCode d Y)
def menu (d : Nat) (ys : List Word) (launch : Word) :=
  ys.foldr (fun Y t => pair (writer d Y) t) (Build (codes launch))

def reserveCode (d : Nat) (L : Tm) :=
  List.replicate (d+1) (br O) ++ G :: br L :: List.replicate d G
def H (d : Nat) (L : Tm) := M (Build (reserveCode d L)) (tag 8)
def T (d : Nat) (L z : Tm) := M L (guard d z)
def R (d : Nat) (L z : Tm) := neg (T d L z)
def terminal (Y : Word) := pos none (neg (write Y B))
def base (d : Nat) (L : Tm) (Y : Word) := pair (H d L) (pair O (terminal Y))
def seed (d : Nat) (L : Tm) (Y : Word) := G ⬝ base d L Y

variable {d : Nat} {Y A : Word} {ys : List Word}

theorem values_writer (d : Nat) (Y : Word) : Values (writerCode d Y) :=
  values_append.mpr ⟨values_replicate _ (.one nO), values_cons.mpr ⟨nG, values_codes Y⟩⟩

theorem values_reserve (d : Nat) (nL : Normal L) : Values (reserveCode d L) :=
  values_append.mpr ⟨values_replicate _ (.one nO), values_cons.mpr
    ⟨nG, values_cons.mpr ⟨.one nL, values_replicate d nG⟩⟩⟩

theorem nMenu (d : Nat) (ys : List Word) (A : Word) : Normal (menu d ys A) := by
  induction ys with
  | nil => exact nBuild (values_codes A)
  | cons Y _ ih => exact .two (nBuild (values_writer d Y)) ih

theorem nH (d : Nat) (nL : Normal L) : Normal (H d L) :=
  nM (nBuild (values_reserve d nL)) (nTag 8)

theorem nTerminal (Y : Word) : Normal (terminal Y) := nPos none (nNeg (nWrite Y nB))

theorem nBase (d : Nat) (nL : Normal L) (Y : Word) : Normal (base d L Y) :=
  .two (nH d nL) (.two nO (nTerminal Y))

theorem seed_root (d : Nat) (nL : Normal L) (Y : Word) :
    IStepAt [] (seed d L Y) (pair S (base d L Y) ⬝ pair S (base d L Y)) :=
  .root (.one .leaf) (.one .leaf) (nBase d nL Y)

theorem seed_unique (nL : Normal L) {p : List Bool} (hs : IStepAt p (seed d L Y) u) :
    p = [] ∧ u = pair S (base d L Y) ⬝ pair S (base d L Y) := by
  cases hs with
  | root => exact ⟨rfl,rfl⟩
  | left _ h => exact (nG.no_istep _ h.istep).elim
  | right _ h => exact ((nBase d nL Y).no_istep _ h.istep).elim

theorem writer_route (d : Nat) (Y : Word) (nx : Normal x) :
    Route (writer d Y ⬝ x) (G ⬝ pad (negatives Y + d + 2) (neg (write Y x))) := by
  have r := build_route (values_writer d Y) nx
  unfold writerCode at r
  rw [assemble_append] at r
  exact r

theorem reserve_route (d : Nat) (nL : Normal L) (ny : Normal y) :
    Route (H d L ⬝ y) (G ⬝ pad (d+1) (R d L (pair (tag 8) y))) := by
  have h := values_reserve d nL
  have r := build_route h (x := pair (tag 8) y) (.two (nTag 8) ny)
  unfold reserveCode at r
  rw [assemble_append] at r
  exact (Route.left (splitM (nBuild h) (nTag 8) ny)).trans r

theorem writer_field (d : Nat) (h : Y ∈ ys) (A : Word) : Field (writer d Y) (menu d ys A) := by
  induction ys with
  | nil => cases h
  | cons Z _ ih =>
    rcases List.mem_cons.mp h with rfl | hm
    · exact .left _ .self
    · exact .right _ (ih hm)

theorem launch_field (d : Nat) (ys : List Word) (A : Word) :
    Field (Build (codes A)) (menu d ys A) := by
  induction ys with
  | nil => exact .self
  | cons _ _ ih => exact .right _ ih

theorem launch_route (d : Nat) (ys : List Word) (A : Word) (nx : Normal x) :
    Route (menu d ys A ⬝ x) (G ⬝ write A x) :=
  ((launch_field d ys A).select (nMenu d ys A) nx).trans (build_route (values_codes A) nx)

/-- Literal application-tree addresses for sign tails, the delivered block
and the continuation of the marked application. -/
theorem focus_sign (s : Sign) (Y : Word) (x : Tm) :
    focus [true, true] (write (s :: Y) x) = write Y x := rfl

def delivery (d : Nat) (z b w : Tm) := pair (guard d z) (pair b (br w))

theorem focus_delivery (d : Nat) (z b w : Tm) :
    focus [true, false, true] (delivery d z b w) = b := rfl

theorem focus_event (i : Nat) (t w : Tm) : focus [false, true, true] (event i t w) = t := rfl

/-! Supply §3. A positive payment can restore an instruction of the form
`M a b` as well as a sign. These are the T and H branches in the reserve. -/

variable {f p q : Tm}

private def Live (u : Tm) : Prop := Active u ∨ ∃ a b, Field (M a b) u

private theorem spend (h : Access f z (pos none t) (neg u)) (hu : Live u) :
    ∃ f' z', Route (f ⬝ z) (f' ⬝ z') ∧ Access f' z' t u := by
  rcases hu with ha | ⟨a,b,e⟩
  · exact advance h ha
  obtain ⟨w,nw,r⟩ := pay h
  have nt := pos_tail (h.fa.norm h.fn)
  have nu := (h.fb.norm h.fn).right.right
  have nd : Normal (pair u (br w)) := .two nu (.one nw)
  have nx : Normal (pair t (pair u (br w))) := .two nt nd
  have e' : Field (M a b) (pair u (br w)) := .left _ e
  have na := (e.norm nu).of_two.1.of_one
  have nb := (e.norm nu).of_two.2.of_one
  have r' := (e'.select nd nx).trans (Route.right (splitM na nb nx))
  exact ⟨_,_,(r.trans (.right (posSplit nt nd none))).trans r', nx,.two nb nx,
    .left _ .self,.right _ (.left _ .self),
    .right _ (.left _ .self),.right _ (.right _ (.left _ .self))⟩

private theorem peelM (h : Access f z (M a b) t) :
    ∃ f' z', Route (f ⬝ z) (f' ⬝ z') ∧ Access f' z' b t := by
  have na := (h.fa.norm h.fn).of_two.1.of_one
  have nb := (h.fa.norm h.fn).of_two.2.of_one
  have np : Normal (pair b z) := .two nb h.arg
  have r := (h.fa.select h.fn h.arg).trans (Route.right (splitM na nb h.arg))
  have s := (h.za.select h.arg np).trans (Route.right (splitM na nb np))
  exact ⟨_,_,r.trans s,np,.two nb np,.left _ .self,.right _ h.zb,
    .left _ .self,.right _ (.right _ h.zb)⟩

private theorem peelPad (n : Nat) (h : Access f z (pad n t) b) :
    ∃ f' z', Route (f ⬝ z) (f' ⬝ z') ∧ Access f' z' t b := by
  induction n generalizing f z with
  | zero => exact ⟨_,_,.refl _,h⟩
  | succ n ih =>
    rw [pad_succ] at h
    obtain ⟨_,_,r,h'⟩ := peel h
    obtain ⟨_,_,s,h''⟩ := ih h'
    exact ⟨_,_,r.trans s,h''⟩

private theorem exposePad (n : Nat) (nt : Normal t) :
    ∃ f z, Route (G ⬝ pad n t) (f ⬝ z) ∧ Access f z (pad n t) t := by
  have np := nPad n nt
  have nf : Normal (pair S (pad n t)) := .two .leaf np
  have e : Field (pad n t) (pair S (pad n t)) := .right _ .self
  obtain ⟨_,_,r,h⟩ := peelPad n (t := t) ⟨nf,nf,e,e,e,e⟩
  exact ⟨_,_,(Route.ofRed (reflectG np)).trans r,h.swap⟩

private theorem payGuard (d k : Nat) (h : Access f z (pad (k+d) t) (guard d x)) (hx : Live x) :
    ∃ f' z', Route (f ⬝ z) (f' ⬝ z') ∧ Access f' z' (pad k t) x := by
  induction d generalizing f z with
  | zero => exact ⟨_,_,.refl _,h⟩
  | succ d ih =>
    rw [Nat.add_succ, pad_succ, guard_succ] at h
    have hg : Live (guard d x) := by
      cases d with
      | zero => exact hx
      | succ d => rw [guard_succ]; exact .inl (.minus .self)
    obtain ⟨_,_,r,h'⟩ := spend h hg
    obtain ⟨_,_,s,h''⟩ := ih h'
    exact ⟨_,_,r.trans s,h''⟩

/-- Grow one reserve with the exact saved mixture `pair (tag 8) z`.
Both final operands still offer this mixture and the new reserve. -/
theorem grow (hf : Normal f) (nz : Normal z) (ef : Field (H d L) f) (ez : Field (H d L) z)
    (nL : Normal L) :
    ∃ f' z', Route (f ⬝ z) (f' ⬝ z') ∧
      Access f' z' (R d L (pair (tag 8) z)) (pair (tag 8) z) := by
  let x := pair (tag 8) z
  have nx : Normal x := .two (nTag 8) nz
  have nt : Normal (T d L x) := nM nL (nGuard d nx)
  have r := (ef.select hf nz).trans (reserve_route d nL nz)
  obtain ⟨_,_,s,h⟩ := exposePad (d+1) (nNeg nt)
  rw [pad_succ] at h
  obtain ⟨_,_,r₁,h₁⟩ := spend h (.inr ⟨_,_,.self⟩)
  obtain ⟨_,_,r₂,h₂⟩ := peelM h₁.swap
  have live : Live x := .inr ⟨_,_,.right _ ez⟩
  obtain ⟨_,_,r₃,h₄⟩ := payGuard d 0 (t := R d L x)
    (by rw [Nat.zero_add]; exact h₂.swap) live
  exact ⟨_,_,(((r.trans s).trans r₁).trans r₂).trans r₃,h₄⟩

/-- Open the selected reserve and then the chosen block. The request at
the entry of a nonempty compiler site keeps the unsimplified continuation. -/
theorem deliver (h : Access f z (pos none (neg b)) (R d L x))
    (site : Field (Build cs) L) (hc : Values cs) (hne : cs ≠ []) :
    ∃ w, Normal w ∧ Route (f ⬝ z) (L ⬝ delivery d x b w) := by
  obtain ⟨f',z',r,h'⟩ := spend h (.inr ⟨_,_,.self⟩)
  have nb := (h'.fa.norm h'.fn).right.right
  have nL := (h'.fb.norm h'.fn).of_two.1.of_one
  have ng := (h'.fb.norm h'.fn).of_two.2.of_one
  let w := pair (guard d x) z'
  have nw : Normal w := .two ng h'.arg
  have eb : Field (neg b) w := .right _ h'.za
  have et : Field (T d L x) w := .right _ h'.zb
  have r₁ := (h'.fb.select h'.fn h'.arg).trans (Route.left (splitM nL ng h'.arg))
  have r₂ := (site.select nL nw).trans (build_request hc hne nw)
  have r₃ := (eb.select nw (.one nw)).trans (opening nb nw)
  have ne : Normal (pair b (br w)) := .two nb (.one nw)
  have r₄ := (et.select nw ne).trans (Route.left (splitM nL ng ne))
  exact ⟨w,nw,(((r.trans r₁).trans r₂).trans r₃).trans r₄⟩

private theorem liveWrite (Y : Word) (hx : Live x) : Live (write Y x) := by
  cases Y with
  | nil => exact hx
  | cons s Y =>
    cases s with
    | minus => rw [write_minus]; exact .inl (.minus .self)
    | plus j => rw [write_plus]; exact .inl (.plus .self)

/-- Each minus consumes exactly one padding positive. A body positive
can be discarded independently, without losing the padding partner. -/
private theorem payBody (Y : Word) (k : Nat)
    (h : Access f z (pad (k + negatives Y) t) (write Y x)) (hx : Live x) :
    ∃ f' z', Route (f ⬝ z) (f' ⬝ z') ∧ Access f' z' (pad k t) x := by
  induction Y generalizing f z with
  | nil => exact ⟨_,_,.refl _,h⟩
  | cons s Y ih =>
    cases s with
    | minus =>
      have e : negatives (.minus :: Y) = negatives Y + 1 := by simp [negatives]
      rw [e, Nat.add_succ, pad_succ, write_minus] at h
      obtain ⟨_,_,r,h'⟩ := spend h (liveWrite Y hx)
      obtain ⟨_,_,s,h''⟩ := ih h'
      exact ⟨_,_,r.trans s,h''⟩
    | plus j =>
      have e : negatives (.plus j :: Y) = negatives Y := by simp [negatives]
      rw [e, write_plus] at h
      obtain ⟨_,_,r,h'⟩ := peel h.swap
      obtain ⟨_,_,s,h''⟩ := ih h'.swap
      exact ⟨_,_,r.trans s,h''⟩

/-- The ordinary writer restores its saved base and exposes exactly the
needed suffix of its padding, with the complete body still underneath. -/
theorem deposit (d : Nat) (Y : Word) (nx : Normal x) (hx : Active x) :
    ∃ f z, Route (writer d Y ⬝ x) (f ⬝ z) ∧
      Access f z (pad (d+1) (neg (write Y x))) x := by
  have r := writer_route d Y nx
  obtain ⟨_,_,s,h⟩ := exposePad (negatives Y + d + 2) (nNeg (nWrite Y nx))
  rw [show negatives Y + d + 2 = d + 1 + negatives Y + 1 by omega, pad_succ] at h
  obtain ⟨_,_,r₁,h₁⟩ := spend h (liveWrite Y (.inl hx))
  obtain ⟨_,_,r₂,h₂⟩ := payBody Y (d+1) h₁ (.inl hx)
  exact ⟨_,_,((r.trans s).trans r₁).trans r₂,h₂⟩

/-- The saved argument contains the exact earlier stock. Both fields
of each successor are available as actual fields of the same tree. -/
inductive Stock (d : Nat) (L : Tm) (E : Word) : Nat → Tm → Prop
  | zero {x : Tm} : Field (H d L) x → Field (terminal E) x → Stock d L E 0 x
  | succ {n : Nat} {x z : Tm} : Stock d L E n z → Field z x → Field (R d L z) x →
      Stock d L E (n+1) x

variable {E : Word} {n : Nat}

theorem Stock.lift (h : Stock d L E n x) (e : Field x y) : Stock d L E n y := by
  cases h with
  | zero h t => exact .zero (h.trans e) (t.trans e)
  | succ h z r => exact .succ h (z.trans e) (r.trans e)

theorem Stock.fields (h : Stock d L E n x) : Field (H d L) x ∧ Field (terminal E) x := by
  induction h with
  | zero h t => exact ⟨h,t⟩
  | succ _ e _ ih => exact ⟨ih.1.trans e,ih.2.trans e⟩

/-- Prepare arbitrarily many nested reserves from the same closed seed. -/
theorem prepare (n : Nat) (d : Nat) (nL : Normal L) (E : Word) :
    ∃ f z x, Route (seed d L E) (f ⬝ z) ∧ Access f z x x ∧ Stock d L E n x := by
  induction n with
  | zero =>
    have nx := nBase d nL E
    have nf : Normal (pair S (base d L E)) := .two .leaf nx
    have e : Field (base d L E) (pair S (base d L E)) := .right _ .self
    exact ⟨_,_,_,.ofRed (reflectG nx),⟨nf,nf,e,e,e,e⟩,
      .zero (.left _ .self) (.right _ (.right _ .self))⟩
  | succ n ih =>
    obtain ⟨f,z,x,r,h,stock⟩ := ih
    have ef := stock.fields.1.trans h.fa
    have ez := stock.fields.1.trans h.za
    obtain ⟨f',z',s,h'⟩ := grow h.fn h.arg ef ez nL
    have old := stock.lift (h.za.trans (Field.right (tag 8) .self))
    -- Both fields are present in each operand, possibly without a
    -- common enclosing pair. Reflect the argument to get one shared tree.
    have nr := h'.fa.norm h'.fn
    have hnew : Stock d L E (n+1) z' := .succ old h'.zb h'.za
    have q := (h'.fa.select h'.fn h'.arg).trans
      (negativeReflect nr.right.right h'.arg)
    have np : Normal (pair S z') := .two .leaf h'.arg
    have e : Field z' (pair S z') := .right _ .self
    exact ⟨_,_,_,(r.trans s).trans q,⟨np,np,e,e,e,e⟩,hnew⟩

/-- List order is the order encountered by following RLR after each body.
No quotienting by the sizes of the saved requests or guards is used. -/
inductive Chain (d : Nat) (E : Word) : List Word → Tm → Prop
  | nil {z w : Tm} : Chain d E [] (delivery d z (write E B) w)
  | cons {Y : Word} {Ys : List Word} {x z w : Tm} : Chain d E Ys x →
      Chain d E (Y :: Ys) (delivery d z (write Y x) w)

theorem begin_delivery (n : Nat) (d : Nat) (nL : Normal L) (E : Word)
    (site : Field (Build cs) L) (hc : Values cs) (hne : cs ≠ []) :
    ∃ z w, Stock d L E n z ∧ Normal (delivery d z (write E B) w) ∧
      Route (seed d L E) (L ⬝ delivery d z (write E B) w) := by
  obtain ⟨f,y,x,r,h,stock⟩ := prepare (n+1) d nL E
  have et := stock.fields.2
  cases stock with
  | @succ _ _ z old ez er =>
    have a : Access f y (terminal E) (R d L z) :=
      ⟨h.fn,h.arg,et.trans h.fa,er.trans h.fa,et.trans h.za,er.trans h.za⟩
    obtain ⟨w,nw,s⟩ := deliver a site hc hne
    have nz := ez.norm (h.fa.norm h.fn)
    exact ⟨z,w,old,.two (nGuard d nz) (.two (nWrite E nB) (.one nw)),r.trans s⟩

/-- An ordinary write consumes one saved reserve. Its new data block
retains the entire earlier input as the actual continuation. -/
theorem write_step (hd : 0 < d) (nL : Normal L)
    (s : Stock d L E (n+1) z) (nx : Normal (delivery d z b w))
    (e : Field (writer d Y) L) (site : Field (Build cs) L) (hc : Values cs) (hne : cs ≠ []) :
    ∃ z' w', Stock d L E n z' ∧ Normal (delivery d z' (write Y (delivery d z b w)) w') ∧
      Route (L ⬝ delivery d z b w) (L ⬝ delivery d z' (write Y (delivery d z b w)) w') := by
  let x := delivery d z b w
  have eg : Field (guard d z) x := .left _ .self
  have ax : Active x := by
    cases d with
    | zero => omega
    | succ d => rw [guard_succ] at eg; exact .minus eg
  obtain ⟨_,_,r,h⟩ := deposit d Y nx ax
  have live : Live z := .inr ⟨_,_,s.fields.1⟩
  have hg := (h.swap.choose eg).swap
  rw [Nat.add_comm d 1] at hg
  obtain ⟨_,_,r',h'⟩ := payGuard d 1 hg live
  rw [pad_succ, pad_zero] at h'
  cases s with
  | @succ _ _ z' old ez er =>
    obtain ⟨w',nw,q⟩ := deliver (h'.swap.choose er).swap site hc hne
    have nz' := ez.norm (h'.fb.norm h'.fn)
    exact ⟨z',w',old,.two (nGuard d nz') (.two (nWrite Y nx) (.one nw)),
      (((e.select nL nx).trans r).trans r').trans q⟩

private theorem feed (hd : 0 < d) (nL : Normal L)
    (site : Field (Build cs) L) (hc : Values cs) (hne : cs ≠ [])
    (todo : List Word) (palette : ∀ Y ∈ todo, Field (writer d Y) L)
    {Ys : List Word} (s : Stock d L E todo.length z) (nx : Normal (delivery d z b w))
    (chain : Chain d E Ys (delivery d z b w)) :
    ∃ x, Chain d E (todo.reverse ++ Ys) x ∧ Normal x ∧ Route (L ⬝ delivery d z b w) (L ⬝ x) := by
  induction todo generalizing z b w Ys with
  | nil => exact ⟨_,chain,nx,.refl _⟩
  | cons Y todo ih =>
    obtain ⟨_,_,s',nx',r⟩ := write_step hd nL s nx
      (palette Y (List.mem_cons_self ..)) site hc hne
    obtain ⟨u,c,nu,r'⟩ := ih (fun Z hz => palette Z (List.mem_cons_of_mem _ hz))
      s' nx' (Chain.cons chain)
    rw [List.reverse_cons,List.append_assoc]
    exact ⟨u,c,nu,r.trans r'⟩

/-- One fixed seed realizes any finite list drawn from its palette.
The result is an actual G call on the launch word over that chain.
This is a constructive reachability statement about the chosen branches. -/
theorem supply (hd : 0 < d) (ha : A ≠ []) (E : Word) (Ys : List Word)
    (hp : ∀ Y ∈ Ys, Y ∈ ys) :
    ∃ x, Chain d E Ys x ∧ Normal x ∧ Route (seed d (menu d ys A) E) (G ⬝ write A x) := by
  have nL := nMenu d ys A
  have site := launch_field d ys A
  have hc := values_codes A
  have hne : codes A ≠ [] := by simpa [codes] using ha
  obtain ⟨z,w,s,nx,r⟩ := begin_delivery Ys.reverse.length d nL E site hc hne
  have palette : ∀ Y ∈ Ys.reverse, Field (writer d Y) (menu d ys A) :=
    fun Y h => writer_field d (hp Y (List.mem_reverse.mp h)) A
  obtain ⟨x,c,nx',r'⟩ := feed hd nL site hc hne Ys.reverse palette s nx .nil
  rw [List.reverse_reverse,List.append_nil] at c
  exact ⟨x,c,nx',(r.trans r').trans (launch_route d ys A nx')⟩

end G3.Supply
