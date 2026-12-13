import G3.Routes

/- Trace §5. The two positions are concrete subtrees, not string variables.
   "choose" consumes no signs and descends through actual pair fields. -/
namespace G3
open STape STape.Tm

variable {f z a b t u x y w v : Tm} {j : Option Nat} {i : Nat}

theorem pos_eq (j : Option Nat) (t : Tm) : pos j t = M (actor j) t := by
  cases j <;> rfl

theorem pos_tail (ht : Normal (pos j t)) : Normal t := ht.right.right

theorem posSplit (ht : Normal t) (hz : Normal z) (j : Option Nat) :
    IRed (pos j t ⬝ z) ((actor j ⬝ pair t z) ⬝ (z ⬝ pair t z)) := by
  rw [pos_eq]
  exact splitM (nActor j) ht hz

/-- Every field of x is also available as a field of y. -/
def Incl (x y : Tm) : Prop := ∀ {a}, Field a x → Field a y

structure Access (f z a b : Tm) : Prop where
  fn : Normal f
  arg : Normal z
  fa : Field a f
  fb : Field b f
  za : Field a z
  zb : Field b z

theorem Access.swap (h : Access f z a b) : Access f z b a :=
  ⟨h.fn,h.arg,h.fb,h.fa,h.zb,h.za⟩

theorem Access.choose (h : Access f z a b) (e : Field x a) : Access f z x b :=
  ⟨h.fn,h.arg,e.trans h.fa,h.fb,e.trans h.za,h.zb⟩

/-- Ordinary positive deletion, without losing the other position. -/
theorem peel (h : Access f z (pos j t) b) :
    ∃ f' z', Route (f ⬝ z) (f' ⬝ z') ∧ Access f' z' t b := by
  have nt := pos_tail (h.fa.norm h.fn)
  have nz := h.arg
  have np : Normal (pair t z) := .two nt nz
  have r := (h.fa.select h.fn nz).trans (Route.right (posSplit nt nz j))
  have s := (h.za.select nz np).trans (Route.right (posSplit nt np j))
  exact ⟨_,_,r.trans s,np,.two nt np,.left _ .self,.right _ h.zb,
    .left _ .self,.right _ (.right _ h.zb)⟩

/-- Use a request from this very positive, then select this same copy on
    the opened negative. No operation on an unverified equality of holes. -/
theorem pay (h : Access f z (pos j t) (neg u)) :
    ∃ w, Normal w ∧ Route (f ⬝ z) (pos j t ⬝ pair u (br w)) := by
  have nt := pos_tail (h.fa.norm h.fn)
  have nu := (h.fb.norm h.fn).right.right
  have nw : Normal (pair t z) := .two nt h.arg
  have r := (h.fa.select h.fn h.arg).trans (Route.left (posSplit nt h.arg j))
  have hneg : Field (neg u) (pair t z) := .right _ h.zb
  have hpos : Field (pos j t) (pair t z) := .right _ h.za
  exact ⟨_,nw, ((((r.trans (tag_request j nw)).trans
    (hneg.select nw (.one nw))).trans (opening nu nw)).trans
    (hpos.select nw (.two nu (.one nw))))⟩

inductive Active (u : Tm) : Prop
| minus {x : Tm} : Field (neg x) u → Active u
| plus {j : Option Nat} {x : Tm} : Field (pos j x) u → Active u

/-- Either polarity in the opened tail suffices to get both positions back. -/
theorem restore (ha : Active u) (nu : Normal u) (nw : Normal w) (nt : Normal t) :
    ∃ f' z', Route (pair u (br w) ⬝ pair t (pair u (br w))) (f' ⬝ z') ∧
      Access f' z' t u := by
  have nd : Normal (pair u (br w)) := .two nu (.one nw)
  have nx : Normal (pair t (pair u (br w))) := .two nt nd
  cases ha with
  | @minus x e =>
    have e' : Field (neg x) (pair u (br w)) := .left _ e
    have q := (e'.select nd nx).trans (negativeReflect (e.norm nu).right.right nx)
    exact ⟨_,_,q,.two .leaf nx,.two .leaf nx,
      .right _ (.left _ .self),.right _ (.right _ (.left _ .self)),
      .right _ (.left _ .self),.right _ (.right _ (.left _ .self))⟩
  | @plus k x e =>
    have e' : Field (pos k x) (pair u (br w)) := .left _ e
    have n := pos_tail (e.norm nu)
    have q := (e'.select nd nx).trans (Route.right (posSplit n nx k))
    exact ⟨_,_,q,nx,.two n nx,
      .left _ .self,.right _ (.left _ .self),
      .right _ (.left _ .self),.right _ (.right _ (.left _ .self))⟩

theorem advance (h : Access f z (pos j t) (neg u)) (ha : Active u) :
    ∃ f' z', Route (f ⬝ z) (f' ⬝ z') ∧ Access f' z' t u := by
  obtain ⟨w,nw,r⟩ := pay h
  have nt := pos_tail (h.fa.norm h.fn)
  have nu := (h.fb.norm h.fn).right.right
  obtain ⟨f',z',s,h'⟩ := restore ha nu nw nt
  exact ⟨_,_, (r.trans (.right (posSplit nt (.two nu (.one nw)) j))).trans s,h'⟩

inductive ReadingTo (i : Nat) : Tm → Tm → Prop
| stop {t : Tm} : ReadingTo i (pos (some i) t) (neg B)
| swap {a b : Tm} : ReadingTo i b a → ReadingTo i a b
| choose {a b x : Tm} : Field x a → ReadingTo i x b → ReadingTo i a b
| discard {j : Option Nat} {t b : Tm} : ReadingTo i t b → ReadingTo i (pos j t) b
| pair {j : Option Nat} {t u : Tm} : Active u → ReadingTo i t u → ReadingTo i (pos j t) (neg u)

def Witness (i : Nat) (s : Tm) :=
  ∃ t w, Normal t ∧ Normal w ∧ Route s (event i t w)

theorem Witness.back (r : Route x y) (h : Witness i y) : Witness i x := by
  obtain ⟨t,w,nt,nw,h⟩ := h
  exact ⟨t,w,nt,nw,r.trans h⟩

theorem realize (rd : ReadingTo i a b) (h : Access f z a b) : Witness i (f ⬝ z) := by
  induction rd generalizing f z with
  | stop =>
    obtain ⟨w,nw,r⟩ := pay h
    exact ⟨_,_,pos_tail (h.fa.norm h.fn),nw,r⟩
  | swap _ ih => exact ih h.swap
  | choose e _ ih => exact ih (h.choose e)
  | discard _ ih =>
    obtain ⟨_,_,r,h'⟩ := peel h
    exact Witness.back r (ih h')
  | pair ha _ ih =>
    obtain ⟨_,_,r,h'⟩ := advance h ha
    exact Witness.back r (ih h')

theorem from_launch (nx : Normal x) (rd : ReadingTo i x x) : Witness i (G ⬝ x) :=
  Witness.back (.ofRed (reflectG nx))
    (realize rd ⟨.two .leaf nx,.two .leaf nx,.right _ .self,
      .right _ .self,.right _ .self,.right _ .self⟩)

/-- Actual nonempty example using an ordinary positive, a negative and the mark. -/
theorem example_mark (i : Nat) :
    Witness i (G ⬝ pos none (pos (some i) (neg B))) := by
  apply from_launch (nPos _ (nPos _ (nNeg nB)))
  exact .discard (.swap (.discard (.discard (.swap .stop))))

end G3
