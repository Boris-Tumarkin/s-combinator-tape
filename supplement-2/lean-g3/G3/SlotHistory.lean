import G3.CheckedRows
import G3.Ports

/-!
A whole history of rows with fixed guesses, using the actual sign
compatibility test at every matched column. A row is labeled only once
even when it is visited by both neighbors.
-/
namespace G3.Vertical.SlotHistory
open Orbit Orbit.Machine Horizontal Horizontal.Raw

variable {m n : Nat} {M : Machine m n} {x : Config m n} {a d z : Raw m n}
    {f g : Assignment n}

def Points (M : Machine m n) (g : Assignment n) (d : Raw m n) : Prop :=
  ∀ i, g i (color d.head.kind) = outgoing M d i

def single (M : Machine m n) (d : Raw m n) : Assignment n :=
  fun i c => if c = color d.head.kind then outgoing M d i else none

def both (M : Machine m n) (a b : Raw m n) : Assignment n :=
  fun i c => if c = color a.head.kind then outgoing M a i else single M b i c

theorem single_ok (M : Machine m n) (a : Raw m n) : Points M (single M a) a :=
  fun _ => by simp [single]

theorem both_ok {k : Kind} {b : Raw m n} (M : Machine m n)
    (h : a.head.kind.Next k) (i : k.Next b.head.kind) :
    Points M (both M a b) a ∧ Points M (both M a b) b := by
  exact ⟨fun _ => by simp [both],fun _ => by simp [both,single,(neighbor_colors h i).symm]⟩

def later (M : Machine m n) (p : Row (Config m n)) (k : Kind) : Row (Config m n) :=
  ⟨k,p.width+1,(advance M.step p.state).cfg⟩

def first (M : Machine m n) (x : Config m n) := emit M (initial x)

def second (M : Machine m n) (x : Config m n) := emit M (later M (initial x) .S)

/-- The initial guesses and the second header are fixed by the input. -/
inductive Through (M : Machine m n) (x : Config m n) : Raw m n → Assignment n → Prop where
  | start {g : Assignment n} : Valid M (second M x) →
      Cross M (first M x) (single M (second M x)) (second M x) g →
      Through M x (second M x) g
  | more {d q e : Raw m n} {f g h : Assignment n} :
      Through M x d f → Valid M q → Cross M d f q g →
      Valid M e → Cross M q g e h → q.head.kind.Next e.head.kind → Through M x e h

theorem Through.sound (h : Through M x d f) : Prefix M x d := by
  induction h with
  | start v c => exact .first v ⟨c.sound,rfl⟩
  | more _ v c w e k ih => exact .more ih v c.sound w ⟨e.sound,k.clock.1⟩

def Last (M : Machine m n) (x : Config m n) (z : Raw m n) (g : Assignment n) : Prop :=
  Valid M z ∧ z.head.kind = .F ∧ (∀ i, g (z.count+1) i = none) ∧
  ∃ d f, Through M x d f ∧ Cross M d f z g

theorem Last.sound (h : Last M x z g) : Finish M x z := by
  obtain ⟨v,k,_,_,_,p,c⟩ := h
  exact ⟨v,k,_,p.sound,c.sound⟩

variable {p q : Row (Config m n)}

theorem fits_later (h : Fits M p) {k : Kind} (i : p.kind.Next k) :
    Fits M (later M p k) := by
  have a := h.size
  have b := h.parity
  have c := h.new
  have d := i.clock.1
  have e : height (advance M.step (later M p k).state).cfg ≤
      height (advance M.step p.state).cfg + 1 := by
    let z := (later M p k).state
    change height (advance M.step z).cfg ≤ height z.cfg + 1
    simp only [advance]
    split
    · exact M.growth _
    · omega
  refine ⟨by simp only [later]; omega,by simp only [later]; omega,
    by simp only [later]; omega,?_⟩
  change height (advance M.step (later M p k).state).cfg < p.width + 1 - 3
  omega

private theorem compare_later (h : Fits M p) {k : Kind} (i : p.kind.Next k) :
    Compare (emit M p) (emit M (later M p k)) :=
  compare_complete h (fits_later h i) ⟨i,rfl,rfl⟩

/-- The last D has committed to the next Q, but the next Q has yet
to choose its other neighbor. -/
private def Pending (M : Machine m n) (x : Config m n) (p : Row (Config m n)) : Prop :=
  Fits M p ∧ ∃ d f, Through M x d f ∧ d.head.kind.Next p.kind ∧
    Compare d (emit M p) ∧ Points M f (emit M p)

private theorem start_pending (M : Machine m n) (x : Config m n) :
    Pending M x (later M (later M (initial x) .S) .R3) := by
  have a := initial_fit M x
  have b := fits_later a .launch
  let q := emit M (later M (later M (initial x) .S) .R3)
  obtain ⟨u,v⟩ := both_ok (a := first M x) (b := q) M .launch .second
  have h := cross_complete (compare_later a .launch) (single_ok M (second M x)) u
  exact ⟨fits_later b .second,_,_,.start b.valid h,.second,compare_later b .second,v⟩

private theorem Pending.extend (h : Pending M x p) {k l : Kind} (i : p.kind.Next k)
    (j : k.Next l) : Pending M x (later M (later M p k) l) := by
  obtain ⟨hp,d,f,t,r,c,a⟩ := h
  have hk := fits_later hp i
  let e := emit M (later M p k)
  let u := emit M (later M (later M p k) l)
  obtain ⟨b,g⟩ := both_ok (a := d) (b := e) M r i
  obtain ⟨z,v⟩ := both_ok (a := emit M p) (b := u) M i j
  exact ⟨fits_later hk j,_,_,.more t hp.valid (cross_complete c a b)
    hk.valid (cross_complete (compare_later hp i) g z) i,j,compare_later hk j,v⟩

private theorem stage (M : Machine m n) (x : Config m n) (s : Nat) :
    Pending M x ⟨.R3,width x + 2 + 4*s,run M.step x s⟩ := by
  induction s with
  | zero =>
    simpa [initial,later,advance,Row.state,Kind.phase,Kind.initial,run] using start_pending M x
  | succ s ih =>
    have h := (ih.extend .interior .one).extend .two .three
    rw [Nat.mul_succ,← Nat.add_assoc]
    simpa [later,advance,Row.state,Kind.phase,Kind.initial,run] using h

private theorem terminal_guess (M : Machine m n) (w : a.row.width = d.row.width + 1) :
    ∀ i, single M d (a.count+1) i = none := by
  change a.count + 3 = d.count + 3 + 1 at w
  have e : a.count + 1 = d.count + 2 := by omega
  intro i
  simp [single,outgoing,e,(suffix_ports M d).2.2.2]

theorem complete (M : Machine m n) (x : Config m n) (s : Nat) :
    let p : Row (Config m n) := ⟨.F,width x + 4 + 4*s,run M.step x s⟩
    Fits M p ∧ ∃ g, Last M x (emit M p) g := by
  have h := (stage M x s).extend .penultimate .final
  have e : width x + 2 + 4*s + 2 = width x + 4 + 4*s := by omega
  let p : Row (Config m n) := ⟨.F,width x + 4 + 4*s,run M.step x s⟩
  have u : Pending M x p := by
    simpa [p,later,advance,Row.state,Kind.phase,Kind.initial,e] using h
  obtain ⟨hp,d,f,t,_,c,a⟩ := u
  have v := t.sound.valid
  have fw : Forward M.step d.row (emit M p).row := by
    rcases c.sound v hp.valid with w | w
    · exact w
    · have bad : Kind.Next .F d.row.kind := w.kind
      cases bad
  exact ⟨hp,_,hp.valid,rfl,terminal_guess M fw.width,d,f,t,cross_complete c a (single_ok M d)⟩

def Event (M : Machine m n) (x : Config m n) (s j : Nat)
    (old new : Config m n) : Prop :=
  ∃ z g, Last M x z g ∧ index (width x) z.row = s ∧ z.head.mark = some j ∧
    z.row.cfg = old ∧ z.prediction = new

theorem event_iff {s j : Nat} {old new : Config m n} :
    Event M x s j old new ↔
    old = run M.step x s ∧ new = M.step old ∧ j = tag old.control (M.top old) := by
  constructor
  · rintro ⟨z,g,h,k,e,u,v⟩
    exact Vertical.event_iff.mp ⟨z,h.sound,k,e,u,v⟩
  · rintro ⟨rfl,rfl,rfl⟩
    obtain ⟨f,_,h⟩ := complete M x s
    refine ⟨_,_,h,?_,?_,?_,?_⟩
    · rw [f.row_eq]
      unfold index
      dsimp
      omega
    · rw [h.1.event h.2.1,f.row_eq]
    · rw [f.row_eq]
    · rw [h.1.correct,f.row_eq]
      simp [advance,Row.state,Kind.phase,Kind.initial]

theorem halt_iff (M : Machine m n) (x : Config m n) :
    (∃ s old new, Event M x s 10 old new) ↔ ∃ s, (run M.step x s).control.val = m := by
  rw [← Machine.halt_iff M (width x) x]
  simp only [event_iff,report_iff]

end G3.Vertical.SlotHistory
