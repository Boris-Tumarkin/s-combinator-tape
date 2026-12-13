import G3.Vertical

/-!
Soundness and completeness at the level of checked column words. The
physical D-to-Q comparisons are unoriented. Only a Q end packet checks
that the next D header advances the phase.
-/
namespace G3.Vertical
open Orbit Orbit.Machine Horizontal Horizontal.Raw

variable {m n : Nat} {M : Machine m n} {x : Config m n} {a d z : Raw m n}

def width (x : Config m n) : Nat :=
  let w := max 12 (7 + height x)
  w + w % 2

def initial (x : Config m n) : Row (Config m n) := ⟨.I, width x, x⟩

private theorem fit {p : Row (Config m n)} {i : Nat}
    (e : p.state = run (advance M.step) (start (width x) x) i) :
    Fits M p := by
  apply fits_run _ _ _ e <;> simp only [width] <;> omega

theorem initial_fit (M : Machine m n) (x : Config m n) : Fits M (initial x) :=
  fit (M := M) (x := x) (i := 0) rfl

def Arrow (a d : Raw m n) : Prop :=
  Compare a d ∧ d.head.kind.phase = (a.head.kind.phase + 1) % 4

theorem Arrow.joined (h : Arrow a d) (ha : Valid M a) (hd : Valid M d) :
    Joined M.step a.row d.row := ⟨h.1.sound ha hd,h.2⟩

inductive Prefix (M : Machine m n) (x : Config m n) : Raw m n → Prop where
  | first {d : Raw m n} : Valid M d → Arrow (emit M (initial x)) d → Prefix M x d
  | more {d q e : Raw m n} : Prefix M x d → Valid M q → Compare d q →
      Valid M e → Arrow q e → Prefix M x e

theorem Prefix.valid (h : Prefix M x d) : Valid M d := by cases h <;> assumption

theorem Prefix.sound (h : Prefix M x d) : ThroughD M.step (width x) x d.row := by
  induction h with
  | first v e =>
    have t := e.joined (initial_fit M x).valid v
    rw [(initial_fit M x).row_eq] at t
    exact .first t
  | more hd v c u e ih => exact .more ih (c.sound hd.valid v) (e.joined v u)

def Finish (M : Machine m n) (x : Config m n) (z : Raw m n) : Prop :=
  Valid M z ∧ z.head.kind = .F ∧ ∃ d, Prefix M x d ∧ Compare d z

theorem Finish.sound (h : Finish M x z) : Final M.step (width x) x z.row := by
  obtain ⟨v,g,d,hd,c⟩ := h
  exact ⟨g,_,hd.sound,c.sound hd.valid v⟩

private def next (M : Machine m n) (p : Row (Config m n)) (k : Kind) :
    Row (Config m n) := ⟨k,p.width+1,(advance M.step p.state).cfg⟩

private theorem follows {p : Row (Config m n)} {k : Kind}
    (h : p.kind.Next k) : Forward M.step p (next M p k) := ⟨h,rfl,rfl⟩

private def Reached (M : Machine m n) (x : Config m n) (p : Row (Config m n)) : Prop :=
  ∃ i, p.state = run (advance M.step) (start (width x) x) i

private theorem Reached.fits {p : Row (Config m n)} (h : Reached M x p) :
    Fits M p := by
  obtain ⟨_,e⟩ := h
  exact fit e

private theorem Reached.after {p : Row (Config m n)} (h : Reached M x p) {k : Kind}
    (i : p.kind.Next k) : Reached M x (next M p k) := by
  obtain ⟨j,e⟩ := h
  exact ⟨j+1,by rw [(follows i).state,e]; rfl⟩

private theorem Reached.arrow {p : Row (Config m n)} (h : Reached M x p) {k : Kind}
    (i : p.kind.Next k) : Arrow (emit M p) (emit M (next M p k)) :=
  ⟨compare_complete h.fits (h.after i).fits (follows i),i.clock.1⟩

private def AtQ (M : Machine m n) (x : Config m n) (p : Row (Config m n)) : Prop :=
  Reached M x p ∧ ∃ d, Prefix M x d ∧ Compare d (emit M p)

private theorem AtQ.extend {p : Row (Config m n)} (h : AtQ M x p) {k l : Kind}
    (i : p.kind.Next k) (j : k.Next l) : AtQ M x (next M (next M p k) l) := by
  obtain ⟨hp,d,hd,c⟩ := h
  have hk := hp.after i
  exact ⟨hk.after j,_,.more hd hp.fits.valid c hk.fits.valid (hp.arrow i),(hk.arrow j).1⟩

private theorem stage (M : Machine m n) (x : Config m n) (s : Nat) :
    AtQ M x ⟨.R3,width x + 2 + 4*s,run M.step x s⟩ := by
  induction s with
  | zero =>
    have a : Reached M x (initial x) := ⟨0,rfl⟩
    have b := a.after .launch
    have c : AtQ M x (next M (next M (initial x) .S) .R3) :=
      ⟨b.after .second,_,.first b.fits.valid (a.arrow .launch),(b.arrow .second).1⟩
    simpa [initial,next,advance,Row.state,Kind.phase,Kind.initial,run] using c
  | succ s ih =>
    have h := (ih.extend .interior .one).extend .two .three
    rw [Nat.mul_succ,← Nat.add_assoc]
    simpa [next,advance,Row.state,Kind.phase,Kind.initial,run] using h

theorem finish_complete (M : Machine m n) (x : Config m n) (s : Nat) :
    Finish M x (emit M ⟨.F,width x + 4 + 4*s,run M.step x s⟩) := by
  have h := (stage M x s).extend .penultimate .final
  have e : width x + 2 + 4*s + 2 = width x + 4 + 4*s := by omega
  have u : AtQ M x ⟨.F,width x + 4 + 4*s,run M.step x s⟩ := by
    simpa [next,advance,Row.state,Kind.phase,Kind.initial,e] using h
  exact ⟨u.1.fits.valid,rfl,u.2⟩

/-- The data exposed by a marked header and its two printed tracks. -/
def Event (M : Machine m n) (x : Config m n) (s j : Nat)
    (old new : Config m n) : Prop :=
  ∃ z, Finish M x z ∧ index (width x) z.row = s ∧ z.head.mark = some j ∧
    z.row.cfg = old ∧ z.prediction = new

theorem event_iff {s j : Nat} {old new : Config m n} :
    Event M x s j old new ↔
    old = run M.step x s ∧ new = M.step old ∧ j = tag old.control (M.top old) := by
  constructor
  · rintro ⟨z,h,rfl,e,rfl,rfl⟩
    rw [h.1.event h.2.1] at e
    exact report_iff.mp ⟨z.row,h.sound,rfl,Option.some.inj e,rfl,h.1.correct.symm⟩
  · rintro ⟨rfl,rfl,rfl⟩
    let z : Row (Config m n) := ⟨.F,width x + 4 + 4*s,run M.step x s⟩
    have h := finish_complete M x s
    have f : Fits M z := fit (x := x) (i := 4 + 4*s) (by rw [run_event]; rfl)
    refine ⟨_,h,?_,?_,?_,?_⟩
    · rw [f.row_eq]
      unfold index z
      dsimp
      omega
    · rw [h.1.event h.2.1, f.row_eq]
    · rw [f.row_eq]
    · rw [h.1.correct,f.row_eq]
      simp [z,advance,Row.state,Kind.phase,Kind.initial]

theorem halt_iff (M : Machine m n) (x : Config m n) :
    (∃ s old new, Event M x s 10 old new) ↔ ∃ s, (run M.step x s).control.val = m := by
  rw [← Machine.halt_iff M (width x) x]
  simp only [event_iff,report_iff]

end G3.Vertical
