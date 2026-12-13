import G3.Palette

/-!
The concrete palette version of the event theorem. The inductive
witness records the list of variable packets in physical order.
-/
namespace G3.PacketRows
open Orbit Orbit.Machine Horizontal Horizontal.Raw Vertical
open Vertical.SlotHistory (later Points single both both_ok single_ok)

variable {m n : Nat} {M : Machine m n} {x : Config m n} {a d z : Strip m n}
  {xs : List (Packet m n)} {p : Row (Config m n)}

def items (a : Strip m n) (nextD : Option (Token m n)) (terminal : Bool) :
    List (Packet m n) :=
  (List.range a.width).filterMap (fun i =>
    if i+1 < a.width ∧ (a.atPos i).role = true ∧ (terminal = true → i+2 ≠ a.width) then
      some (a.atPos i,a.atPos (i+1),if i+2 = a.width then nextD else none)
    else none)

theorem Uses.mem {o : Option (Token m n)} {b : Bool} (h : Uses M a o b) :
    ∀ p ∈ items a o b, p ∈ palette M := by
  intro p hp
  obtain ⟨i,_,e⟩ := List.mem_filterMap.mp hp
  split at e
  next k => cases e; exact h i k.1 k.2.1 k.2.2
  · contradiction

/-- One step is one physical Q,D pair. The Q end packet also contains
the actual next D header. No orientation is imposed on D-to-Q tests. -/
inductive Written (M : Machine m n) (x : Config m n) :
    Strip m n → List (Packet m n) → Prop where
  | first {d : Strip m n} : Packed M d → (d.atPos 0).B M = firstD M x →
      Facing M (launch M x) d → Advances (launch M x) d → Uses M d none false →
      Written M x d (items d none false)
  | more {d q e : Strip m n} {xs : List (Packet m n)} :
      Written M x d xs → Packed M q → Facing M d q → Packed M e → Facing M q e →
      Advances q e → Uses M q (some (e.atPos 0)) false → Uses M e none false →
      Written M x e (xs ++ items q (some (e.atPos 0)) false ++ items e none false)

theorem Written.sound (h : Written M x d xs) : Through M x d := by
  induction h with
  | first p q c k _ => exact .start p q c k
  | more _ p c q t k _ _ ih => exact .more ih p c q t k

theorem Written.mem (h : Written M x d xs) : ∀ p ∈ xs, p ∈ palette M := by
  induction h with
  | first _ _ _ _ u => exact u.mem
  | more _ _ _ _ _ _ q e ih =>
    intro p hp
    rcases List.mem_append.mp hp with a|b
    · rcases List.mem_append.mp a with t|t
      · exact ih _ t
      · exact q.mem _ t
    · exact e.mem _ b

def Produced (M : Machine m n) (x : Config m n) (z : Strip m n)
    (xs : List (Packet m n)) : Prop :=
  Packed M z ∧ Terminal M z ∧ Uses M z none true ∧
    ∃ d ys, Written M x d ys ∧ Facing M d z ∧ xs = ys ++ items z none true

theorem Produced.sound (h : Produced M x z xs) : Last M x z := by
  obtain ⟨p,t,_,_,_,w,c,_⟩ := h
  exact ⟨p,t,_,w.sound,c⟩

theorem Produced.mem (h : Produced M x z xs) : ∀ p ∈ xs, p ∈ palette M := by
  obtain ⟨_,_,e,_,_,w,_,rfl⟩ := h
  intro p hp
  rcases List.mem_append.mp hp with i|i
  · exact w.mem _ i
  · exact e.mem _ i

private theorem fits_after (h : Fits M p) {k : Kind} (i : p.kind.Next k) :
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

private theorem compare_after (h : Fits M p) {k : Kind} (i : p.kind.Next k) :
    Compare (emit M p) (emit M (later M p k)) :=
  compare_complete h (fits_after h i) ⟨i,rfl,rfl⟩

private def Pending (M : Machine m n) (x : Config m n) (p : Row (Config m n)) : Prop :=
  Fits M p ∧ roleA p.kind 0 = true ∧
    ∃ d f xs, Written M x (make M d f) xs ∧ Valid M d ∧ d.head.kind.Next p.kind ∧
    Compare d (emit M p) ∧ Points M f (emit M p)

private theorem start_pending (M : Machine m n) (x : Config m n) :
    Pending M x (later M (later M (initial x) .S) .R3) := by
  have a := initial_fit M x
  have b := fits_after a .launch
  let q := emit M (later M (later M (initial x) .S) .R3)
  let d := SlotHistory.second M x
  let f := both M (SlotHistory.first M x) q
  obtain ⟨u,v⟩ := both_ok (a := SlotHistory.first M x) (b := q) M .launch .second
  have h := cross_complete (compare_after a .launch) (single_ok M d) u
  have vd : Valid M d := b.valid
  have side : roleA d.head.kind 0 = false := by change roleA .S 0 = false; decide
  have hd : (token M d f 0).B M = firstD M x := by
    rw [token_B vd f (show 0 < d.row.width by change 0 < d.count+3; omega) side]
    rfl
  exact ⟨fits_after b .second,by change roleA .R3 0 = true; decide,d,f,_,
    .first (make_packed vd f) hd (make_facing a.valid vd h) .launch
      (useD vd f (by change Kind.S ≠ .I; decide) side),vd,.second,compare_after b .second,v⟩

private theorem later_kind {a b : Kind} (h : a.Next b) : b ≠ .I :=
  fun e => by have t := h.clock.2; rw [e] at t; contradiction

private theorem Pending.extend (h : Pending M x p) {k l : Kind} (i : p.kind.Next k)
    (j : k.Next l) : Pending M x (later M (later M p k) l) := by
  obtain ⟨hp,role,d,f,_,t,vd,r,c,a⟩ := h
  have hk := fits_after hp i
  let e := emit M (later M p k)
  let u := emit M (later M (later M p k) l)
  obtain ⟨b,g⟩ := both_ok (a := d) (b := e) M r i
  obtain ⟨z,v⟩ := both_ok (a := emit M p) (b := u) M i j
  have side : roleA k 0 = false := by
    have := opposite i 0
    cases t : roleA k 0
    · rfl
    · exact (this (role.trans t.symm)).elim
  have last : roleA l 0 = true := by
    have := opposite j 0
    cases t : roleA l 0
    · exact (this (side.trans t.symm)).elim
    · rfl
  exact ⟨fits_after hk j,last,_,_,_,.more t (make_packed hp.valid _)
    (make_facing vd hp.valid (cross_complete c a b)) (make_packed hk.valid _)
    (make_facing hp.valid hk.valid (cross_complete (compare_after hp i) g z)) i
    (useQ hp.valid hk.valid _ _ (later_kind r) role side i)
    (useD hk.valid _ (later_kind i) side),hk.valid,j,compare_after hk j,v⟩

private theorem stage (M : Machine m n) (x : Config m n) (s : Nat) :
    Pending M x ⟨.R3,width x + 2 + 4*s,run M.step x s⟩ := by
  induction s with
  | zero =>
    simpa [initial,later,advance,Row.state,Kind.phase,Kind.initial,run] using start_pending M x
  | succ s ih =>
    have h := (ih.extend .interior .one).extend .two .three
    rw [Nat.mul_succ,← Nat.add_assoc]
    simpa [later,advance,Row.state,Kind.phase,Kind.initial,run] using h

theorem produced (M : Machine m n) (x : Config m n) (s : Nat) :
    let p : Row (Config m n) := ⟨.F,width x + 4 + 4*s,run M.step x s⟩
    Fits M p ∧ ∃ g xs, Produced M x (make M (emit M p) g) xs := by
  have h := (stage M x s).extend .penultimate .final
  have e : width x + 2 + 4*s + 2 = width x + 4 + 4*s := by omega
  let p : Row (Config m n) := ⟨.F,width x + 4 + 4*s,run M.step x s⟩
  have u : Pending M x p := by
    simpa [p,later,advance,Row.state,Kind.phase,Kind.initial,e] using h
  obtain ⟨hp,_,d,f,ys,t,vd,_,c,a⟩ := u
  have fw : Forward M.step d.row (emit M p).row := by
    rcases c.sound vd hp.valid with w | w
    · exact w
    · have bad : Kind.Next .F d.row.kind := w.kind
      cases bad
  have l := fw.width
  change (emit M p).count+3 = d.count+3+1 at l
  have end_g : ∀ i, single M d ((emit M p).count+1) i = none := by
    have e : (emit M p).count+1 = d.count+2 := by omega
    simp [single,outgoing,e,(suffix_ports M d).2.2.2]
  let g := single M d
  exact ⟨hp,g,_,make_packed hp.valid g,make_terminal hp.valid rfl end_g,
    useF hp.valid g rfl,_,_,t,make_facing vd hp.valid (cross_complete c a (single_ok M d)),rfl⟩

def Printed (M : Machine m n) (x : Config m n) (s j : Nat) (old new : Config m n) : Prop :=
  ∃ z xs, Produced M x z xs ∧ (z.width-width x-4)/4 = s ∧
    (z.atPos 0).head.mark = some j ∧ z.raw.row.cfg = old ∧ z.raw.prediction = new

theorem printed_iff {s j : Nat} {old new : Config m n} :
    Printed M x s j old new ↔
    old = run M.step x s ∧ new = M.step old ∧ j = tag old.control (M.top old) := by
  constructor
  · rintro ⟨z,_,h,k,e,t,r⟩
    exact PacketRows.event_iff.mp ⟨z,h.sound,k,e,t,r⟩
  · rintro ⟨rfl,rfl,rfl⟩
    obtain ⟨f,g,xs,h⟩ := produced M x s
    refine ⟨_,_,h,?_,?_,?_⟩
    · change ((emit M _).row.width-width x-4)/4 = s
      rw [f.row_eq]
      dsimp
      omega
    · rfl
    · rw [make_raw f.valid,f.valid.correct,f.row_eq]
      simp [advance,Row.state,Kind.phase,Kind.initial]

theorem printed_halt_iff (M : Machine m n) (x : Config m n) :
    (∃ s old new, Printed M x s 10 old new) ↔ ∃ s, (run M.step x s).control.val = m := by
  rw [← Machine.halt_iff M (width x) x]
  simp only [printed_iff,report_iff]

end G3.PacketRows
