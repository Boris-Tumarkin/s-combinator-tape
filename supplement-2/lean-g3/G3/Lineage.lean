import G3.EveryBranch

/-!
# Two surviving descendants in a signed interior

A cursor records its incoming copy as well as the remaining signs. We
recover the two paths to arbitrary coexisting cursors. Either each starts
at an incoming cursor or they have a common start at a later suffix. Old
copies need not be discarded when exposing a positive tail.
-/

namespace G3.Lineage
open Supply Exclude

structure Cursor (α : Type) where
  label : α
  word : Word

variable {α : Type} {x y z u v : Cursor α} {X Y I : Cursor α → Prop}
  {i : Nat} {j : Option Nat} {p q : Data}

def Cursor.pre (x : Cursor α) (p : Word) : Cursor α := ⟨x.label, p ++ x.word⟩

theorem Cursor.pre_append (x : Cursor α) (a b : Word) :
    x.pre (a ++ b) = (x.pre b).pre a := by simp [Cursor.pre]

/-- Consumed words and their actual two-reader derivation. -/
def Paid (u v x y : Cursor α) : Prop :=
  ∃ a b : Word, u = x.pre a ∧ v = y.pre b ∧ Reading.Reads (a.map bit) (b.map bit)

theorem Paid.refl (x y : Cursor α) : Paid x y x y := ⟨[],[],rfl,rfl,.nil⟩

theorem Paid.swap (r : Paid u v x y) : Paid v u y x := by
  obtain ⟨a,b,m,n,h⟩ := r
  exact ⟨b,a,n,m,h.swap⟩

theorem Paid.trans {a b : Cursor α} (r : Paid u v x y) (s : Paid x y a b) :
    Paid u v a b := by
  obtain ⟨l,m,rfl,rfl,h⟩ := r
  obtain ⟨p,q,rfl,rfl,k⟩ := s
  exact ⟨l ++ p,m ++ q,(a.pre_append l p).symm,(b.pre_append m q).symm,
    by simpa only [List.map_append] using h.append k⟩

/-- A single descendant of an incoming position. -/
def Origin (I : Cursor α → Prop) (x : Cursor α) : Prop := ∃ a : Word, I (x.pre a)

theorem Origin.later {a : Word} (h : Origin I (x.pre a)) : Origin I x := by
  obtain ⟨b,h⟩ := h
  exact ⟨b ++ a, by rw [Cursor.pre_append]; exact h⟩

def Together (I : Cursor α → Prop) (x y : Cursor α) : Prop :=
  (∃ u v, I u ∧ I v ∧ Paid u v x y) ∨
  (∃ z, Origin I z ∧ Paid z z x y)

theorem Together.input (hx : I x) (hy : I y) : Together I x y :=
  .inl ⟨x,y,hx,hy,.refl _ _⟩

theorem Together.same (h : Origin I x) : Together I x x :=
  .inr ⟨x,h,.refl _ _⟩

theorem Together.first (h : Together I x y) : Origin I x := by
  rcases h with ⟨_,_,h,_,a,_,rfl,_,_⟩ | ⟨_,h,a,_,rfl,_,_⟩
  · exact ⟨a,h⟩
  · exact h.later

theorem Together.swap (h : Together I x y) : Together I y x := by
  rcases h with ⟨u,v,hu,hv,r⟩ | ⟨z,hz,r⟩
  · exact .inl ⟨v,u,hv,hu,r.swap⟩
  · exact .inr ⟨z,hz,r.swap⟩

theorem Together.extend (h : Together I x y) (s : Paid x y u v) : Together I u v := by
  rcases h with ⟨x,y,hx,hy,r⟩ | ⟨z,hz,r⟩
  · exact .inl ⟨x,y,hx,hy,r.trans s⟩
  · exact .inr ⟨z,hz,r.trans s⟩

theorem Together.single (h : Together I (x.pre [.plus j]) y) : Together I x y :=
  h.extend ⟨[.plus j],[],rfl,rfl,.left .nil⟩

theorem Together.opposite (h : Together I (x.pre [.plus j]) (y.pre [.minus])) :
    Together I x y :=
  h.extend ⟨[.plus j],[.minus],rfl,rfl,.pair true .nil⟩

/-- Any exact run payment can cross a seam, including one that is split
between the body end and the next packet. -/
theorem Together.seam {a b : Nat}
    (h : Together I (x.pre (List.replicate a .minus ++ List.replicate b .minus))
      (y.pre (List.replicate (a+b) (.plus none)))) : Together I x y := by
  apply h.extend
  refine ⟨_,_, rfl, rfl, ?_⟩
  rw [List.map_append, List.map_replicate, List.map_replicate, List.map_replicate]
  change Reading.Reads (Reading.run a false ++ Reading.run b false) (Reading.run (a+b) true)
  rw [Reading.Reads.run_add]
  exact Reading.Reads.runs _

def AcceptsFrom (i : Nat) (a b : Word) : Prop :=
  ∃ p q z : Word, a = p ++ .plus (some i) :: z ∧ b = q ++ [.minus] ∧
    Reading.Reads (p.map bit) (q.map bit)

/-- The marked positive is paired with the literal final negative. -/
theorem Paid.finish (h : Paid u v (x.pre [.plus (some i)]) (y.pre [.minus]))
    (e : y.word = []) : AcceptsFrom i u.word v.word := by
  obtain ⟨a,b,rfl,rfl,h⟩ := h
  exact ⟨a,b,x.word,rfl,by simp [Cursor.pre,e],h⟩

def Success (i : Nat) (I : Cursor α → Prop) : Prop :=
  (∃ u v, I u ∧ I v ∧ AcceptsFrom i u.word v.word) ∨
  (∃ z, Origin I z ∧ Accepts i z.word)

theorem Together.finish
    (h : Together I (x.pre [.plus (some i)]) (y.pre [.minus])) (e : y.word = []) :
    Success i I := by
  rcases h with ⟨u,v,hu,hv,r⟩ | ⟨z,hz,r⟩
  · exact .inl ⟨u,v,hu,hv,r.finish e⟩
  · exact .inr ⟨z,hz,r.finish e⟩

def Coherent (I X : Cursor α → Prop) : Prop :=
  ∀ ⦃x y⦄, X x → X y → Together I x y

theorem Coherent.input (I : Cursor α → Prop) : Coherent I I :=
  fun _ _ hx hy => .input hx hy

theorem Coherent.expose (h : Coherent I X) (hx : X (x.pre [.plus j])) :
    Coherent I (fun c => c = x ∨ X c) := by
  intro u v hu hv
  rcases hu with rfl | hu <;> rcases hv with rfl | hv
  · exact .same (h hx hx).first.later
  · exact (h hx hv).single
  · exact (h hx hu).single.swap
  · exact h hu hv

theorem Coherent.restart {s : Sign} (h : Coherent I X) (hx : X (x.pre [s])) :
    Coherent I (fun c => c = x) := by
  rintro _ _ rfl rfl
  exact .same (h hx hx).first.later

theorem Coherent.opening (h : Coherent I X) (hx : X (x.pre [.plus j]))
    (hy : X (y.pre [.minus])) : Coherent I (fun c => c = x ∨ c = y) := by
  intro u v hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact .same (h hx hx).first.later
  · exact (h hx hy).opposite
  · exact (h hx hy).opposite.swap
  · exact .same (h hy hy).first.later

variable {base : α → Data} {C : Data → Prop} {c : Config}

/-- The data endpoint may be a saved base, different for every input.
The label can carry extra information, such as the future spelling. -/
def Cursor.data (base : α → Data) (x : Cursor α) : Data :=
  run (emit x.word) (base x.label)

/-- Every visible sign is a real cursor. Passive fields do not contribute
a cursor, even when they are mixed with live positive tails. -/
inductive Covers (base : α → Data) (X : Cursor α → Prop) : Data → Prop where
  | stop : Covers base X .stop
  | pass : Covers base X .pass
  | passive : Covers base X .passive
  | pos {x : Cursor α} {j : Option Nat} : X (x.pre [.plus j]) →
      Covers base X (.plus j (x.data base))
  | neg {x : Cursor α} : X (x.pre [.minus]) →
      Covers base X (.minus (x.data base))
  | mix {p q : Data} : Covers base X p → Covers base X q → Covers base X (.union p q)

def Interior (base : α → Data) (I : Cursor α → Prop) (p : Data) : Prop :=
  ∃ X, Coherent I X ∧ Covers base X p

/-- The only obligations that leave a signed interior arise at the last
negative of an actual word. At the terminal dummy its passive endpoint
needs no further invariant. A marked partner would already be a hit. -/
structure Boundary (i : Nat) (C : Data → Prop) (base : α → Data)
    (I : Cursor α → Prop) : Prop where
  positive : ∀ {x : Cursor α} {j}, Origin I (x.pre [.plus j]) → x.word ≠ []
  alone : ∀ {y : Cursor α}, Origin I (y.pre [.minus]) → y.word = [] → base y.label ≠ .stop →
    C (base y.label)
  marker : ∀ {x y : Cursor α}, Together I (x.pre [.plus (some i)]) (y.pre [.minus]) →
    y.word = [] → base y.label ≠ .stop
  paired : ∀ {x y : Cursor α} {j}, Together I (x.pre [.plus j]) (y.pre [.minus]) →
    y.word = [] → base y.label ≠ .stop → C (.union (x.data base) (base y.label))

theorem Covers.sign (hx : X x) (ne : x.word ≠ []) : Covers base X (x.data base) := by
  rcases x with ⟨l,_ | ⟨s,w⟩⟩
  · exact (ne rfl).elim
  · cases s with
    | minus => exact .neg (x := ⟨l,w⟩) hx
    | plus j => exact .pos (x := ⟨l,w⟩) hx

theorem Covers.mono (h : Covers base X p) (inc : ∀ x, X x → Y x) : Covers base Y p := by
  induction h with
  | stop => exact .stop
  | pass => exact .pass
  | passive => exact .passive
  | pos hx => exact .pos (inc _ hx)
  | neg hx => exact .neg (inc _ hx)
  | mix _ _ l r => exact .mix l r

theorem Covers.part (h : Covers base X p) (part : Part q p) : Covers base X q := by
  induction part with
  | self => exact h
  | left _ ih => cases h with | mix l _ => exact ih l
  | right _ ih => cases h with | mix _ r => exact ih r

theorem Interior.start (h : Covers base I p) : Interior base I p :=
  ⟨I,.input I,h⟩

theorem Interior.single (o : Origin I x) (ne : x.word ≠ []) :
    Interior base I (x.data base) :=
  ⟨fun v => v = x, by rintro _ _ rfl rfl; exact .same o, .sign rfl ne⟩

theorem Interior.stop (base : α → Data) (I : Cursor α → Prop) :
    Interior base I .stop := .start .stop

theorem Interior.ordinary (h : Interior base I p) (b : Boundary i C base I)
    (inc : ∀ p, Interior base I p → C p) : Can c i C p p := by
  obtain ⟨X,k,h⟩ := h
  intro a ha
  cases h.part ha with
  | @pos x j hx =>
    refine ⟨?_, inc _ ⟨_, k.expose hx, .mix (.sign (.inl rfl) (b.positive (k hx hx).first))
      (h.mono (fun _ h => .inr h))⟩⟩
    intro _ eq
    subst p
    cases ha
  | _ => trivial

private theorem openingCan (k : Coherent I X) (h : Covers base X p)
    (hy : X (y.pre [.minus])) (b : Boundary i C base I)
    (inc : ∀ p, Interior base I p → C p) : Can c i C p (y.data base) := by
  intro a ha
  cases h.part ha with
  | @pos x j hx =>
    have ne := b.positive (k hx hx).first
    by_cases e : y.word = []
    · have eq : y.data base = base y.label := by simp [Cursor.data,e,run,emit]
      rw [eq]
      constructor
      · rintro rfl
        exact b.marker (k hx hy) e
      · by_cases stop : base y.label = .stop
        · rw [stop]
          exact inc _ ⟨_,k.restart hx,.mix (.sign rfl ne) .stop⟩
        · exact b.paired (k hx hy) e stop
    · constructor
      · intro _
        rcases y with ⟨_,_ | ⟨s,w⟩⟩
        · exact (e rfl).elim
        · cases s <;> intro eq <;> cases eq
      · exact inc _ ⟨_,k.opening hx hy,.mix (.sign (.inl rfl) ne) (.sign (.inr rfl) e)⟩
  | _ => trivial

theorem Interior.ask (h : Interior base I p) (b : Boundary i C base I)
    (inc : ∀ p, Interior base I p → C p) (a : Data) (ha : Part a p) :
    Requested c i C p a := by
  obtain ⟨X,k,h⟩ := h
  cases h.part ha with
  | pos hx => exact inc _ (.single (k hx hx).first.later (b.positive (k hx hx).first))
  | @neg y hy =>
    refine ⟨?_,openingCan k h hy b inc⟩
    by_cases e : y.word = []
    · have eq : y.data base = base y.label := by simp [Cursor.data,e,run,emit]
      rw [eq]
      by_cases stop : base y.label = .stop
      · rw [stop]
        exact inc _ (.stop _ _)
      · exact b.alone (k hy hy).first e stop
    · exact inc _ (.single (k hy hy).first.later e)
  | _ => trivial

theorem Interior.rules (h : Interior base I p) (b : Boundary i C base I)
    (inc : ∀ p, Interior base I p → C p) :
    Can c i C p p ∧ ∀ a, Part a p → Requested c i C p a :=
  ⟨h.ordinary b inc,h.ask b inc⟩

/-- Each incoming spelling ends in a negative, so exposing a positive
never drops directly into a compiler menu. -/
def EndsNegative (I : Cursor α → Prop) : Prop :=
  ∀ x, I x → ∃ a : Word, x.word = a ++ [.minus]

theorem EndsNegative.positive (h : EndsNegative I) (o : Origin I (x.pre [.plus j])) :
    x.word ≠ [] := by
  obtain ⟨a,ha⟩ := o
  obtain ⟨b,hb⟩ := h _ ha
  intro e
  have eq := congrArg List.reverse hb
  simp [Cursor.pre,e] at eq

theorem Together.one (h : Together (fun t => t = z) x y) :
    ∃ w, Origin (fun t => t = z) w ∧ Paid w w x y := by
  rcases h with ⟨_,_,rfl,rfl,r⟩ | h
  · exact ⟨_,⟨[],rfl⟩,r⟩
  · exact h

theorem Interior.input (hx : I x) (ne : x.word ≠ []) : Interior base I (x.data base) :=
  .start (.sign hx ne)

theorem Interior.both (t : Together I x y) (nx : x.word ≠ []) (ny : y.word ≠ []) :
    Interior base I (.union (x.data base) (y.data base)) := by
  refine ⟨fun c => c = x ∨ c = y,?_,.mix (.sign (.inl rfl) nx) (.sign (.inr rfl) ny)⟩
  intro u v hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact .same t.first
  · exact t
  · exact t.swap
  · exact .same t.swap.first

/-- Attach the continuation of each particular saved base. This permits
the two cursors to reach different endpoints at different times. -/
def Cursor.full (next : α → Word) (x : Cursor α) : Word := x.word ++ next x.label

theorem Paid.back (h : Paid u v x y) {next : α → Word}
    (k : AcceptsFrom i (x.full next) (y.full next)) :
    AcceptsFrom i (u.full next) (v.full next) := by
  obtain ⟨a,b,rfl,rfl,h⟩ := h
  obtain ⟨p,q,w,hx,hy,r⟩ := k
  refine ⟨a ++ p,b ++ q,w,?_,?_,?_⟩
  · simp [Cursor.full,Cursor.pre] at hx ⊢
    rw [hx]
  · simp [Cursor.full,Cursor.pre] at hy ⊢
    rw [hy]
  · simp only [List.map_append]
    exact h.append r

def Future (i : Nat) (I : Cursor α → Prop) (next : α → Word) : Prop :=
  (∃ u v, I u ∧ I v ∧ AcceptsFrom i (u.full next) (v.full next)) ∨
  (∃ z, Origin I z ∧ Accepts i (z.full next))

theorem Together.back (h : Together I x y) {next : α → Word}
    (k : AcceptsFrom i (x.full next) (y.full next)) : Future i I next := by
  rcases h with ⟨u,v,hu,hv,r⟩ | ⟨z,hz,r⟩
  · exact .inl ⟨u,v,hu,hv,r.back k⟩
  · exact .inr ⟨z,hz,r.back k⟩

theorem Together.terminal (h : Together I (x.pre [.plus (some i)]) (y.pre [.minus]))
    {next : α → Word} (hy : y.word = []) (last : next y.label = []) :
    Future i I next :=
  h.back ⟨[],[],x.full next,rfl,by simp [Cursor.full,Cursor.pre,hy,last],.nil⟩

theorem terminal_closed (c : Config) (ends : EndsNegative I) (miss : ¬ Success i I) :
    Closed c i (Interior (fun _ => .stop) I) := by
  have b : Boundary i (Interior (fun _ => .stop) I) (fun _ => .stop) I := by
    refine ⟨ends.positive, ?_, ?_, ?_⟩
    · exact fun _ _ ne => (ne rfl).elim
    · exact fun h e => (miss (h.finish e)).elim
    · exact fun _ _ ne => (ne rfl).elim
  exact ⟨fun _ h => h.ordinary b (fun _ t => t),fun _ h => h.ask b (fun _ t => t)⟩

open STape STape.Tm

/-- A hit on any innermost reduction from an arbitrary represented
signed mixture traces to a paid incoming pair or a single suffix. -/
theorem raw_success {f t : Tm} (r : Rep c f p) (h : Interior (fun _ => .stop) I p)
    (ends : EndsNegative I) (red : IRed (G ⬝ f) t) (hit : Raw i t) :
    Success i I :=
  Classical.byContradiction fun bad => exclusion (terminal_closed c ends bad) r h red hit

def SuffixAccepts (i : Nat) (w : Word) : Prop :=
  ∃ a b : Word, w = a ++ b ∧ Accepts i b

theorem Success.one (h : Success i (fun t => t = z)) : SuffixAccepts i z.word := by
  rcases h with ⟨_,_,rfl,rfl,h⟩ | ⟨w,⟨a,e⟩,h⟩
  · exact ⟨[],_,rfl,h⟩
  · exact ⟨a,w.word,congrArg Cursor.word e.symm,h⟩

/-- This direction applies to a raw event on the actual S tree. -/
theorem raw_signed {a : Word} {t : Tm}
    (red : IRed (G ⬝ write (a ++ [.minus]) B) t) (hit : Raw i t) :
    SuffixAccepts i (a ++ [.minus]) := by
  let c : Config := ⟨1,[],[.minus],by decide⟩
  let z : Cursor Unit := ⟨(),a ++ [.minus]⟩
  have e : EndsNegative (fun x => x = z) := by rintro _ rfl; exact ⟨a,rfl⟩
  have h : Interior (fun _ => .stop) (fun x => x = z) (z.data (fun _ => .stop)) :=
    .input rfl (by simp [z])
  exact (raw_success ((Rep.bot (c := c)).spelling _) h e red hit).one

end G3.Lineage

