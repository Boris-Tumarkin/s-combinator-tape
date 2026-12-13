import G3.ExactDefs
import G3.Halting

/- Refinement of signed update rules for a single observed left hole.
   All payment bounds and structural witnesses are shared with the tag proof. -/
namespace G3.WithTail
open STape STape.Tm Supply Exclude Lineage Menu
open ExactLow (Allowed)

variable {i n : Nat} {hole : Tm} {c : Config} {C : Data → Prop}
  {α : Type} {base : α → Data} {I X : Cursor α → Prop}
  {p q z t : Data} {y : Cursor α}

structure EndsAt (c : Config) (hole : Tm) (i : Nat) (C : Data → Prop) (base : α → Data)
    (I : Cursor α → Prop) : Prop where
  positive : ∀ {x : Cursor α} {j}, Origin I (x.pre [.plus j]) → x.word ≠ []
  alone : ∀ {y : Cursor α}, Origin I (y.pre [.minus]) → y.word = [] → base y.label ≠ .stop →
    C (base y.label)
  marker : ∀ {x y : Cursor α}, Together I (x.pre [.plus (some i)]) (y.pre [.minus]) →
    y.word = [] → base y.label = .stop → ¬ Rep c hole (x.data base)
  paired : ∀ {x y : Cursor α} {j}, Together I (x.pre [.plus j]) (y.pre [.minus]) →
    y.word = [] → base y.label ≠ .stop → C (.union (x.data base) (base y.label))

theorem ordinary (h : Interior base I p) (b : EndsAt c hole i C base I)
    (inc : ∀ p, Interior base I p → C p) : ExactLow.Can c i hole C p p := by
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
    (hy : X (y.pre [.minus])) (b : EndsAt c hole i C base I)
    (inc : ∀ p, Interior base I p → C p) : ExactLow.Can c i hole C p (y.data base) := by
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

theorem ask (h : Interior base I p) (b : EndsAt c hole i C base I)
    (inc : ∀ p, Interior base I p → C p) (a : Data) (ha : Part a p) :
    ExactLow.Requested c i hole C p a := by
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

theorem rules (h : Interior base I p) (b : EndsAt c hole i C base I)
    (inc : ∀ p, Interior base I p → C p) :
    ExactLow.Can c i hole C p p ∧ ∀ a, Part a p → ExactLow.Requested c i hole C p a :=
  ⟨ordinary h b inc,ask h b inc⟩


variable {a j m d : Nat} {w r x Y : Word}

def Obligations (c : Config) (hole : Tm) (i : Nat) (C : Data → Prop) (q : Data) :=
  ExactLow.Can c i hole C q q ∧ ∀ a, Part a q → ExactLow.Requested c i hole C q a

/-- Only genuine paired exits and the original input need to be handled
outside this signed interval. -/
theorem site_rules (h : Site w p q) (inc : ∀ t, Site w p t → C t) (base : C p)
    (ne : p ≠ .stop) (last : Ending a w) (ha : 0 < a)
    (exit : ∀ x, Return w x → C (.union (run (emit x) p) p)) : Obligations c hole i C q := by
  have ends : EndsNegative (fun t => t = (⟨(),w⟩ : Cursor Unit)) := by
    rintro _ rfl
    exact last.last ha
  apply rules h _ inc
  refine ⟨ends.positive, fun _ _ _ => base, fun _ _ e => (ne e).elim, ?_⟩
  intro x y j t hy _
  exact exit _ (t.returned hy).2.2

theorem writer_rules (h : Site (writer d Y) p q)
    (inc : ∀ t, Site (writer d Y) p t → C t) (base : C p)
    (ne : p ≠ .stop) (last : Ending a Y) (ha : 0 < a)
    (ticketExit : ∀ j, j ≤ d+1 → C (.union (run (emit (padded j (.minus :: Y))) p) p))
    (runExit : ∀ x, Return (writer d Y) x → AfterRun a Y x →
      C (.union (run (emit x) p) p)) : Obligations c hole i C q := by
  have final : Ending a (writer d Y) :=
    (last.prepend [.minus]).prepend (List.replicate _ (.plus none))
  apply site_rules h inc base ne final ha
  intro x ret
  rcases ret.writer last ha with ⟨j,b,rfl⟩ | post
  · exact ticketExit j b
  · exact runExit _ ret post

theorem launch_rules (h : Site (padded m (.minus :: r)) p q)
    (inc : ∀ t, Site (padded m (.minus :: r)) p t → C t) (base : C p)
    (ne : p ≠ .stop) (last : Ending a (.minus :: r)) (ha : 0 < a)
    (large : m < negatives (.minus :: r))
    (runExit : ∀ x, Return (padded m (.minus :: r)) x → AfterRun a (.minus :: r) x →
      C (.union (run (emit x) p) p)) : Obligations c hole i C q := by
  apply site_rules h inc base ne (last.prepend (List.replicate m (.plus none))) ha
  exact fun x ret => runExit x ret (ret.launch last large)

theorem stock_rules (h : Site (stockHead d) (ticket d p) q)
    (inc : ∀ t, Site (stockHead d) (ticket d p) t → C t) (base : C (ticket d p))
    (spare : ∀ j, j ≤ d →
      C (.union (run (emit (padded j [.minus])) (ticket d p)) (ticket d p))) :
    Obligations c hole i C q := by
  apply site_rules h inc base (by unfold ticket; intro e; cases e)
    (a := 1) ⟨List.replicate (d+1) (.plus none),rfl⟩ (by decide)
  intro x ret
  obtain ⟨j,b,rfl⟩ := ret.reserve
  exact spare j b


section
variable {w : World} {I : Data → Prop} {x : Data} {h : Nat}
theorem freeCan (e : Ends w I) (s : Sites c w I) (f : Free w p) (v : Ready w q) :
    ExactLow.Can c i hole (Valid w I) p q := by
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
    ExactLow.Can c i hole (Valid w I) p q := by
  intro b hb
  cases a.part hb with
  | lock => trivial
  | buffer r => cases r <;> trivial
  | @pay n _ _ coin le _ =>
    cases n with
    | zero => trivial
    | succ n => exact ⟨by simp, (Return.short (Token.short coin le) o.stored).valid e⟩
  | mix => trivial

theorem freeRules (e : Ends w I) (s : Sites c w I) (f : Free w p) :
    ExactLow.Can c i hole (Valid w I) p p ∧ ∀ a, Part a p → ExactLow.Requested c i hole (Valid w I) p a := by
  refine ⟨freeCan e s f (.inl f), ?_⟩
  have op : ∀ {q}, Opened w q → ExactLow.Requested c i hole (Valid w I) p (.minus q) :=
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

theorem advance (e : Ends w I) (a : Wait w (Dest w I) (h+1) x p)
    (dest : Dest w I x) : ExactLow.Requested c i hole (Valid w I) p (.minus (down h x)) := by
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

theorem waitRules (e : Ends w I) (a : Wait w (Dest w I) (h+1) x p)
    (dest : Dest w I x) :
    ExactLow.Can c i hole (Valid w I) p p ∧ ∀ b, Part b p → ExactLow.Requested c i hole (Valid w I) p b := by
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
  · have op : ∀ {q}, Opened w q → ExactLow.Requested c i hole (Valid w I) p (.minus q) :=
      fun o => ⟨(Return.alone o.stored).valid e,waitCan e a o⟩
    intro b hb
    cases a.part hb with
    | lock => exact advance e a dest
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
    (interior : ∀ p, I p → ExactLow.Can c i hole (Valid w I) p p ∧
      ∀ a, Part a p → ExactLow.Requested c i hole (Valid w I) p a) : ExactLow.Closed c i hole (Valid w I) := by
  suffices ∀ p, Valid w I p → ExactLow.Can c i hole (Valid w I) p p ∧
      ∀ a, Part a p → ExactLow.Requested c i hole (Valid w I) p a from
    ⟨fun p h => (this p h).1,fun p h => (this p h).2⟩
  rintro p (f | ⟨h,x,hp,d,a⟩ | k)
  · exact freeRules e s f
  · cases h with
    | zero => omega
    | succ h => exact waitRules e a d
  · exact interior p k

end
end G3.WithTail
