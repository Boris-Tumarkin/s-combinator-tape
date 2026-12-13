import G3.Lineage

/-!
# Returns from the private words of the reserve, writer and launch

A surviving extra field at a return has paid for all the last consecutive
negatives. We identify its exact signed suffix, keeping the original
continuation. The compiler padding is handled separately by counting
the negatives that the descending cursor has consumed.
-/
namespace G3.Lineage
open Supply Exclude

variable {a j m d : Nat} {w r x Y : Word}

/-- The suffix starts immediately after at least a consecutive positives.
The tags on these positives are unrestricted. -/
def AfterRun (a : Nat) (w x : Word) : Prop :=
  ∃ pre block : Word, w = pre ++ (block ++ x) ∧ block.map bit = Reading.run a true

def Ending (a : Nat) (w : Word) : Prop :=
  ∃ pre : Word, w = pre ++ List.replicate a .minus

def padded (m : Nat) (w : Word) : Word :=
  List.replicate m (.plus none) ++ w

/-- Both readings started on the same suffix. The first paid the final
negative of the second, leaving exactly x on the first side. -/
def Return (w x : Word) : Prop :=
  ∃ (before p : Word) (j : Option Nat),
    w = before ++ ((p ++ [Sign.plus j]) ++ x) ∧
    Reading.Reads ((p ++ [Sign.plus j]).map bit) (((p ++ [Sign.plus j]) ++ x).map bit)

theorem Together.returned {α : Type} {l n s : Cursor α} {tag : Option Nat}
    (h : Together (fun t => t = s) (l.pre [.plus tag]) (n.pre [.minus]))
    (e : n.word = []) :
    l.label = s.label ∧ n.label = s.label ∧ Return s.word l.word := by
  obtain ⟨u,⟨before,eq⟩,p,q,ep,eq',read⟩ := h.one
  subst s
  have same := congrArg Cursor.word (ep.symm.trans eq')
  simp [Cursor.pre,e] at same
  have l1 := congrArg Cursor.label ep
  have l2 := congrArg Cursor.label eq'
  refine ⟨l1.symm,l2.symm,before,p,tag,?_,?_⟩
  · rw [ep]
    simp [Cursor.pre]
  · rw [List.append_assoc,List.singleton_append,same]
    simp only [List.map_append]
    exact read.append (.pair true .nil)

private theorem enough {l t : Reading.Word} (h : Reading.Reads l t) :
    l.count false ≤ t.count true := by
  induction h with
  | nil => simp
  | left _ ih | right _ ih => simp at ih ⊢ <;> omega
  | pair s _ ih => cases s <;> simp at ih ⊢ <;> omega

private theorem only_positive {v : Reading.Word}
    (h : Reading.Reads (Reading.run a false) v) :
    ∃ t, v = t ++ Reading.run a true := by
  have neg := enough h.swap
  have pos := enough h
  simp [Reading.run,List.count_replicate] at neg pos
  have size := List.count_le_length (a := true) (l := v)
  have pure : v = Reading.run v.length true := by
    apply List.eq_replicate_iff.mpr
    refine ⟨rfl, ?_⟩
    intro b hb
    cases b
    · have := List.count_pos_iff.mpr hb
      omega
    · rfl
  refine ⟨Reading.run (v.length-a) true, ?_⟩
  rw [Reading.Reads.run_add, Nat.sub_add_cancel (by omega)]
  exact pure

theorem Return.after (h : Return w x) (last : Ending a w) : AfterRun a w x := by
  obtain ⟨before,p,tag,eq,h⟩ := h
  obtain ⟨pre,tail⟩ := last
  have fin : ∃ u, (p ++ [.plus tag]) ++ x = u ++ List.replicate a .minus := by
    rcases List.append_eq_append_iff.mp (tail.symm.trans eq) with ⟨u,_,bad⟩ | ⟨u,_,endEq⟩
    · have mem : Sign.plus tag ∈ List.replicate a Sign.minus := by rw [bad]; simp
      simp at mem
    · exact ⟨u,endEq⟩
  obtain ⟨u,body⟩ := fin
  rw [body,List.map_append (l₁ := u),List.map_replicate] at h
  obtain ⟨l,t,et,_,ht⟩ := h.swap.cut_left
  obtain ⟨v,rfl⟩ := only_positive ht
  rw [← List.append_assoc] at et
  obtain ⟨pre',block,split,_,last'⟩ := List.map_eq_append_iff.mp et
  exact ⟨before ++ pre',block,by rw [eq,split]; simp,last'⟩

private theorem count_bits (w : Word) : (w.map bit).count false = negatives w := by
  induction w with
  | nil => rfl
  | cons s w ih => cases s <;> simp [negatives,bit] at ih ⊢ <;> exact ih

theorem Return.padding (h : Return (padded m r) (padded j r)) :
    j + negatives r ≤ m := by
  obtain ⟨before,p,tag,e,h⟩ := h
  have l := congrArg List.length e
  simp [padded] at l
  have n := Nat.le_trans (enough h.swap) (List.count_le_length (a := true))
  rw [count_bits,List.length_map] at n
  simp only [negatives,padded,List.count_append,List.length_append,List.length_cons,
    List.length_nil] at n ⊢
  omega

private theorem split_after (h : AfterRun a (padded m (.minus :: r)) x) :
    (∃ j, x = padded j (.minus :: r)) ∨ AfterRun a (.minus :: r) x := by
  obtain ⟨pre,block,e,h⟩ := h
  rcases List.append_eq_append_iff.mp e with ⟨u,_,he⟩ | ⟨u,hu,he⟩
  · exact .inr ⟨u,block,he,h⟩
  obtain ⟨_,_,pu⟩ := List.replicate_eq_append_iff.mp hu
  rcases List.append_eq_append_iff.mp he with ⟨v,hv,eq⟩ | ⟨v,hv,eq⟩
  · rw [hv] at pu
    obtain ⟨_,_,pv⟩ := List.replicate_eq_append_iff.mp pu.symm
    exact .inl ⟨v.length,by rw [eq, padded]; exact congrArg (· ++ (.minus :: r)) pv⟩
  · cases v with
    | nil => exact .inl ⟨0,eq.symm⟩
    | cons s v =>
      have hs := (List.cons.inj eq).1
      subst s
      have no : false ∈ Reading.run a true := by rw [← h,hv]; simp [bit]
      exact (by simp [Reading.run] at no)

/-- Complete alternatives at a paired exit. -/
theorem Return.classify (h : Return (padded m (.minus :: r)) x)
    (last : Ending a (.minus :: r)) :
    (∃ j, j + negatives (.minus :: r) ≤ m ∧ x = padded j (.minus :: r)) ∨
    AfterRun a (.minus :: r) x := by
  have last' : Ending a (padded m (.minus :: r)) := by
    obtain ⟨pre,e⟩ := last
    exact ⟨padded m pre,by rw [e]; simp [padded]⟩
  rcases split_after (h.after last') with ⟨j,rfl⟩ | inside
  · exact .inl ⟨j,h.padding,rfl⟩
  · exact .inr inside

theorem Return.writer (h : Return (padded (negatives Y + d + 2) (.minus :: Y)) x)
    (last : Ending a Y) (ha : 0 < a) :
    (∃ j, j ≤ d+1 ∧ x = padded j (.minus :: Y)) ∨ AfterRun a Y x := by
  have last' : Ending a (.minus :: Y) := by
    obtain ⟨pre,e⟩ := last
    exact ⟨.minus::pre,by rw [e]; rfl⟩
  rcases h.classify last' with ⟨j,b,e⟩ | ⟨pre,block,e,eq⟩
  · simp [negatives] at b ⊢
    exact .inl ⟨j,by omega,e⟩
  · cases pre with
    | cons s pre => exact .inr ⟨pre,block,(List.cons.inj e).2,eq⟩
    | nil =>
      cases block with
      | nil => simp [Reading.run] at eq; omega
      | cons s block =>
        have hs := (List.cons.inj e).1
        subst s
        have no : false ∈ Reading.run a true := by rw [← eq]; simp [bit]
        exact (by simp [Reading.run] at no)

theorem Return.launch (h : Return (padded m (.minus :: r)) x)
    (last : Ending a (.minus :: r)) (large : m < negatives (.minus :: r)) :
    AfterRun a (.minus :: r) x := by
  rcases h.classify last with ⟨j,b,_⟩ | post
  · omega
  · exact post

theorem Return.reserve (h : Return (padded (d+1) [.minus]) x) :
    ∃ j, j ≤ d ∧ x = padded j [.minus] := by
  rcases h.classify (a := 1) ⟨[],rfl⟩ with ⟨j,b,e⟩ | ⟨pre,block,e,eq⟩
  · exact ⟨j,by simp [negatives] at b; omega,e⟩
  · have no : true ∈ ([.minus] : Word).map bit := by
      rw [e,List.map_append,List.map_append,eq]
      simp [Reading.run]
    exact (by simp [bit] at no)

theorem Ending.last (h : Ending a w) (ha : 0 < a) : ∃ p : Word, w = p ++ [.minus] := by
  obtain ⟨pre,e⟩ := h
  cases a with
  | zero => omega
  | succ n =>
    rw [List.replicate_succ', ← List.append_assoc] at e
    exact ⟨_,e⟩

theorem Ending.prepend (h : Ending a w) (v : Word) : Ending a (v ++ w) := by
  obtain ⟨pre,e⟩ := h
  exact ⟨v ++ pre,by rw [e,List.append_assoc]⟩

variable {p q : Data} {C : Data → Prop} {c : Config} {i : Nat}

/-- An interval inside one private compiler, with its own saved input. -/
def Site (w : Word) (p : Data) : Data → Prop :=
  Interior (fun _ : Unit => p) (fun t => t = ⟨(),w⟩)

/-- All compiled suffixes, including those offered by request spares. -/
theorem Site.printed (inc : ∀ t, Site w p t → C t) (base : C p) :
    Printed C (emit w) p := by
  intro a b split
  obtain ⟨u,v,e,_,rfl⟩ := List.map_eq_append_iff.mp split
  cases v with
  | nil => exact base
  | cons s v =>
    have o : Origin (fun t => t = (⟨(),w⟩ : Cursor Unit)) ⟨(),s::v⟩ :=
      ⟨u,by simp [Cursor.pre,e]⟩
    exact inc _ (Interior.single (base := fun _ => p) o (by simp))

def Obligations (c : Config) (i : Nat) (C : Data → Prop) (q : Data) :=
  Can c i C q q ∧ ∀ a, Part a q → Requested c i C q a

/-- Only genuine paired exits and the original input need to be handled
outside this signed interval. -/
theorem Site.rules (h : Site w p q) (inc : ∀ t, Site w p t → C t) (base : C p)
    (ne : p ≠ .stop) (last : Ending a w) (ha : 0 < a)
    (exit : ∀ x, Return w x → C (.union (run (emit x) p) p)) : Obligations c i C q := by
  have ends : EndsNegative (fun t => t = (⟨(),w⟩ : Cursor Unit)) := by
    rintro _ rfl
    exact last.last ha
  apply Interior.rules h _ inc
  refine ⟨ends.positive, fun _ _ _ => base, fun _ _ => ne, ?_⟩
  intro x y j t hy _
  exact exit _ (t.returned hy).2.2

def writer (d : Nat) (Y : Word) := padded (negatives Y+d+2) (.minus :: Y)
def stockHead (d : Nat) := padded (d+1) [.minus]
def guard (d : Nat) (z : Data) := run (minuses d) z
def ticket (d : Nat) (z : Data) := Data.wr (guard d z)

theorem Site.writer_rules (h : Site (writer d Y) p q)
    (inc : ∀ t, Site (writer d Y) p t → C t) (base : C p)
    (ne : p ≠ .stop) (last : Ending a Y) (ha : 0 < a)
    (ticketExit : ∀ j, j ≤ d+1 → C (.union (run (emit (padded j (.minus :: Y))) p) p))
    (runExit : ∀ x, Return (writer d Y) x → AfterRun a Y x →
      C (.union (run (emit x) p) p)) : Obligations c i C q := by
  have final : Ending a (writer d Y) :=
    (last.prepend [.minus]).prepend (List.replicate _ (.plus none))
  apply h.rules inc base ne final ha
  intro x ret
  rcases ret.writer last ha with ⟨j,b,rfl⟩ | post
  · exact ticketExit j b
  · exact runExit _ ret post

theorem Site.launch_rules (h : Site (padded m (.minus :: r)) p q)
    (inc : ∀ t, Site (padded m (.minus :: r)) p t → C t) (base : C p)
    (ne : p ≠ .stop) (last : Ending a (.minus :: r)) (ha : 0 < a)
    (large : m < negatives (.minus :: r))
    (runExit : ∀ x, Return (padded m (.minus :: r)) x → AfterRun a (.minus :: r) x →
      C (.union (run (emit x) p) p)) : Obligations c i C q := by
  apply h.rules inc base ne (last.prepend (List.replicate m (.plus none))) ha
  exact fun x ret => runExit x ret (ret.launch last large)

theorem Site.stock_rules (h : Site (stockHead d) (ticket d p) q)
    (inc : ∀ t, Site (stockHead d) (ticket d p) t → C t) (base : C (ticket d p))
    (spare : ∀ j, j ≤ d →
      C (.union (run (emit (padded j [.minus])) (ticket d p)) (ticket d p))) :
    Obligations c i C q := by
  apply h.rules inc base (by unfold ticket; intro e; cases e)
    (a := 1) ⟨List.replicate (d+1) (.plus none),rfl⟩ (by decide)
  intro x ret
  obtain ⟨j,b,rfl⟩ := ret.reserve
  exact spare j b

theorem writer_printed (inc : ∀ t, Site (writer c.d Y) p t → C t) (base : C p) :
    Printed C (c.prep Y) p := by
  have e : c.prep Y = emit (writer c.d Y) := by
    simp [Config.prep,pluses,emit,writer,padded]
  rw [e]
  exact Site.printed inc base

private theorem compose_printed {l r : List Letter}
    (hl : Printed C l (run r p)) (hr : Printed C r p) : Printed C (l ++ r) p := by
  intro a b eq
  rcases List.append_eq_append_iff.mp eq with ⟨u,_,e⟩ | ⟨u,e,rfl⟩
  · exact hr u b e
  · rw [run,List.foldr_append]
    exact hl a u e

theorem stock_printed (inc : ∀ t, Site (stockHead c.d) (ticket c.d p) t → C t)
    (top : C (ticket c.d p)) (short : ∀ j, j ≤ c.d → C (guard j p)) :
    Printed C c.stock p := by
  have e : c.stock = emit (stockHead c.d) ++ ([.make] ++ minuses c.d) := by
    simp [Config.stock,pluses,emit,stockHead,padded]
  rw [e]
  refine compose_printed ?_ ?_
  · exact Site.printed inc top
  refine compose_printed ?_ ?_
  · intro a b eq
    cases a with
    | nil => rw [← List.nil_append b,← eq]; exact top
    | cons s a =>
      have h := (List.cons.inj eq).2.symm
      have hb := (List.append_eq_nil_iff.mp h).2
      rw [hb]
      exact short _ (Nat.le_refl _)
  · intro a b eq
    obtain ⟨len,_,eb⟩ := List.replicate_eq_append_iff.mp eq
    rw [eb]
    exact short _ (by omega)

/-- A signed interval may enter with two different origins. At a real
exit we can still identify the contributing run in its own origin. -/
theorem Together.after_run {α : Type} {I : Cursor α → Prop} {l n : Cursor α}
    {tag : Option Nat} (h : Together I (l.pre [.plus tag]) (n.pre [.minus]))
    (e : n.word = []) (last : ∀ t, I t → t.label = n.label → Ending a t.word) :
    ∃ t, I t ∧ t.label = l.label ∧ AfterRun a t.word l.word := by
  rcases h with ⟨u,v,hu,hv,path⟩ | ⟨z,⟨pre,hz⟩,path⟩
  · obtain ⟨p,q,rfl,rfl,h⟩ := path.trans
      (show Paid (l.pre [.plus tag]) (n.pre [.minus]) l n from
        ⟨[.plus tag],[.minus],rfl,rfl,.pair true .nil⟩)
    refine ⟨_,hu,rfl,?_⟩
    obtain ⟨u,eq⟩ := last _ hv rfl
    simp [Cursor.pre,e] at eq
    rw [eq,List.map_append (l₁ := u),List.map_replicate] at h
    obtain ⟨l',t,et,_,ht⟩ := h.swap.cut_left
    obtain ⟨v,rfl⟩ := only_positive ht
    rw [← List.append_assoc] at et
    obtain ⟨pre',block,split,_,last'⟩ := List.map_eq_append_iff.mp et
    exact ⟨pre',block,by simp [Cursor.pre,split],last'⟩
  · have joint : Together (fun t => t = z.pre pre) (l.pre [.plus tag]) (n.pre [.minus]) :=
      .inr ⟨z,⟨pre,rfl⟩,path⟩
    obtain ⟨left,right,ret⟩ := joint.returned e
    exact ⟨_,hz,left.symm,ret.after (last _ hz right.symm)⟩

def Stops (w : Word) : Prop := ∀ j t, w ≠ Sign.plus j :: t

private theorem strip (w : Word) :
    ∃ t r : Word, w = t ++ r ∧ t.map bit = Reading.run t.length true ∧ Stops r := by
  induction w with
  | nil => exact ⟨[],[],rfl,rfl,by intro j r e; cases e⟩
  | cons s w ih =>
    cases s with
    | minus => exact ⟨[],_,rfl,rfl,by intro j r e; cases e⟩
    | plus j =>
      obtain ⟨t,r,rfl,h,stop⟩ := ih
      exact ⟨.plus j :: t,r,rfl,by simp [h,Reading.run,bit,List.replicate_succ],stop⟩

/-- The layout need only constrain maximal runs of the given minimum
length. The predicate B specifies the word after a grant. -/
def Grants (a k : Nat) (w : Word) (B : Word → Prop) : Prop :=
  ∀ l t r : Word, w = l ++ (t ++ r) → Stops l.reverse → Stops r →
    t.map bit = Reading.run t.length true → a ≤ t.length →
    t.length ≤ a+k ∧ t = List.replicate t.length (.plus none) ∧ B r

/-- Equality in the surplus bound identifies the exact maximal run.
The reconstructed earlier prefix ends before the run, so none of its
initial positives had already been spent. -/
theorem AfterRun.grant {k : Nat} {B : Word → Prop} (h : AfterRun a w x)
    (layout : Grants a k w B) :
    ∃ j r, j ≤ k ∧ x = padded j r ∧ B r ∧
      (j = k → ∃ l, w = l ++ padded (a+k) r ∧ Stops l.reverse) := by
  obtain ⟨pre,block,eq,pay⟩ := h
  obtain ⟨u,r,rfl,hu,right⟩ := strip x
  obtain ⟨v,s,hs,hv,left⟩ := strip pre.reverse
  have rev : pre = s.reverse ++ v.reverse := by
    simpa using congrArg List.reverse hs
  have lower : block.length = a := by simpa [Reading.run] using congrArg List.length pay
  let t := v.reverse ++ (block ++ u)
  have split : w = s.reverse ++ (t ++ r) := by simp [eq,rev,t]
  have hp : t.map bit = Reading.run t.length true := by
    simp [t,hu,hv,pay,lower,Reading.run,List.replicate_append_replicate]
  have len : t.length = v.length + (a + u.length) := by simp [t,lower]
  obtain ⟨bound,pure,ok⟩ := layout _ t _ split (by simpa) right hp (by omega)
  have pa := pure
  unfold t at pa
  rw [← List.append_assoc] at pa
  have pu := (List.replicate_eq_append_iff.mp pa.symm).2.2
  refine ⟨u.length,r,by omega,congrArg (· ++ r) pu,ok,?_⟩
  intro full
  have size : t.length = a+k := by omega
  refine ⟨s.reverse,?_,by simpa⟩
  rw [size] at pure
  rw [split,pure]
  rfl

end G3.Lineage
