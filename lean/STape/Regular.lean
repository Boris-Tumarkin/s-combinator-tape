/-
Stage 4, part 3.  Regularity of the two detectors (Section 5, "Compilation and acceptance").

A set of raw trees is called regular here if it is recognized by a deterministic bottom-up
tree automaton whose state at a node is a vector of `n` Boolean flags computed from the
vectors of the two children ("a constant number of Boolean flags per node", Section 1).

The state used is the paper's: the arity status and the first-argument status (six Booleans)
together with one flag for every named flag and every intermediate child test.
-/
import STape.Detector
namespace STape
open Tm

/-- A vector of `n` Boolean flags. -/
abbrev Bits (n : Nat) : Type := { v : List Bool // v.length = n }

/-- A deterministic bottom-up tree automaton on raw S trees with state set `{0,1}ⁿ`. -/
structure TreeAut (n : Nat) where
  leaf : Bits n
  node : Bits n → Bits n → Bits n
  acc : Bits n → Bool

/-- The state at the root of a tree. -/
def TreeAut.run {n : Nat} (A : TreeAut n) : Tm → Bits n
  | S => A.leaf
  | app l r => A.node (A.run l) (A.run r)

/-- A regular set of raw trees. -/
def Regular (H : Tm → Prop) : Prop :=
  ∃ n, ∃ A : TreeAut n, ∀ t, H t ↔ A.acc (A.run t) = true

open Classical in
/-- The transition function induced by a state map. -/
noncomputable def nodeOf {n : Nat} (st : Tm → Bits n) (a b : Bits n) : Bits n :=
  if h : ∃ l r, st l = a ∧ st r = b then
    st (Classical.choose h ⬝ Classical.choose (Classical.choose_spec h))
  else a

theorem nodeOf_eq {n : Nat} (st : Tm → Bits n)
    (hcong : ∀ l l' r r', st l = st l' → st r = st r' → st (l ⬝ r) = st (l' ⬝ r'))
    (l r : Tm) : nodeOf st (st l) (st r) = st (l ⬝ r) := by
  have h : ∃ l' r', st l' = st l ∧ st r' = st r := ⟨l, r, rfl, rfl⟩
  unfold nodeOf
  split
  · next h' =>
    exact hcong _ _ _ _ (Classical.choose_spec (Classical.choose_spec h')).1
      (Classical.choose_spec (Classical.choose_spec h')).2
  · next h' => exact (h' h).elim

/-- A set read off a compositional finite state is regular. -/
theorem regular_of_congr {n : Nat} (st : Tm → Bits n)
    (hcong : ∀ l l' r r', st l = st l' → st r = st r' → st (l ⬝ r) = st (l' ⬝ r'))
    (acc : Bits n → Bool) : Regular (fun t => acc (st t) = true) := by
  refine ⟨n, ⟨st S, nodeOf st, acc⟩, fun t => ?_⟩
  have key : ∀ t, TreeAut.run ⟨st S, nodeOf st, acc⟩ t = st t := by
    intro t
    induction t with
    | S => rfl
    | app l r ihl ihr =>
      show nodeOf st (TreeAut.run ⟨st S, nodeOf st, acc⟩ l)
        (TreeAut.run ⟨st S, nodeOf st, acc⟩ r) = st (l ⬝ r)
      rw [ihl, ihr]
      exact nodeOf_eq st hcong l r
  show acc (st t) = true ↔ acc (TreeAut.run ⟨st S, nodeOf st, acc⟩ t) = true
  rw [key]

/-! ### The local state -/

theorem arity_range (t : Tm) :
    arity t = none ∨ arity t = some 0 ∨ arity t = some 1 ∨ arity t = some 2 := by
  cases t with
  | S => exact .inr (.inl rfl)
  | app l r => rw [arity_app_eq]; split <;> simp

theorem first_range (t : Tm) :
    first t = none ∨ first t = some 0 ∨ first t = some 1 ∨ first t = some 2 := by
  induction t with
  | S => exact .inl rfl
  | app l r ihl _ =>
    unfold first
    split
    · exact arity_range r
    · exact ihl
    · exact .inl rfl

theorem status_eq {a b : Option Nat}
    (ha : a = none ∨ a = some 0 ∨ a = some 1 ∨ a = some 2)
    (hb : b = none ∨ b = some 0 ∨ b = some 1 ∨ b = some 2)
    (h0 : (a == some 0) = (b == some 0)) (h1 : (a == some 1) = (b == some 1))
    (h2 : (a == some 2) = (b == some 2)) : a = b := by
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> simp_all

/-- The two four-valued statuses as six Boolean flags. -/
def infoBits (t : Tm) : List Bool :=
  [arity t == some 0, arity t == some 1, arity t == some 2,
   first t == some 0, first t == some 1, first t == some 2]

theorem infoBits_inj {l l' : Tm} (h : infoBits l = infoBits l') :
    arity l = arity l' ∧ first l = first l' := by
  unfold infoBits at h
  injection h with h0 h
  injection h with h1 h
  injection h with h2 h
  injection h with h3 h
  injection h with h4 h
  injection h with h5 _
  exact ⟨status_eq (arity_range l) (arity_range l') h0 h1 h2,
    status_eq (first_range l) (first_range l') h3 h4 h5⟩

/-! ### Closed finite sets of tests -/

section closed
variable {α : Type}

/-- Immediate subexpressions. -/
def Ex.kids : Ex α → List (Ex α)
  | .F p q => [p, q]
  | .R p => [p]
  | .L p => [p]
  | .or p q => [p, q]
  | _ => []

/-- All subexpressions of a test (not through named flags). -/
def Ex.subs : Ex α → List (Ex α)
  | .F p q => .F p q :: (subs p ++ subs q)
  | .R p => .R p :: subs p
  | .L p => .L p :: subs p
  | .or p q => .or p q :: (subs p ++ subs q)
  | .u => [.u]
  | .v => [.v]
  | .flag n => [.flag n]

theorem Ex.self_mem_subs (e : Ex α) : e ∈ e.subs := by cases e <;> simp [Ex.subs]

theorem Ex.kids_mem_subs {x e y : Ex α} (he : e ∈ x.subs) (hy : y ∈ e.kids) : y ∈ x.subs := by
  induction x with
  | u => simp only [Ex.subs, List.mem_singleton] at he; subst he; simp [Ex.kids] at hy
  | v => simp only [Ex.subs, List.mem_singleton] at he; subst he; simp [Ex.kids] at hy
  | flag n => simp only [Ex.subs, List.mem_singleton] at he; subst he; simp [Ex.kids] at hy
  | F p q ihp ihq =>
    simp only [Ex.subs, List.mem_cons, List.mem_append] at he ⊢
    rcases he with rfl | he | he
    · simp only [Ex.kids, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact .inr (.inl (Ex.self_mem_subs _))
      · exact .inr (.inr (Ex.self_mem_subs _))
    · exact .inr (.inl (ihp he))
    · exact .inr (.inr (ihq he))
  | R p ih =>
    simp only [Ex.subs, List.mem_cons] at he ⊢
    rcases he with rfl | he
    · simp only [Ex.kids, List.mem_cons, List.not_mem_nil, or_false] at hy
      subst hy
      exact .inr (Ex.self_mem_subs _)
    · exact .inr (ih he)
  | L p ih =>
    simp only [Ex.subs, List.mem_cons] at he ⊢
    rcases he with rfl | he
    · simp only [Ex.kids, List.mem_cons, List.not_mem_nil, or_false] at hy
      subst hy
      exact .inr (Ex.self_mem_subs _)
    · exact .inr (ih he)
  | or p q ihp ihq =>
    simp only [Ex.subs, List.mem_cons, List.mem_append] at he ⊢
    rcases he with rfl | he | he
    · simp only [Ex.kids, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact .inr (.inl (Ex.self_mem_subs _))
      · exact .inr (.inr (Ex.self_mem_subs _))
    · exact .inr (.inl (ihp he))
    · exact .inr (.inr (ihq he))

/-- A set of tests closed under the dependencies of the bottom-up evaluation. -/
structure Closed (cl : α → List (Clause α)) (E : List (Ex α)) : Prop where
  kids : ∀ e ∈ E, ∀ x ∈ e.kids, x ∈ E
  flag : ∀ n, Ex.flag n ∈ E → ∀ c ∈ cl n, c.toEx ∈ E

/-- One flag for every named flag and every intermediate child test. -/
def closure (cl : α → List (Clause α)) (all : List α) : List (Ex α) :=
  all.flatMap fun n => Ex.flag n :: (cl n).flatMap fun c => c.toEx.subs

theorem flag_mem_closure (cl : α → List (Clause α)) {all : List α} (hall : ∀ a, a ∈ all)
    (n : α) : Ex.flag n ∈ closure cl all := by
  simp only [closure, List.mem_flatMap, List.mem_cons]
  exact ⟨n, hall n, .inl rfl⟩

theorem closure_closed (cl : α → List (Clause α)) {all : List α} (hall : ∀ a, a ∈ all) :
    Closed cl (closure cl all) where
  kids := by
    intro e he x hx
    simp only [closure, List.mem_flatMap, List.mem_cons] at he ⊢
    obtain ⟨n, hn, he⟩ := he
    rcases he with rfl | ⟨c, hc, he⟩
    · simp [Ex.kids] at hx
    · exact ⟨n, hn, .inr ⟨c, hc, Ex.kids_mem_subs he hx⟩⟩
  flag := by
    intro n _ c hc
    simp only [closure, List.mem_flatMap, List.mem_cons]
    exact ⟨n, hall n, .inr ⟨c, hc, Ex.self_mem_subs _⟩⟩

theorem any_congr_mem {β : Type} {f g : β → Bool} :
    ∀ {l : List β}, (∀ c ∈ l, f c = g c) → l.any f = l.any g
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.any_cons]
    rw [h x (by simp), any_congr_mem (fun c hc => h c (by simp [hc]))]

theorem map_eq_of_mem {β : Type} {f g : β → Bool} :
    ∀ {l : List β}, (∀ c ∈ l, f c = g c) → l.map f = l.map g
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.map_cons]
    rw [h x (by simp), map_eq_of_mem (fun c hc => h c (by simp [hc]))]

theorem mem_of_map_eq {β : Type} {f g : β → Bool} :
    ∀ {l : List β}, l.map f = l.map g → ∀ c ∈ l, f c = g c
  | [], _, c, hc => by simp at hc
  | x :: l, h, c, hc => by
    simp only [List.map_cons] at h
    injection h with h1 h2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h1
    · exact mem_of_map_eq h2 c hc

variable {μ : Mode} {cl : α → List (Clause α)} {E : List (Ex α)}

/-- The value of a test at a node depends only on the node's local statuses and on the values
of the closed set of tests at the two children. -/
theorem evalNode_congr (hE : Closed cl E) {t t' : Tm} {lab : Label}
    {hl hr hl' hr' : Ex α → Bool} (hu : uf μ t = uf μ t') (hv : vf μ t = vf μ t')
    (h1 : ∀ e ∈ E, hl e = hl' e) (h2 : ∀ e ∈ E, hr e = hr' e) :
    ∀ e, e ∈ E → Ex.evalNode μ cl t lab hl hr e = Ex.evalNode μ cl t' lab hl' hr' e := by
  intro e
  induction e with
  | u => intro _; simpa only [Ex.evalNode] using hu
  | v => intro _; simpa only [Ex.evalNode] using hv
  | flag n =>
    intro he
    simp only [Ex.evalNode]
    apply any_congr_mem
    intro c hc
    have hc' := hE.flag n he c hc
    cases c with
    | F p q =>
      have hp := hE.kids _ hc' p (by simp [Clause.toEx, Ex.kids])
      have hq := hE.kids _ hc' q (by simp [Clause.toEx, Ex.kids])
      dsimp only
      rw [h1 p hp, h2 q hq]
    | R p =>
      have hp := hE.kids _ hc' p (by simp [Clause.toEx, Ex.kids])
      dsimp only
      rw [h2 p hp]
    | L p =>
      have hp := hE.kids _ hc' p (by simp [Clause.toEx, Ex.kids])
      dsimp only
      rw [h1 p hp]
  | F p q _ _ =>
    intro he
    have hp := hE.kids _ he p (by simp [Ex.kids])
    have hq := hE.kids _ he q (by simp [Ex.kids])
    simp only [Ex.evalNode, h1 p hp, h2 q hq]
  | R p _ =>
    intro he
    have hp := hE.kids _ he p (by simp [Ex.kids])
    simp only [Ex.evalNode, h2 p hp]
  | L p _ =>
    intro he
    have hp := hE.kids _ he p (by simp [Ex.kids])
    simp only [Ex.evalNode, h1 p hp]
  | or p q ihp ihq =>
    intro he
    have hp := hE.kids _ he p (by simp [Ex.kids])
    have hq := hE.kids _ he q (by simp [Ex.kids])
    simp only [Ex.evalNode, ihp hp, ihq hq]

/-- The state at a node: the local statuses and the values of the tests in `E`. -/
def stBits (μ : Mode) (cl : α → List (Clause α)) (E : List (Ex α)) (t : Tm) : List Bool :=
  infoBits t ++ E.map (holds μ cl t)

theorem stBits_split {t t' : Tm} (h : stBits μ cl E t = stBits μ cl E t') :
    infoBits t = infoBits t' ∧ E.map (holds μ cl t) = E.map (holds μ cl t') :=
  List.append_inj h (by simp [infoBits])

/-- **The state of a node is determined by the states of its two children.** -/
theorem stBits_congr (hE : Closed cl E) {l l' r r' : Tm}
    (hl : stBits μ cl E l = stBits μ cl E l') (hr : stBits μ cl E r = stBits μ cl E r') :
    stBits μ cl E (l ⬝ r) = stBits μ cl E (l' ⬝ r') := by
  obtain ⟨hil, hel⟩ := stBits_split hl
  obtain ⟨hir, her⟩ := stBits_split hr
  obtain ⟨al, fl⟩ := infoBits_inj hil
  obtain ⟨ar, fr⟩ := infoBits_inj hir
  have hnl : nf l = nf l' := by simp [nf, al]
  have hnr : nf r = nf r' := by simp [nf, ar]
  have ha : arity (l ⬝ r) = arity (l' ⬝ r') := by rw [arity_app_eq, arity_app_eq, al, ar]
  have hf : first (l ⬝ r) = first (l' ⬝ r') := by simp only [first, ha, ar, fl]
  have hlab : label (l ⬝ r) = label (l' ⬝ r') := by simp only [label, hnl, hnr]
  have hIR : IR (l ⬝ r) = IR (l' ⬝ r') := by simp only [IR, al, hnr]
  have hIRp : IRp (l ⬝ r) = IRp (l' ⬝ r') := by simp only [IRp, hIR, ar, fl, fr]
  have hu : uf μ (l ⬝ r) = uf μ (l' ⬝ r') := by cases μ <;> simp [uf, hIR]
  have hv : vf μ (l ⬝ r) = vf μ (l' ⬝ r') := by cases μ <;> simp [vf, hIRp]
  have hinfo : infoBits (l ⬝ r) = infoBits (l' ⬝ r') := by simp only [infoBits, ha, hf]
  have hex : E.map (holds μ cl (l ⬝ r)) = E.map (holds μ cl (l' ⬝ r')) := by
    apply map_eq_of_mem
    intro e he
    show Ex.evalNode μ cl (l ⬝ r) (label (l ⬝ r)) (holds μ cl l) (holds μ cl r) e =
      Ex.evalNode μ cl (l' ⬝ r') (label (l' ⬝ r')) (holds μ cl l') (holds μ cl r') e
    rw [hlab]
    exact evalNode_congr hE hu hv (mem_of_map_eq hel) (mem_of_map_eq her) e he
  simp only [stBits, hinfo, hex]

/-- **Regularity.**  If the named flags form a finite set, the set of trees at whose root a
given named flag holds is regular. -/
theorem regular_holds (μ : Mode) (cl : α → List (Clause α)) {all : List α}
    (hall : ∀ a, a ∈ all) (n0 : α) : Regular (fun t => holds μ cl t (.flag n0) = true) := by
  have hE := closure_closed cl hall
  let st : Tm → Bits (1 + (6 + (closure cl all).length)) := fun t =>
    ⟨holds μ cl t (.flag n0) :: stBits μ cl (closure cl all) t, by
      simp [stBits, infoBits]; omega⟩
  have hcong : ∀ l l' r r', st l = st l' → st r = st r' → st (l ⬝ r) = st (l' ⬝ r') := by
    intro l l' r r' h1 h2
    have h1' := congrArg Subtype.val h1
    have h2' := congrArg Subtype.val h2
    injection h1' with _ h1'
    injection h2' with _ h2'
    have h3 := stBits_congr hE h1' h2'
    have h4 := mem_of_map_eq (stBits_split h3).2 _ (flag_mem_closure cl hall n0)
    apply Subtype.ext
    show holds μ cl (l ⬝ r) (.flag n0) :: stBits μ cl (closure cl all) (l ⬝ r) =
      holds μ cl (l' ⬝ r') (.flag n0) :: stBits μ cl (closure cl all) (l' ⬝ r')
    rw [h3, h4]
  exact regular_of_congr st hcong (fun v => v.1.headD false)

end closed

/-! ### The machine's flags -/

section machine
variable {k : Nat} {Qc : Type}

/-- All named flags of a machine with the controls `states`. -/
def allFl (k : Nat) (states : List Qc) : List (Fl k Qc) :=
  states.flatMap fun q => [Side.L, Side.R].flatMap fun o =>
    Fl.go q o :: Fl.back q o :: (allTags k).flatMap fun i =>
      [Ptr.E, Ptr.L, Ptr.R].flatMap fun d => [Fl.seek q o i d, Fl.fork q o i d]

theorem mem_allFl {states : List Qc} (hall : ∀ q, q ∈ states) (n : Fl k Qc) :
    n ∈ allFl k states := by
  have hs : ∀ o : Side, o ∈ [Side.L, Side.R] := fun o => by cases o <;> simp
  have hp : ∀ d : Ptr, d ∈ [Ptr.E, Ptr.L, Ptr.R] := fun d => by cases d <;> simp
  cases n with
  | go q o =>
    exact List.mem_flatMap.mpr ⟨q, hall q, List.mem_flatMap.mpr ⟨o, hs o, by simp⟩⟩
  | back q o =>
    exact List.mem_flatMap.mpr ⟨q, hall q, List.mem_flatMap.mpr ⟨o, hs o, by simp⟩⟩
  | seek q o i d =>
    exact List.mem_flatMap.mpr ⟨q, hall q, List.mem_flatMap.mpr ⟨o, hs o,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i, mem_allTags i,
        List.mem_flatMap.mpr ⟨d, hp d, by simp⟩⟩))⟩⟩
  | fork q o i d =>
    exact List.mem_flatMap.mpr ⟨q, hall q, List.mem_flatMap.mpr ⟨o, hs o,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i, mem_allTags i,
        List.mem_flatMap.mpr ⟨d, hp d, by simp⟩⟩))⟩⟩

/-- **Both detectors of a machine with finitely many controls are regular.** -/
theorem Machine.accepts_regular (M : Machine k Qc) {states : List Qc}
    (hall : ∀ q, q ∈ states) (μ : Mode) (q0 : Qc) :
    Regular (fun t => M.accepts μ q0 t = true) :=
  regular_holds μ M.clauses (mem_allFl hall) (.go q0 .R)

end machine
end STape
