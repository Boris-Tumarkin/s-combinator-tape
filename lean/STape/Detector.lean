/-
Stage 3, part 1.  The two finite-state detectors H and H⁺, exactly as Section 5
("The two finite-state detectors") defines them, as executable Lean functions.

* `Ex` is the clause notation: the flags `u`, `v`, named flags, `F(P,Q)`, `R(P)`, `L(P)` and
  disjunction.
* `holds μ cl t e` evaluates the test `e` at the root of the raw tree `t`, by structural
  recursion on `t` (one bottom-up pass): the value at a node depends only on the node's label
  and local statuses and on the values at its two children.
* `Machine.clauses` lists, for each named flag `Go`, `Back`, `Seekᵢ(d)`, `Forkᵢ(d)`, the
  clauses with that left side.  As the paper prescribes under "Compilation and acceptance",
  the same-node `Go` disjunct of `Back` is inlined, so that every clause starts with a label
  test and every recursive dependency goes to a strict child.
* `accepts` is acceptance: `Go(q₀,R)` holds at the root.
-/
import STape.Lemma2
namespace STape
open Tm

/-- Test expressions over named flags `α`. -/
inductive Ex (α : Type) where
  | u : Ex α                      -- ⊤ for H, IR for H⁺
  | v : Ex α                      -- ⊤ for H, IR+ for H⁺
  | flag : α → Ex α               -- a named flag
  | F : Ex α → Ex α → Ex α        -- label F, P at the left child, Q at the right child
  | R : Ex α → Ex α               -- label R, P at the right child
  | L : Ex α → Ex α               -- label L, P at the left child
  | or : Ex α → Ex α → Ex α

/-- A clause: a label test with tests on the children. -/
inductive Clause (α : Type) where
  | F : Ex α → Ex α → Clause α
  | R : Ex α → Clause α
  | L : Ex α → Clause α

def Clause.toEx {α : Type} : Clause α → Ex α
  | .F p q => .F p q
  | .R p => .R p
  | .L p => .L p

/-- Evaluate a test at a node `t` with label `lab`, given the evaluations `hl`, `hr` at its two
children.  A named flag is the disjunction over all clauses with that left side; an empty
disjunction is false. -/
def Ex.evalNode {α : Type} (μ : Mode) (cl : α → List (Clause α)) (t : Tm) (lab : Label)
    (hl hr : Ex α → Bool) : Ex α → Bool
  | .u => uf μ t
  | .v => vf μ t
  | .flag k => (cl k).any fun c =>
      match c with
      | .F p q => lab == .F && hr q && hl p
      | .R p => lab == .R && hr p
      | .L p => lab == .L && hl p
  | .F p q => lab == .F && hr q && hl p
  | .R p => lab == .R && hr p
  | .L p => lab == .L && hl p
  | .or p q => evalNode μ cl t lab hl hr p || evalNode μ cl t lab hl hr q

/-- `holds μ cl t e`: the test `e` holds at the root of `t`.  A leaf has no successful label
clause. -/
def holds {α : Type} (μ : Mode) (cl : α → List (Clause α)) : Tm → Ex α → Bool
  | S => Ex.evalNode μ cl S .dash (fun _ => false) (fun _ => false)
  | app l r => Ex.evalNode μ cl (l ⬝ r) (label (l ⬝ r)) (holds μ cl l) (holds μ cl r)

section holdsLemmas
variable {α : Type} {μ : Mode} {cl : α → List (Clause α)} {t : Tm} {p q : Ex α}

@[simp] theorem holds_u : holds μ cl t .u = uf μ t := by cases t <;> rfl
@[simp] theorem holds_v : holds μ cl t .v = vf μ t := by cases t <;> rfl

theorem holds_F : holds μ cl t (.F p q) = true ↔
    ∃ l r, t = l ⬝ r ∧ label t = .F ∧ holds μ cl l p = true ∧ holds μ cl r q = true := by
  cases t with
  | S => simp [holds, Ex.evalNode]
  | app l r =>
    simp only [holds, Ex.evalNode, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨l, r, rfl, h1, h3, h2⟩
    · rintro ⟨l', r', e, h1, h2, h3⟩
      injection e with e1 e2
      subst e1 e2
      exact ⟨⟨h1, h3⟩, h2⟩

theorem holds_R : holds μ cl t (.R p) = true ↔
    ∃ l r, t = l ⬝ r ∧ label t = .R ∧ holds μ cl r p = true := by
  cases t with
  | S => simp [holds, Ex.evalNode]
  | app l r =>
    simp only [holds, Ex.evalNode, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨l, r, rfl, h1, h2⟩
    · rintro ⟨l', r', e, h1, h2⟩
      injection e with e1 e2
      subst e1 e2
      exact ⟨h1, h2⟩

theorem holds_L : holds μ cl t (.L p) = true ↔
    ∃ l r, t = l ⬝ r ∧ label t = .L ∧ holds μ cl l p = true := by
  cases t with
  | S => simp [holds, Ex.evalNode]
  | app l r =>
    simp only [holds, Ex.evalNode, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨l, r, rfl, h1, h2⟩
    · rintro ⟨l', r', e, h1, h2⟩
      injection e with e1 e2
      subst e1 e2
      exact ⟨h1, h2⟩

theorem holds_or : holds μ cl t (.or p q) = true ↔
    holds μ cl t p = true ∨ holds μ cl t q = true := by
  cases t <;> simp [holds, Ex.evalNode]

/-- A named flag holds exactly when one of its clauses holds. -/
theorem holds_flag {k : α} : holds μ cl t (.flag k) = true ↔
    ∃ c, c ∈ cl k ∧ holds μ cl t c.toEx = true := by
  cases t with
  | S =>
    simp only [holds, Ex.evalNode, List.any_eq_true]
    constructor
    · rintro ⟨c, hc, h⟩; cases c <;> simp at h
    · rintro ⟨c, hc, h⟩; cases c <;> simp [Clause.toEx, Ex.evalNode] at h
  | app l r =>
    simp only [holds, Ex.evalNode, List.any_eq_true]
    constructor
    · rintro ⟨c, hc, h⟩
      refine ⟨c, hc, ?_⟩
      cases c <;> simpa [Clause.toEx, Ex.evalNode] using h
    · rintro ⟨c, hc, h⟩
      refine ⟨c, hc, ?_⟩
      cases c <;> simpa [Clause.toEx, Ex.evalNode] using h

end holdsLemmas

/-! ### The clause notation of Section 5 -/

section notation'
variable {α : Type}

/-- `f₀(P) = F(P,u)`. -/
def f0 (p : Ex α) : Ex α := .F p .u
/-- `f₁(P) = F(u,P)`. -/
def f1 (p : Ex α) : Ex α := .F .u p

/-- `Rʲ(e)`: repeated nesting, exponent zero the identity. -/
def Rpow : Nat → Ex α → Ex α
  | 0, e => e
  | n + 1, e => .R (Rpow n e)

/-- `Bareⱼ(P) = F(Rʲ(F(P,u)), v)`. -/
def bareEx (j : Nat) (p : Ex α) : Ex α := .F (Rpow j (.F p .u)) .v

/-- `Cellⱼ(P) = Bareⱼ(P) ∨ R(Bareⱼ(P))`. -/
def cellEx (j : Nat) (p : Ex α) : Ex α := .or (bareEx j p) (.R (bareEx j p))

/-- The test for a path of instructions followed by a continuation. -/
def pathEx : List Instr → Ex α → Ex α
  | [], e => e
  | .F0 :: p, e => f0 (pathEx p e)
  | .F1 :: p, e => f1 (pathEx p e)
  | .R :: p, e => .R (pathEx p e)
  | .L :: p, e => .L (pathEx p e)

/-- `Menuᵢ(P) = f₁(f_b₁(… f_bₕ(f₀(R(L(P)))) …))` for a menu of `m` entries, where `b₁…bₕ` is
the sequence of left and right choices from the menu root to `i`.  The outer `f₁` enters the
menu at `P·X`; the final `f₀`, `R`, `L` implement `Kᵢ`. -/
def menuEx (m i : Nat) (p : Ex α) : Ex α := f1 (pathEx (route m i) (f0 (.R (.L p))))

end notation'

/-! ### The machine and its clauses -/

/-- All triples `(symbol, tail, other)` in the fixed enumeration. -/
def allTags (k : Nat) : List (Tag k) :=
  (List.finRange k).flatMap fun s =>
    [Side.L, Side.R].flatMap fun t => [Ptr.E, Ptr.L, Ptr.R].map fun a => ⟨s, t, a⟩

theorem mem_allTags {k : Nat} (j : Tag k) : j ∈ allTags k := by
  obtain ⟨s, t, a⟩ := j
  simp only [allTags, List.mem_flatMap, List.mem_map]
  refine ⟨s, List.mem_finRange s, t, ?_, a, ?_, rfl⟩
  · cases t <;> simp
  · cases a <;> simp

/-- A crossing machine over the alphabet `{0,…,k-1}` (Section 5): the blank, the halt subset
of the crossing controls `Qc`, the physical pop side `p(q)` of a nonhalting control, and
`δ(q,s) = (w,q′)`, the write and successor on read `s`. -/
structure Machine (k : Nat) (Qc : Type) where
  blank : Fin k
  halts : Qc → Bool
  pop : Qc → Side
  delta : Qc → Fin k → Fin k × Qc

/-- The named flags: `Go(q,o)`, `Back(q,o)`, and `Seekᵢ(d)`, `Forkᵢ(d)` indexed also by
`q, o, i`. -/
inductive Fl (k : Nat) (Qc : Type) where
  | go (q : Qc) (o : Side)
  | back (q : Qc) (o : Side)
  | seek (q : Qc) (o : Side) (i : Tag k) (d : Ptr)
  | fork (q : Qc) (o : Side) (i : Tag k) (d : Ptr)

namespace Machine
variable {k : Nat} {Qc : Type} (M : Machine k Qc)

/-- `d₀` is R if `p(q) = o` and L otherwise: the logical side to pop. -/
def d0 (q : Qc) (o : Side) : Side := if M.pop q = o then .R else .L

/-- `Next(s) = R(f₀(Back(q′,o′)))` if `δ(q,s) = (w,q′)`, with `o′` the side opposite `p(q)`. -/
def nextEx (q : Qc) (s : Fin k) : Ex (Fl k Qc) :=
  .R (f0 (.flag (.back (M.delta q s).2 (M.pop q).opp)))

/-- The clauses of `Go(q,o)`: `F(u,u)` if `q` halts; otherwise `Menuᵢ(Seekᵢ(d₀))` for exactly
the entries `i = (w,t,a)` with `t` opposite `d₀`. -/
def goClauses (q : Qc) (o : Side) : List (Clause (Fl k Qc)) :=
  if M.halts q then [.F .u .u]
  else ((allTags k).filter fun i => i.tail ≠ M.d0 q o).map fun i =>
    .F .u (pathEx (route (6 * k) i.idx)
      (f0 (.R (.L (.flag (.seek q o i (M.d0 q o).toPtr))))))

/-- The clauses with each left side (Section 5, "Boundary and restart" and "Search"). -/
def clauses : Fl k Qc → List (Clause (Fl k Qc))
  | .go q o => M.goClauses q o
  -- Back(q,o) = Go(q,o) ∨ R(f₀(Back(q,o))), with the same-node Go disjunct inlined
  | .back q o => M.goClauses q o ++ [.R (f0 (.flag (.back q o)))]
  -- Seekᵢ(d) ← R(Forkᵢ(d));  Seekᵢ(d) ← f₀(R(Cellᵢ(Next(□)))) only for a = E and a matching
  -- write on blank
  | .seek q o i d =>
    .R (.flag (.fork q o i d)) ::
      (if i.other = .E ∧ (M.delta q M.blank).1 = i.sym then
        [.F (.R (cellEx i.idx (M.nextEx q M.blank))) .u]
      else [])
  -- Forkᵢ(E) ← f₀(Seekᵢ(E))
  | .fork q o i .E => [.F (.flag (.seek q o i .E)) .u]
  -- Forkᵢ(L) ← F(Seekᵢ(c), Cellⱼ(u)), over all j = (s,b,c)
  | .fork q o i .L => (allTags k).map fun j =>
      .F (.flag (.seek q o i j.other)) (cellEx j.idx .u)
  -- Forkᵢ(R) ← f₁(Cellⱼ(Next(s))), only for b = a and matching write
  | .fork q _ i .R =>
    ((allTags k).filter fun j => j.tail.toPtr = i.other ∧ (M.delta q j.sym).1 = i.sym).map
      fun j => .F .u (cellEx j.idx (M.nextEx q j.sym))

/-- Acceptance: `Go(q₀,R)` holds at the root.  `μ = .plain` is H, `μ = .guarded` is H⁺. -/
def accepts (μ : Mode) (q0 : Qc) (t : Tm) : Bool :=
  holds μ M.clauses t (.flag (.go q0 .R))

end Machine

end STape
