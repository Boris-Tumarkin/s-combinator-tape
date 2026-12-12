/-
Stage 2, part 1.  The library of closed values (Section 3), environments, the stack
meaning of an environment and the input encoding (Section 4).
-/
import STape.Lemma1
namespace STape
open Tm

/-- `[a] = S a`. -/
abbrev br (a : Tm) : Tm := S ⬝ a
/-- `⟨a,b⟩ = S a b`. -/
abbrev pr (a b : Tm) : Tm := S ⬝ a ⬝ b
/-- `D(a) = ⟨S,a⟩`. -/
abbrev D (a : Tm) : Tm := pr S a

/-- `G = ⟨[S],[S]⟩`. -/
def G : Tm := pr (br S) (br S)
/-- `B = ⟨[S],S⟩`. -/
def B : Tm := pr (br S) S
/-- `Iᵢ = Dⁱ(⟨G,G⟩)`. -/
def tagI : Nat → Tm
  | 0 => pr G G
  | i + 1 => D (tagI i)
/-- `Mᵢ(X) = ⟨[Iᵢ],[X]⟩`. -/
def cellM (i : Nat) (X : Tm) : Tm := pr (br (tagI i)) (br X)
/-- `Jᵢ = ⟨B,[[Iᵢ]]⟩`. -/
def J (i : Nat) : Tm := pr B (br (br (tagI i)))
/-- `Kᵢ = ⟨[Jᵢ],S⟩`. -/
def K (i : Nat) : Tm := pr (br (J i)) S

/-- `menu lo n` is the menu of the entries `K_lo, …, K_(lo+n-1)`: a singleton menu is its
entry; otherwise split into two nonempty halves, the left of size `⌊n/2⌋`, and pair their
menus. -/
def menu (lo n : Nat) : Tm :=
  if n ≤ 1 then K lo else pr (menu lo (n / 2)) (menu (lo + n / 2) (n - n / 2))
termination_by n
decreasing_by all_goals omega

/-- `P = ⟨G, menu(K₀,…,K_(m-1))⟩` for `m` tags. -/
def P (m : Nat) : Tm := pr G (menu 0 m)

/-- `Dᵉ` for `e ∈ {0,1}`. -/
def wrapD : Bool → Tm → Tm
  | true, C => D C
  | false, C => C

/-! ### Normality and the tests of Lemma 1 on the library -/

theorem G_normal : Normal G := .two (.one .leaf) (.one .leaf)
theorem B_normal : Normal B := .two (.one .leaf) .leaf

theorem tagI_normal : ∀ (i : Nat), Normal (tagI i)
  | 0 => .two G_normal G_normal
  | i + 1 => .two .leaf (tagI_normal i)

theorem cellM_normal (i : Nat) {X : Tm} (h : Normal X) : Normal (cellM i X) :=
  .two (.one (tagI_normal i)) (.one h)

theorem J_normal (i : Nat) : Normal (J i) := .two B_normal (.one (.one (tagI_normal i)))
theorem K_normal (i : Nat) : Normal (K i) := .two (.one (J_normal i)) .leaf

theorem menu_normal (n : Nat) : ∀ (lo : Nat), Normal (menu lo n) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro lo
    rw [menu]
    split
    · exact K_normal lo
    · exact .two (ih _ (by omega) _) (ih _ (by omega) _)

theorem P_normal (m : Nat) : Normal (P m) := .two G_normal (menu_normal m 0)

theorem wrapD_normal (e : Bool) {C : Tm} (h : Normal C) : Normal (wrapD e C) := by
  cases e
  · exact h
  · exact .two .leaf h

@[simp] theorem G_bad : isGood G = false := rfl
@[simp] theorem G_inQ : inQ G = true := rfl

@[simp] theorem tagI_sealed : ∀ (i : Nat), isSealed (tagI i) = true
  | 0 => rfl
  | i + 1 => by simp [tagI, tagI_sealed i]

@[simp] theorem tagI_inQ (i : Nat) : inQ (tagI i) = true := sealed_inQ _ (tagI_sealed i)

@[simp] theorem cellM_sealed (i : Nat) (X : Tm) : isSealed (cellM i X) = true := by
  simp [cellM]

@[simp] theorem cellM_inQ (i : Nat) (X : Tm) : inQ (cellM i X) = true := by simp [cellM]

@[simp] theorem K_sealed (i : Nat) : isSealed (K i) = true := by simp [K, J]

theorem menu_sealed (n : Nat) : ∀ (lo : Nat), isSealed (menu lo n) = true := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro lo
    rw [menu]
    split
    · exact K_sealed lo
    · simp [ih (n - n / 2) (by omega)]

@[simp] theorem P_sealed (m : Nat) : isSealed (P m) = true := by simp [P]

@[simp] theorem P_inQ (m : Nat) : inQ (P m) = true := sealed_inQ _ (P_sealed m)

@[simp] theorem wrapD_sealed (e : Bool) {C : Tm} (h : isSealed C = true) :
    isSealed (wrapD e C) = true := by
  cases e <;> simp [wrapD, h]

@[simp] theorem D_sealed {C : Tm} (h : isSealed C = true) : isSealed (D C) = true := by
  simp [h]

/-! ### Tags, environments and their meaning -/

/-- A physical or logical side. -/
inductive Side where
  | L | R
  deriving DecidableEq, Repr

/-- A stack pointer: empty, or a side. -/
inductive Ptr where
  | E | L | R
  deriving DecidableEq, Repr

def Side.opp : Side → Side
  | .L => .R
  | .R => .L

def Side.toPtr : Side → Ptr
  | .L => .L
  | .R => .R

/-- A triple `(symbol, tail, other) ∈ alphabet × {L,R} × {E,L,R}` over the alphabet
`{0,…,k-1}`. -/
structure Tag (k : Nat) where
  sym : Fin k
  tail : Side
  other : Ptr
  deriving DecidableEq, Repr

def Side.code : Side → Nat
  | .L => 0
  | .R => 1

def Ptr.code : Ptr → Nat
  | .E => 0
  | .L => 1
  | .R => 2

/-- The index of a triple in the fixed enumeration (the order of `itertools.product` in
tape.py: symbol, then tail in the order L,R, then other in the order E,L,R). -/
def Tag.idx {k : Nat} (j : Tag k) : Nat := 6 * j.sym.val + 3 * j.tail.code + j.other.code

theorem Tag.idx_lt {k : Nat} (j : Tag k) : j.idx < 6 * k := by
  have h1 := j.sym.isLt
  have h2 : j.tail.code ≤ 1 := by cases j.tail <;> simp [Side.code]
  have h3 : j.other.code ≤ 2 := by cases j.other <;> simp [Ptr.code]
  unfold Tag.idx
  omega

theorem Tag.idx_inj {k : Nat} {i j : Tag k} (h : i.idx = j.idx) : i = j := by
  obtain ⟨⟨s1, hs1⟩, t1, o1⟩ := i
  obtain ⟨⟨s2, hs2⟩, t2, o2⟩ := j
  simp only [Tag.idx] at h
  have : s1 = s2 ∧ t1 = t2 ∧ o1 = o2 := by
    cases t1 <;> cases t2 <;> cases o1 <;> cases o2 <;> simp [Side.code, Ptr.code] at h ⊢ <;> omega
  obtain ⟨rfl, rfl, rfl⟩ := this
  rfl

/-- Environments, generated by `X = P` or `D(⟨U, Dᵉ(Mᵢ(V))⟩)` with `U`, `V` older environments,
`e ∈ {0,1}` and `i` a triple.  This is the abstract syntax; `Env.tm` is the S term. -/
inductive Env (k : Nat) where
  | base : Env k
  | cons (U : Env k) (e : Bool) (i : Tag k) (V : Env k) : Env k

namespace Env
variable {k : Nat}

/-- The S term of an environment (a fully expanded copy of every older environment). -/
def tm : Env k → Tm
  | base => P (6 * k)
  | cons U e i V => D (pr U.tm (wrapD e (cellM i.idx V.tm)))

/-- The stored cell `C = Dᵉ(Mᵢ(V))` as a term. -/
def cellTm (e : Bool) (i : Tag k) (V : Env k) : Tm := wrapD e (cellM i.idx V.tm)

/-- The two stacks `X.L`, `X.R` (and the empty `X.E`), top first (Section 4). -/
def stack : Env k → Ptr → List (Fin k)
  | _, .E => []
  | base, _ => []
  | cons U _ i _, .L => U.stack i.other
  | cons _ _ i V, .R => i.sym :: V.stack i.tail.toPtr

theorem tm_normal : ∀ (X : Env k), Normal X.tm
  | base => P_normal _
  | cons U e _ V =>
    .two .leaf (.two U.tm_normal (wrapD_normal e (cellM_normal _ V.tm_normal)))

@[simp] theorem tm_sealed : ∀ (X : Env k), isSealed X.tm = true
  | base => P_sealed _
  | cons U e i V => by
    have := sealed_inQ _ (tm_sealed U)
    simp [tm, this]

@[simp] theorem tm_inQ (X : Env k) : inQ X.tm = true := sealed_inQ _ X.tm_sealed

end Env

/-- The input encoding: the word is encoded from right to left starting with `P`, replacing
the previous value `V` for each symbol `s` by `D(⟨P, M_(s,R,E)(V)⟩)`. -/
def encodeEnv {k : Nat} : List (Fin k) → Env k
  | [] => .base
  | s :: w => .cons .base false ⟨s, .R, .E⟩ (encodeEnv w)

/-- The initial term `E(w) = P·X`. -/
def encode {k : Nat} (w : List (Fin k)) : Tm := P (6 * k) ⬝ (encodeEnv w).tm

/-- The encoding puts the word on R and leaves L empty. -/
theorem encodeEnv_stack_R {k : Nat} : ∀ (w : List (Fin k)), (encodeEnv w).stack .R = w
  | [] => rfl
  | s :: w => by simp [encodeEnv, Env.stack, Side.toPtr, encodeEnv_stack_R w]

theorem encodeEnv_stack_L {k : Nat} : ∀ (w : List (Fin k)), (encodeEnv w).stack .L = []
  | [] => rfl
  | s :: w => by simp [encodeEnv, Env.stack]

end STape
