import Std

/-!
The row argument of crossing/Theorem.md §§2,4. Work at the interface *after*
decoding the horizontal checks: a row has a kind, width and configuration.
A directed comparison checks the kind table, width extension, and equality
with the predicted configuration. No assumption of a forward physical history
is made. The sign reader and the realization of rows as S terms are separate.
-/
namespace G3.Orbit

variable {α : Type}

/-- Iterate a deterministic transition, counting transitions from zero. -/
def run (f : α → α) (x : α) : Nat → α
  | 0 => x
  | n+1 => f (run f x n)

/-- Erase the structural distinctions that do not affect prediction. -/
structure State (α : Type) where
  width : Nat
  phase : Nat
  initial : Bool
  cfg : α

def start (w : Nat) (x : α) : State α := ⟨w, 1, true, x⟩

def advance (step : α → α) (r : State α) : State α :=
  ⟨r.width + 1, (r.phase + 1) % 4, false,
    if r.phase = 1 ∧ r.initial = false then step r.cfg else r.cfg⟩

/-- Kind table PH and NEXT from crossing/compiler.py. -/
inductive Kind where
  | I | S | R3 | R0 | R1 | R2 | P | F

namespace Kind

def phase : Kind → Nat
  | .I | .R1 | .F => 1
  | .S | .R2 => 2
  | .R3 => 3
  | .R0 | .P => 0

def initial : Kind → Bool
  | .I => true
  | _ => false

inductive Next : Kind → Kind → Prop where
  | launch : Next .I .S
  | second : Next .S .R3
  | interior : Next .R3 .R0
  | one : Next .R0 .R1
  | two : Next .R1 .R2
  | three : Next .R2 .R3
  | penultimate : Next .R3 .P
  | final : Next .P .F

theorem Next.clock {a b : Kind} (h : Next a b) :
    b.phase = (a.phase + 1) % 4 ∧ b.initial = false := by
  cases h <;> exact ⟨rfl, rfl⟩

end Kind

structure Row (α : Type) where
  kind : Kind
  width : Nat
  cfg : α

def Row.state (r : Row α) : State α :=
  ⟨r.width, r.kind.phase, r.kind.initial, r.cfg⟩

variable {w : Nat}

section
variable {step : α → α} {x : α} {a b d z : Row α}

/-- Old data on the later row agree with the prediction on the earlier row. -/
structure Forward (step : α → α) (a b : Row α) : Prop where
  kind : a.kind.Next b.kind
  width : b.width = a.width + 1
  data : b.cfg = (advance step a.state).cfg

theorem Forward.state (h : Forward step a b) :
    b.state = advance step a.state := by
  obtain ⟨hp, hi⟩ := h.kind.clock
  unfold Row.state
  rw [h.width, hp, hi, h.data]
  rfl

def Adjacent (step : α → α) (a b : Row α) : Prop :=
  Forward step a b ∨ Forward step b a

/-- End packet of a nonterminal Q, including the following D header. -/
structure Joined (step : α → α) (q d : Row α) : Prop where
  compare : Adjacent step q d
  phase : d.kind.phase = (q.kind.phase + 1) % 4

theorem Joined.forward (h : Joined step a d) : Forward step a d := by
  rcases h.compare with f | r
  · exact f
  · have := r.kind.clock.1
    have := h.phase
    omega

theorem Forward.joined (h : Forward step a d) : Joined step a d :=
  ⟨.inl h, h.kind.clock.1⟩

/-- The physical prefix Q₁,D₁,…,Qᵢ,Dᵢ ending at a D row. -/
inductive ThroughD (step : α → α) (w : Nat) (x : α) : Row α → Prop where
  | first {d : Row α} : Joined step ⟨.I, w, x⟩ d → ThroughD step w x d
  | more {d q d' : Row α} : ThroughD step w x d → Adjacent step d q →
      Joined step q d' → ThroughD step w x d'

/-- A reverse visit may use a different predecessor q, but its outgoing D
agrees with the previous D on *all* temporal data, including width. -/
theorem reverse_return (h : Forward step a d) (j : Joined step a b) :
    b.state = d.state := j.forward.state.trans h.state.symm

theorem ThroughD.onOrbit (h : ThroughD step w x d) :
    ∃ t, d.state = run (advance step) (start w x) t := by
  induction h with
  | first j => exact ⟨1, j.forward.state⟩
  | more _ adj j ih =>
    obtain ⟨t, ht⟩ := ih
    rcases adj with f | r
    · exact ⟨t + 2, by rw [j.forward.state, f.state, ht]; rfl⟩
    · exact ⟨t, (reverse_return r j).trans ht⟩

/-- Physical prefix followed by a comparison against the terminal Q. -/
def Final (step : α → α) (w : Nat) (x : α) (z : Row α) : Prop :=
  z.kind = .F ∧ ∃ d, ThroughD step w x d ∧ Adjacent step d z

theorem Final.onOrbit (h : Final step w x z) :
    ∃ t, 0 < t ∧ z.state = run (advance step) (start w x) t := by
  obtain ⟨last, d, hd, edge⟩ := h
  obtain ⟨t, ht⟩ := hd.onOrbit
  rcases edge with f | r
  · exact ⟨t+1, Nat.succ_pos _, by rw [f.state, ht]; rfl⟩
  · have bad := r.kind
    rw [last] at bad
    cases bad

theorem run_width (step : α → α) (w : Nat) (x : α) (t : Nat) :
    (run (advance step) (start w x) t).width = w + t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg Nat.succ ih

theorem ThroughD.distance (h : ThroughD step w x d) :
    w ≤ d.width ∧ d.state = run (advance step) (start w x) (d.width - w) := by
  obtain ⟨t, ht⟩ := h.onOrbit
  have hw : d.width = w + t := (congrArg State.width ht).trans (run_width ..)
  rw [hw, Nat.add_sub_cancel_left]
  exact ⟨Nat.le_add_right .., ht⟩

theorem run_phase (step : α → α) (w : Nat) (x : α) (t : Nat) :
    (run (advance step) (start w x) t).phase = (1 + t) % 4 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change ((run (advance step) (start w x) t).phase + 1) % 4 = _
    rw [ih]
    omega

/-- Four startup holds, then exactly one machine transition per four rows. -/
theorem run_event (step : α → α) (w : Nat) (x : α) (s : Nat) :
    run (advance step) (start w x) (4 + 4*s) =
      ⟨w + 4 + 4*s, 1, false, run step x s⟩ := by
  induction s with
  | zero => simp [run, advance, start]
  | succ s ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, ← Nat.add_assoc]
    rw [show ∀ n, run (advance step) (start w x) (n+4) =
          advance step (advance step (advance step (advance step
            (run (advance step) (start w x) n)))) from fun _ => rfl, ih]
    simp [advance, run]

theorem Final.sound (h : Final step w x z) :
    ∃ s, z = ⟨.F, w + 4 + 4*s, run step x s⟩ := by
  obtain ⟨t, pos, ht⟩ := h.onOrbit
  have hp : z.kind.phase = (1 + t) % 4 :=
    (congrArg State.phase ht).trans (run_phase ..)
  rw [h.1] at hp
  change 1 = (1 + t) % 4 at hp
  let s := (t - 4) / 4
  have time : t = 4 + 4*s := by unfold s; omega
  rw [time, run_event] at ht
  have hw : z.width = w + 4 + 4*s := congrArg State.width ht
  have hc : z.cfg = run step x s := congrArg State.cfg ht
  exact ⟨s, by rw [← h.1, ← hw, ← hc]⟩

/-! ### Constructing the all-forward history -/

private def after (step : α → α) (r : Row α) (k : Kind) : Row α :=
  ⟨k, r.width + 1, (advance step r.state).cfg⟩

private theorem after_forward (step : α → α) (r : Row α) {k : Kind}
    (h : r.kind.Next k) : Forward step r (after step r k) :=
  ⟨h, rfl, rfl⟩

private def AtQ (step : α → α) (w : Nat) (x : α) (q : Row α) : Prop :=
  ∃ d, ThroughD step w x d ∧ Forward step d q

private theorem AtQ.extend (h : AtQ step w x a) {k l : Kind}
    (p : a.kind.Next k) (q : k.Next l) :
    AtQ step w x (after step (after step a k) l) := by
  obtain ⟨d, hd, f⟩ := h
  exact ⟨_, .more hd (.inl f) (after_forward step a p).joined,
    after_forward step (after step a k) q⟩

private theorem atR3 (step : α → α) (w : Nat) (x : α) (s : Nat) :
    AtQ step w x ⟨.R3, w + 2 + 4*s, run step x s⟩ := by
  induction s with
  | zero =>
    let a : Row α := ⟨.I, w, x⟩
    have h : AtQ step w x (after step (after step a .S) .R3) :=
      ⟨_, .first (after_forward step a .launch).joined,
        after_forward step (after step a .S) .second⟩
    simpa [a, after, advance, Row.state, Kind.phase, Kind.initial, run] using h
  | succ s ih =>
    have h := (ih.extend .interior .one).extend .two .three
    rw [Nat.mul_succ, ← Nat.add_assoc]
    simpa [after, advance, Row.state, Kind.phase, Kind.initial, run] using h

theorem Final.complete (step : α → α) (w : Nat) (x : α) (s : Nat) :
    Final step w x ⟨.F, w + 4 + 4*s, run step x s⟩ := by
  have h := (atR3 step w x s).extend .penultimate .final
  have e : w + 2 + 4*s + 2 = w + 4 + 4*s := by omega
  have h' : AtQ step w x ⟨.F, w + 4 + 4*s, run step x s⟩ := by
    simpa [after, advance, Row.state, Kind.phase, Kind.initial, e] using h
  obtain ⟨d, hd, f⟩ := h'
  exact ⟨rfl, d, hd, .inl f⟩

theorem final_iff :
    Final step w x z ↔ ∃ s, z = ⟨.F, w + 4 + 4*s, run step x s⟩ := by
  refine ⟨Final.sound, ?_⟩
  rintro ⟨s, rfl⟩
  exact Final.complete ..

/-- Reading the width alone determines the step number of a final row. -/
def index (w : Nat) (z : Row α) := (z.width - w - 4) / 4

theorem Final.decode (h : Final step w x z) :
    z.width = w + 4 + 4 * index w z ∧
    z.cfg = run step x (index w z) ∧
    (advance step z.state).cfg = run step x (index w z + 1) := by
  obtain ⟨s, rfl⟩ := h.sound
  have hi : index w (⟨.F, w + 4 + 4*s, run step x s⟩ : Row α) = s := by
    unfold index
    dsimp
    omega
  rw [hi]
  simp [advance, Row.state, Kind.phase, Kind.initial, run]

end

/-! ### Two stacks and the compiler's numerical event tags -/

inductive Side where
  | left | right

/-- States are 0,…,m with m absorbing. The n symbols are stored as Fin n,
and encoded by 1,…,n so zero remains available for the empty stack. -/
structure Config (m n : Nat) where
  control : Fin (m+1)
  left : List (Fin n)
  right : List (Fin n)

structure Machine (m n : Nat) where
  select : Fin (m+1) → Side
  rule : Fin (m+1) → Option (Fin n) → Fin (m+1) × List (Fin n)
  bound : ∀ q sym, (rule q sym).2.length ≤ if sym.isSome then 2 else 1

namespace Machine

variable {m n : Nat}

def side (M : Machine m n) (c : Config m n) : Side :=
  if c.control.val = m then .left else M.select c.control

def top (M : Machine m n) (c : Config m n) : Option (Fin n) :=
  match M.side c with
  | .left => c.left.head?
  | .right => c.right.head?

def step (M : Machine m n) (c : Config m n) : Config m n :=
  if c.control.val = m then c else
    let (q, u) := M.rule c.control (M.top c)
    match M.side c with
    | .left => ⟨q, u ++ c.left.tail, c.right⟩
    | .right => ⟨q, c.left, u ++ c.right.tail⟩

private theorem replace_length (M : Machine m n) (q : Fin (m+1)) (l : List (Fin n)) :
    ((M.rule q l.head?).2 ++ l.tail).length ≤ l.length + 1 := by
  have h := M.bound q l.head?
  cases l <;> simp at h ⊢ <;> omega

def height (c : Config m n) := max c.left.length c.right.length

theorem growth (M : Machine m n) (c : Config m n) :
    height (M.step c) ≤ height c + 1 := by
  unfold step
  split
  · omega
  · cases h : M.side c with
    | left =>
      simp only [height, top, h]
      exact Nat.max_le.mpr ⟨Nat.le_trans (M.replace_length c.control c.left)
        (Nat.succ_le_succ (Nat.le_max_left ..)), Nat.le_succ_of_le (Nat.le_max_right ..)⟩
    | right =>
      simp only [height, top, h]
      exact Nat.max_le.mpr ⟨Nat.le_succ_of_le (Nat.le_max_left ..),
        Nat.le_trans (M.replace_length c.control c.right) (Nat.succ_le_succ (Nat.le_max_right ..))⟩

/-- A header plus six spare columns at launch leave at least five blank
columns even for the prediction at the same width, at every temporal step. -/
theorem spare (M : Machine m n) (input : Config m n) (h : 1 + height input + 6 ≤ w)
    (t : Nat) :
    let r := run (advance M.step) (start w input) t
    1 + height r.cfg + 6 ≤ r.width ∧
      1 + height (advance M.step r).cfg + 5 ≤ r.width := by
  have bound (r : State (Config m n)) :
      height (advance M.step r).cfg ≤ height r.cfg + 1 := by
    simp only [advance]
    split
    · exact M.growth _
    · omega
  have invariant (i : Nat) :
      let r := run (advance M.step) (start w input) i
      1 + height r.cfg + 6 ≤ r.width := by
    induction i with
    | zero => exact h
    | succ i ih =>
      let r := run (advance M.step) (start w input) i
      have b := bound r
      change 1 + height (advance M.step r).cfg + 6 ≤ r.width + 1
      change 1 + height r.cfg + 6 ≤ r.width at ih
      omega
  exact ⟨invariant t, by
    have := invariant t
    have := bound (run (advance M.step) (start w input) t)
    omega⟩

def code : Option (Fin n) → Nat
  | none => 0
  | some a => a.val + 1

def tag (q : Fin (m+1)) (sym : Option (Fin n)) : Nat :=
  if q.val = m then 10 else 11 + q.val * (n + 1) + code sym

theorem tag_ten (q : Fin (m+1)) (sym : Option (Fin n)) :
    tag q sym = 10 ↔ q.val = m := by
  unfold tag
  split <;> omega

private theorem code_lt (sym : Option (Fin n)) : code sym < n+1 := by
  cases sym <;> simp [code]

/-- Nonhalting tags identify both the control and the proposed top. -/
theorem tag_injective {p q : Fin (m+1)} {a b : Option (Fin n)}
    (hp : p.val ≠ m) (e : tag p a = tag q b) : p = q ∧ a = b := by
  have hq : q.val ≠ m := fun h => hp ((tag_ten p a).mp (e.trans ((tag_ten q b).mpr h)))
  simp only [tag, ite_eq_right hp, ite_eq_right hq] at e
  have key : p.val * (n+1) + code a = q.val * (n+1) + code b := by omega
  have ec := congrArg (fun j => j % (n+1)) key
  simp [Nat.add_mod, Nat.mod_eq_of_lt (code_lt a), Nat.mod_eq_of_lt (code_lt b)] at ec
  constructor
  · apply Fin.ext
    rw [ec] at key
    exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos n) (Nat.add_right_cancel key)
  · cases a <;> cases b <;> simp [code, Fin.ext_iff] at ec ⊢ <;> assumption

/-- A decoded report, retaining the actual old and predicted configurations.
This predicate is on checked rows, prior to any S-level realization theorem. -/
def Report (M : Machine m n) (w : Nat) (x : Config m n) (s j : Nat)
    (old new : Config m n) : Prop :=
  ∃ z, Final M.step w x z ∧ index w z = s ∧
    tag z.cfg.control (M.top z.cfg) = j ∧
    z.cfg = old ∧ (advance M.step z.state).cfg = new

variable {M : Machine m n} {input old new : Config m n} {s j : Nat}

theorem report_iff :
    M.Report w input s j old new ↔
      old = run M.step input s ∧ new = M.step old ∧ j = tag old.control (M.top old) := by
  constructor
  · rintro ⟨z, h, rfl, rfl, rfl, rfl⟩
    obtain ⟨_, h₁, h₂⟩ := h.decode
    exact ⟨h₁, by rw [h₂, h₁]; rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨_, Final.complete M.step w input s, ?_, rfl, rfl, ?_⟩
    · unfold index
      dsimp
      omega
    · simp [advance, Row.state, Kind.phase, Kind.initial]

theorem Report.correct_top {q : Fin (m+1)} {sym : Option (Fin n)}
    (h : M.Report w input s (tag q sym) old new) (hq : q.val ≠ m) :
    q = (run M.step input s).control ∧ sym = M.top (run M.step input s) := by
  obtain ⟨rfl, _, e⟩ := report_iff.mp h
  exact tag_injective hq e

theorem halt_iff (M : Machine m n) (w : Nat) (input : Config m n) :
    (∃ s old new, M.Report w input s 10 old new) ↔
      ∃ s, (run M.step input s).control.val = m := by
  constructor
  · rintro ⟨s, old, new, h⟩
    obtain ⟨rfl, _, e⟩ := report_iff.mp h
    exact ⟨s, (tag_ten ..).mp e.symm⟩
  · rintro ⟨s, h⟩
    exact ⟨s, _, _, report_iff.mpr ⟨rfl, rfl, ((tag_ten ..).mpr h).symm⟩⟩

end Machine
end G3.Orbit
