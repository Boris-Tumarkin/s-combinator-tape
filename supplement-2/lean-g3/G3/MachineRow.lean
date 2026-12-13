import G3.Horizontal

/-!
A row consists of a header, a synchronized prefix of columns and a fixed
two-blank suffix. The final column of the prefix must itself be blank.
The prefix length counts the first cell as 1, hence the cutoff at 9.
-/
namespace G3.Horizontal
open Orbit Orbit.Machine
variable {m n k : Nat}

abbrev Control (m : Nat) := Fin (m+1)

structure Header (m n : Nat) where
  kind : Kind
  old : Control m
  claim : Sym n
  new : Control m

def Header.act (h : Header m n) : Prop :=
  (h.kind.phase = 1 ∧ h.kind.initial = false) ∧ h.old.val ≠ m

instance (h : Header m n) : Decidable h.act := by unfold Header.act; infer_instance

def Header.rule (h : Header m n) (M : Machine m n) : Control m × Stack n :=
  if h.act then M.rule h.old h.claim else (h.old, h.claim.toList)

theorem Header.bound (h : Header m n) (M : Machine m n) :
    (h.rule M).2.length ≤ if h.claim.isSome then 2 else 1 := by
  unfold rule
  split
  · exact M.bound ..
  · cases h.claim <;> simp

def Header.side (h : Header m n) (M : Machine m n) : Side :=
  if h.old.val = m then .left else M.select h.old

def Header.left (h : Header m n) (M : Machine m n) : Action n :=
  match h.side M with
  | .left => .ofRule h.claim (h.rule M).2
  | .right => .hold

def Header.right (h : Header m n) (M : Machine m n) : Action n :=
  match h.side M with
  | .left => .hold
  | .right => .ofRule h.claim (h.rule M).2

def Header.mark (h : Header m n) : Option Nat :=
  match h.kind with
  | .F => some (tag h.old h.claim)
  | _ => none

/-- The two projections are stored separately for proofs. Synchronization
is checked by `Frame` and both consume one old/new pair per cell. -/
structure Tracks (n : Nat) where
  left : Tape n
  right : Tape n

def Tracks.read (x : Tracks n) (q : Control m) : Config m n :=
  ⟨q, decode x.left, decode x.right⟩

structure Raw (m n : Nat) where
  head : Header m n
  old : Tracks n
  new : Tracks n

namespace Raw

def count (r : Raw m n) : Nat := r.old.left.length

def row (r : Raw m n) : Row (Config m n) :=
  ⟨r.head.kind, r.count + 3, r.old.read r.head.old⟩

def prediction (r : Raw m n) : Config m n := r.new.read r.head.new

def Frame (k : Nat) (x : Tracks n) : Prop :=
  x.left.length = k ∧ x.right.length = k ∧
  x.left.getLast? = some none ∧ x.right.getLast? = some none

structure Valid (M : Machine m n) (r : Raw m n) : Prop where
  cutoff : 9 ≤ r.count
  parity : r.row.width % 2 ≠ r.head.kind.phase % 2
  input : Frame r.count r.old
  output : Frame r.count r.new
  control : r.head.new = (r.head.rule M).1
  left : (r.head.left M).Check r.old.left r.new.left
  right : (r.head.right M).Check r.old.right r.new.right

variable {r : Raw m n} {M : Machine m n}

theorem Valid.proposal (v : Valid M r) : M.top r.row.cfg = r.head.claim := by
  have e : M.side r.row.cfg = r.head.side M := rfl
  unfold Machine.top
  rw [e]
  have l := v.left
  have t := v.right
  cases i : r.head.side M with
  | left =>
    rw [Header.left,i] at l
    exact (Action.rule_sound (r.head.bound M) l).1
  | right =>
    rw [Header.right,i] at t
    exact (Action.rule_sound (r.head.bound M) t).1

/-- A direct machine interpretation of the finite header. -/
def update (r : Raw m n) (M : Machine m n) : Config m n :=
  let (q, u) := r.head.rule M
  match r.head.side M with
  | .left => ⟨q, u ++ r.row.cfg.left.tail, r.row.cfg.right⟩
  | .right => ⟨q, r.row.cfg.left, u ++ r.row.cfg.right.tail⟩

private theorem recons (s : Stack n) : s.head?.toList ++ s.tail = s := by
  cases s <;> rfl

theorem update_eq (e : M.top r.row.cfg = r.head.claim) :
    r.update M = (advance M.step r.row.state).cfg := by
  have a : M.side r.row.cfg = r.head.side M := rfl
  change _ = if r.head.kind.phase = 1 ∧ r.head.kind.initial = false then
    M.step r.row.cfg else r.row.cfg
  by_cases h : r.head.act
  · rw [ite_eq_left h.1, update, Header.rule, ite_eq_left h, Machine.step, ite_eq_right (show
      r.row.cfg.control.val ≠ m from h.2), e, a]
    rfl
  · have g : (if r.head.kind.phase = 1 ∧ r.head.kind.initial = false then
        M.step r.row.cfg else r.row.cfg) = r.row.cfg := by
      split
      next t =>
        have z : r.row.cfg.control.val = m := Decidable.byContradiction (fun p => h ⟨t,p⟩)
        rw [Machine.step, ite_eq_left z]
      · rfl
    rw [g, update, Header.rule, ite_eq_right h, ← e]
    cases i : r.head.side M <;> simp only [Machine.top, a, i, recons] <;> rfl

theorem Valid.correct (v : Valid M r) :
    r.prediction = (advance M.step r.row.state).cfg := by
  rw [← update_eq v.proposal]
  have l := v.left
  have t := v.right
  unfold prediction update Tracks.read
  rw [v.control]
  cases i : r.head.side M with
  | left =>
    rw [Header.left,i] at l
    rw [Header.right,i] at t
    rw [(Action.rule_sound (r.head.bound M) l).2,Action.hold_sound t]
    rfl
  | right =>
    rw [Header.left,i] at l
    rw [Header.right,i] at t
    rw [(Action.rule_sound (r.head.bound M) t).2,Action.hold_sound l]
    rfl

theorem Valid.event (v : Valid M r) (e : r.head.kind = .F) :
    r.head.mark = some (tag r.row.cfg.control (M.top r.row.cfg)) := by
  rw [Header.mark,e,v.proposal]
  rfl

def write (k : Nat) (c : Config m n) : Tracks n := ⟨pad k c.left, pad k c.right⟩

theorem read_write (k : Nat) (c : Config m n) : (write k c).read c.control = c := by
  simp [write, Tracks.read]

theorem frame_write {c : Config m n} (h : height c < k) : Frame k (write k c) := by
  have ⟨a,b⟩ := Nat.max_lt.mp h
  refine ⟨pad_length (Nat.le_of_lt a), pad_length (Nat.le_of_lt b), ?_, ?_⟩
  · cases k with
    | zero => omega
    | succ k => simp [write, pad_succ (s := c.left) (Nat.le_of_lt_succ a)]
  · cases k with
    | zero => omega
    | succ k => simp [write, pad_succ (s := c.right) (Nat.le_of_lt_succ b)]

def emit (M : Machine m n) (t : Row (Config m n)) : Raw m n :=
  let u := (advance M.step t.state).cfg
  ⟨⟨t.kind,t.cfg.control,M.top t.cfg,u.control⟩, write (t.width-3) t.cfg,
    write (t.width-3) u⟩

/-- Exactly the spare space required by the three final blank cells. -/
structure Fits (M : Machine m n) (t : Row (Config m n)) : Prop where
  size : 12 ≤ t.width
  parity : t.width % 2 ≠ t.kind.phase % 2
  old : height t.cfg < t.width - 3
  new : height (advance M.step t.state).cfg < t.width - 3

variable {t : Row (Config m n)}

theorem Fits.count_eq (h : Fits M t) : (emit M t).count = t.width - 3 :=
  (frame_write h.old).1

theorem Fits.row_eq (h : Fits M t) : (emit M t).row = t := by
  unfold row
  rw [h.count_eq, Nat.sub_add_cancel (show 3 ≤ t.width by have := h.size; omega)]
  simp [emit,read_write]

theorem Fits.valid (h : Fits M t) : Valid M (emit M t) := by
  let a := emit M t
  let b := (advance M.step t.state).cfg
  have p : M.top a.row.cfg = a.head.claim := congrArg (fun x => M.top x.cfg) h.row_eq
  have eq : a.update M = b := (update_eq p).trans (by rw [show a.row = t from h.row_eq])
  have top : M.top t.cfg = a.head.claim := rfl
  have sd : M.side t.cfg = a.head.side M := rfl
  have same : a.row.cfg = t.cfg := congrArg Row.cfg h.row_eq
  have len : (a.head.rule M).2.length ≤ if (M.top t.cfg).isSome then 2 else 1 :=
    a.head.bound M
  obtain ⟨l,r⟩ := Nat.max_lt.mp h.old
  have ⟨l',r'⟩ : b.left.length < t.width-3 ∧ b.right.length < t.width-3 :=
    Nat.max_lt.mp h.new
  have pos : ∃ i, t.width-3 = i+1 := ⟨t.width-4, by have := h.size; omega⟩
  refine ⟨by rw [h.count_eq]; have := h.size; omega,
    by rw [h.row_eq]; exact h.parity, by rw [h.count_eq]; exact frame_write h.old,
    by rw [h.count_eq]; exact frame_write h.new, ?_, ?_, ?_⟩
  · change b.control = (a.head.rule M).1
    rw [← eq, update]
    cases a.head.side M <;> rfl
  · change (a.head.left M).Check (pad (t.width-3) t.cfg.left) (pad (t.width-3) b.left)
    obtain ⟨i,hi⟩ := pos
    rw [hi] at l l' ⊢
    unfold update at eq
    rw [same] at eq
    cases z : a.head.side M with
    | left =>
      rw [Header.left,z,← top]
      rw [z] at eq
      rw [Machine.top,sd,z] at len ⊢
      rw [← eq] at l' ⊢
      exact Action.rule_complete len (Nat.le_of_lt l) (Nat.le_of_lt l')
    | right =>
      rw [Header.left,z]
      rw [z] at eq
      rw [← eq]
      exact Action.hold_complete (Nat.le_of_lt l)
  · change (a.head.right M).Check (pad (t.width-3) t.cfg.right) (pad (t.width-3) b.right)
    obtain ⟨i,hi⟩ := pos
    rw [hi] at r r' ⊢
    unfold update at eq
    rw [same] at eq
    cases z : a.head.side M with
    | left =>
      rw [Header.right,z]
      rw [z] at eq
      rw [← eq]
      exact Action.hold_complete (Nat.le_of_lt r)
    | right =>
      rw [Header.right,z,← top]
      rw [z] at eq
      rw [Machine.top,sd,z] at len ⊢
      rw [← eq] at r' ⊢
      exact Action.rule_complete len (Nat.le_of_lt r) (Nat.le_of_lt r')

theorem fits_run {x : Config m n} {w i : Nat} (a : 12 ≤ w) (b : w % 2 = 0)
    (c : 1 + height x + 6 ≤ w) (e : t.state = run (advance M.step) (start w x) i) :
    Fits M t := by
  have hw : t.width = w+i := (congrArg State.width e).trans (run_width ..)
  have hp : t.kind.phase = (1+i)%4 := (congrArg State.phase e).trans (run_phase ..)
  have h := M.spare x c i
  rw [← e] at h
  simp only [Row.state] at h
  refine ⟨by omega,by omega,by omega,?_⟩
  change height (advance M.step t.state).cfg < t.width - 3
  have h' : 1 + height (advance M.step t.state).cfg + 5 ≤ t.width := h.2
  omega

end Raw
end G3.Horizontal
