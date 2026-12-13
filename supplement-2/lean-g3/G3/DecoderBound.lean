import G3.ExactWalk
import G3.TrackDecode

/-! Linear structural work for the path from a raw subtree to a decoded
    report, including unsuccessful attempts on arbitrary finite trees.
    The counts are mathematical observations of the decoder. The decoder
    need not recompute lengths or perform any instrumentation. -/
namespace G3.DecoderBound
open STape
open Orbit (Config)
open Encoding (extract)
open Encoding.Scan (collect fields stride stride_pos walk)
open PacketRows
open Reading (Word)

variable {m n : Nat}

/-- List cells consumed by the strided slot collector. -/
def collectWork : Nat → Word → Nat
  | d+1, _::vs => 1 + min 6000 vs.length + collectWork d (vs.drop 6000)
  | _,_ => 0

theorem collect_bound (d : Nat) (w : Word) :
    (collect d w).length ≤ collectWork d w ∧
    collectWork d w ≤ w.length ∧ collectWork d w ≤ 6001*d := by
  induction d generalizing w with
  | zero => simp [collect,collectWork]
  | succ d ih =>
    cases w with
    | nil => simp [collect,collectWork]
    | cons v vs =>
      have b := ih (vs.drop 6000)
      rw [List.length_drop] at b
      simp only [collect,collectWork,List.length_cons]
      omega

def slots (m n : Nat) := (Vertical.Table.entries (α := Vertical.Key m n)).length + 1

/-- The first lock is skipped before collecting the slots. -/
def fieldWork (m n : Nat) (w : Word) :=
  min 6000 w.length + collectWork (slots m n) (w.drop 6000)

theorem fields_bound (m n : Nat) (role : Bool) (w : Word) :
    (fields m n w).length ≤ slots m n ∧
    (fields m n w).length ≤ fieldWork m n w ∧
    fieldWork m n w ≤ min (stride m n role) w.length := by
  have q := collect_bound (slots m n) (w.drop 6000)
  rw [List.length_drop] at q
  have p : ∀ d w, (collect d w).length ≤ d := by
    intro d w
    induction d generalizing w with
    | zero => simp [collect]
    | succ d ih =>
      cases w with
      | nil => simp [collect]
      | cons v vs => exact Nat.succ_le_succ (ih _)
  refine ⟨p _ _,Nat.le_trans q.1 (Nat.le_add_left _ _),?_⟩
  have h : 6000 + 6001 * slots m n ≤ stride m n role := by
    simp only [stride,Encoding.b,slots]
    omega
  unfold fieldWork
  omega

/-- A failing final lookup is charged too. At each nonempty probe charge
    three control tests, collection, the full slot list passed to read,
    and the actual stride drop if the scan continues. -/
def scanWork (m n : Nat) (role : Bool) (w : Word) : Nat :=
  if w = [] then 1 else
    let a := fields m n w
    let probe := 3 + fieldWork m n w + a.length
    if (Payload.read m n role a).map (·.pos) = some .pen then probe else
      probe + min (stride m n role) w.length +
        scanWork m n (!role) (w.drop (stride m n role))
termination_by w.length
decreasing_by
  rw [List.length_drop]
  have := stride_pos m n role
  have : 0 < w.length := List.length_pos_iff.mpr (by assumption)
  omega

def cells (rows : List (Bool × Word)) := (rows.map (fun a => a.2.length)).sum

theorem scan_bound (m n : Nat) (role : Bool) (w : Word) :
    scanWork m n role w ≤ 6*w.length + 1 ∧
    (walk m n role w).length ≤ w.length ∧
    cells (walk m n role w) ≤ w.length := by
  induction role, w using Encoding.Scan.walk.induct m n with
  | case1 role => simp [scanWork,walk,cells]
  | case2 role w ne a pen =>
    have h := fields_bound m n role w
    have pos := List.length_pos_iff.mpr ne
    unfold a at pen
    rw [walk,scanWork]
    simp only [ite_eq_right ne,ite_eq_left pen,cells,List.length_nil,List.map_nil,List.sum_nil]
    omega
  | case3 role w ne a go ih =>
    have h := fields_bound m n role w
    have pos := List.length_pos_iff.mpr ne
    have sp := stride_pos m n role
    unfold a at go
    rw [List.length_drop] at ih
    rw [walk,scanWork]
    simp only [ite_eq_right ne,ite_eq_right go,List.length_cons,cells,List.map_cons,
      List.sum_cons] at ih ⊢
    omega

def payloadBits (p : Payload.Payload) := p.1.length + cells p.2

theorem extract_bound (m n : Nat) (w : Word) :
    payloadBits (extract m n w) ≤ w.length ∧
    (extract m n w).2.length ≤ w.length ∧
    (extract m n w).2.length ≤ (walk m n true w).length := by
  have h := (scan_bound m n true w).2
  unfold extract
  cases e : walk m n true w with
  | nil => simp [payloadBits,cells]
  | cons a rows =>
    rw [e] at h
    simp only [payloadBits,cells,List.length_cons,List.map_cons,List.sum_cons] at h ⊢
    omega

abbrev Report (m n : Nat) := Option (Nat × Nat × Config m n × Config m n)

def symbols (x : Config m n) := x.left.length + x.right.length

/-- Count all four stack strings, counting a repeated symbol repeatedly. -/
def output : Report m n → Nat
  | none => 0
  | some (_,_,x,y) => symbols x + symbols y

theorem project_bound (m n : Nat) (p : Payload.Payload)
    (f : Horizontal.Cell n → Horizontal.Sym n) :
    (Horizontal.decode (Payload.project m n p f)).length ≤ p.2.length := by
  apply Nat.le_trans (List.length_filterMap_le ..)
  simp [Payload.project]

theorem output_bound (m n d : Nat) (p : Payload.Payload) :
    output (Payload.report m n d p) ≤ 4*p.2.length := by
  unfold Payload.report
  split
  · simp only [output,symbols]
    have h₁ := project_bound m n p Horizontal.Cell.x
    have h₂ := project_bound m n p Horizontal.Cell.y
    have h₃ := project_bound m n p Horizontal.Cell.u
    have h₄ := project_bound m n p Horizontal.Cell.v
    omega
  · exact Nat.zero_le _

/-- Full charge even when the header fails. One header lookup, one pass
    to count tokens, and four projections, each paying a cell dispatch,
    a map and a filterMap, plus the slot list inspected by each lookup. -/
def reportWork (p : Payload.Payload) : Nat :=
  1 + p.1.length + p.2.length + 4*(3*p.2.length + cells p.2)

theorem report_bound (m n : Nat) (w : Word) :
    reportWork (extract m n w) ≤ 17*w.length + 1 := by
  have h := extract_bound m n w
  unfold payloadBits at h
  unfold reportWork
  omega

/-- The completed decoder's actual result, without instrumentation. -/
def decoded (m n d : Nat) (u : Tm) : Report m n :=
  Payload.report m n d (extract m n (WithTail.walk u))

/-- Each returned row has a lookup. There can be one last probe at a
    penultimate row. The report has one header and four projections. -/
def lookups (m n : Nat) (w : Word) : Nat :=
  (walk m n true w).length + 1 + 1 + 4*(extract m n w).2.length

/-- F is an arbitrary extra allowance per table operation. The other
    charges cover the tree visits, the input stream, scanning, retained
    bits and row tags, report passes and its four output stack strings. -/
def work (m n d F : Nat) (u : Tm) : Nat :=
  let w := WithTail.walk u
  let p := extract m n w
  WithTail.cost u + w.length + scanWork m n true w + payloadBits p +
    p.2.length + reportWork p + output (Payload.report m n d p) + F * lookups m n w

theorem lookup_bound (m n : Nat) (u : Tm) :
    lookups m n (WithTail.walk u) ≤ 5*u.leaves := by
  have h := WithTail.visit_bounds u
  have a := (scan_bound m n true (WithTail.walk u)).2.1
  have b := (extract_bound m n (WithTail.walk u)).2.1
  unfold lookups
  omega

/-- Uniform in the width parameter and in the input tree, including
    inputs on which the report is absent or the spellings malformed. -/
theorem decoder_linear (m n d F : Nat) (u : Tm) :
    work m n d F u ≤ (31+5*F)*u.leaves ∧
    output (Payload.report m n d (extract m n (WithTail.walk u))) ≤ 4*u.leaves := by
  let w := WithTail.walk u
  have a : w.length < WithTail.cost u ∧ WithTail.cost u ≤ u.leaves :=
    WithTail.visit_bounds u
  have b := (scan_bound m n true w).1
  have c := extract_bound m n w
  have e := report_bound m n w
  have f := output_bound m n d (extract m n w)
  have g : F * lookups m n w ≤ F * (5*u.leaves) :=
    Nat.mul_le_mul_left F (lookup_bound m n u)
  rw [← Nat.mul_assoc,Nat.mul_comm F 5] at g
  rw [Nat.add_mul]
  change WithTail.cost u + w.length + scanWork m n true w +
    payloadBits (extract m n w) + (extract m n w).2.length +
    reportWork (extract m n w) + output (Payload.report m n d (extract m n w)) +
    F * lookups m n w ≤ _ ∧ output (Payload.report m n d (extract m n w)) ≤ _
  omega

end G3.DecoderBound
