/-
Stage 5, part 3.  The output reading of Theorem 1 for a crossing machine (Section 5,
"Output").

The paper's text: "For the one-crossing version terminate Back at the next F instead of
recursively asking for further controls.  Keep a separate flag for each permissible entry and
transition.  From these flags a top-down reader follows a successful path and emits the finite
transition output at the next boundary. ... On encoded innermost snapshots all successful
alternatives give the same crossing by Section 5.  No previous output is consulted."

The paper gives no further definition.  This file makes one, and it is this formalization's
reading of the paragraph, not text of the paper:

* `M.once` is the one-crossing version: the same clauses for the machine whose successor
  controls are halting and remember the symbol read.  For such a control `Back` is
  `F(u,u) ∨ R(f₀(Back))`: it ends at the next F.  The flags are indexed by entry (one clause
  per entry) and by transition (the symbol in the successor control).
* `M.readFrom` is the reader: at a boundary node with control `q` and orientation `o` it walks
  (`walk`, Path.lean) from the flag `Go` of the one-crossing version to the end of the
  successful path, emits the transition `(q, s)`, and continues at the node reached with the
  successor control.  It consults nothing but the flags at the nodes it visits.
* `M.trace` is the machine's trace: the sequence of its crossings, each as the control before
  the crossing and the symbol read.

Proved here, for every crossing machine and every input word:
* `read_prefix`: on every finite innermost reduct of `E(w)` the decoded trace is an initial
  segment of the machine's trace;
* `read_complete`: for every `n` some innermost reduct of `E(w)` has the first `n` crossings
  decoded, and so has every further innermost reduct of it.
-/
import STape.PathSound
namespace STape
open Tm

variable {k : Nat} {Qc : Type} {α : Type}

/-! ### Every clause describes one path -/

theorem Rpow_flagFree (j : Nat) (e : Ex α) : (Rpow j e).flagFree = e.flagFree := by
  induction j with
  | zero => rfl
  | succ j ih => exact ih

theorem Rpow_pathy (j : Nat) (e : Ex α) : (Rpow j e).pathy = e.pathy := by
  induction j with
  | zero => rfl
  | succ j ih => exact ih

theorem bareEx_flagFree (j : Nat) (p : Ex α) : (bareEx j p).flagFree = p.flagFree := by
  simp [bareEx, Ex.flagFree, Rpow_flagFree]

theorem bareEx_pathy (j : Nat) (p : Ex α) : (bareEx j p).pathy = p.pathy := by
  simp [bareEx, Ex.pathy, Ex.flagFree, Rpow_pathy]

theorem cellEx_flagFree (j : Nat) (p : Ex α) : (cellEx j p).flagFree = p.flagFree := by
  simp [cellEx, Ex.flagFree, bareEx_flagFree]

theorem cellEx_pathy (j : Nat) (p : Ex α) : (cellEx j p).pathy = p.pathy := by
  simp [cellEx, Ex.pathy, Ex.flagFree, bareEx_pathy, bareEx_flagFree]

theorem pathEx_pathy (p : List Instr) (e : Ex α) : (pathEx p e).pathy = e.pathy := by
  induction p with
  | nil => rfl
  | cons i p ih => cases i <;> simp [pathEx, f0, f1, Ex.pathy, Ex.flagFree, ih]

/-- A certificate is a derivation with the same recorded facts. -/
theorem Cert.der {μ : Mode} {cl : α → List (Clause α)} {Q : α → Clause α → Tm → Prop} {t : Tm}
    {e : Ex α} (h : Cert μ cl Q t e) : Der μ cl Q t e := by
  induction h with
  | u h => exact .u h
  | v h => exact .v h
  | flag hc hq _ ih => exact .flag hc hq ih
  | F hl hr _ _ ih1 ih2 => exact .F (label_eq_F.mpr ⟨hl.not_normal, hr.not_normal⟩) ih1 ih2
  | R hl hr _ ih => exact .R (label_eq_R.mpr ⟨hl, hr.not_normal⟩) ih
  | L hl hr _ ih => exact .L (label_eq_L.mpr ⟨hl.not_normal, hr⟩) ih
  | orL _ ih => exact .orL ih
  | orR _ ih => exact .orR ih

/-- The boundary has been opened: its two calls are present and fail, so its label F is
permanent. -/
def Bd (x : Tm) : Prop := ∃ l r, x = l ⬝ r ∧ Fails l ∧ Fails r

theorem Bd.istep {x x' : Tm} (h : Bd x) (hs : IStep x x') : Bd x' := by
  obtain ⟨l, r, rfl, hl, hr⟩ := h
  cases hs with
  | root ha hb _ => exact (hl.not_normal (.two ha hb)).elim
  | left _ h' => exact ⟨_, _, rfl, hl.ired (.single h'), hr⟩
  | right _ h' => exact ⟨_, _, rfl, hl, hr.ired (.single h')⟩

theorem Env.find_read (blank : Fin k) (X : Env k) (d : Ptr) :
    (X.find d).read blank = (popStack blank (X.stack d)).1 := by
  rw [Env.stack_find X d]
  cases X.find d <;> rfl

namespace Machine
variable (M : Machine k Qc)

theorem clauses_pathy : ∀ (n : Fl k Qc) (c : Clause (Fl k Qc)), c ∈ M.clauses n →
    c.toEx.pathy = true := by
  have hgo : ∀ q o c, c ∈ M.goClauses q o → c.toEx.pathy = true := by
    intro q o c hc
    unfold Machine.goClauses at hc
    split at hc
    · simp only [List.mem_singleton] at hc
      subst hc
      rfl
    · simp only [List.mem_map] at hc
      obtain ⟨i, _, rfl⟩ := hc
      simp [Clause.toEx, Ex.pathy, Ex.flagFree, pathEx_pathy, f0]
  intro n c hc
  cases n with
  | go q o => exact hgo q o c hc
  | back q o =>
    have hc' : c ∈ M.goClauses q o ++ [.R (f0 (.flag (.back q o)))] := hc
    rcases List.mem_append.mp hc' with h | h
    · exact hgo q o c h
    · simp only [List.mem_singleton] at h
      subst h
      rfl
  | seek q o i d =>
    rcases M.mem_seek hc with rfl | ⟨_, _, rfl⟩
    · rfl
    · simp [Clause.toEx, Ex.pathy, Ex.flagFree, cellEx_pathy, Machine.nextEx, f0]
  | fork q o i d =>
    cases d with
    | E =>
      rw [M.mem_fork_E hc]
      rfl
    | L =>
      obtain ⟨j, rfl⟩ := M.mem_fork_L hc
      simp [Clause.toEx, Ex.pathy, Ex.flagFree, cellEx_pathy, cellEx_flagFree]
    | R =>
      obtain ⟨j, _, _, rfl⟩ := M.mem_fork_R hc
      simp [Clause.toEx, Ex.pathy, Ex.flagFree, cellEx_pathy, Machine.nextEx, f0]

/-- A node at which `Go` holds is an application. -/
theorem go_app {μ : Mode} {q : Qc} {o : Side} {t : Tm}
    (h : holds μ M.clauses t (.flag (.go q o)) = true) : ∃ l r, t = l ⬝ r := by
  obtain ⟨c, hc, hcl⟩ := holds_flag.mp h
  obtain ⟨p, r, rfl⟩ := M.goClause_F hc
  obtain ⟨l, r', rfl, _⟩ := holds_F.mp hcl
  exact ⟨l, r', rfl⟩

/-- A node at which `Go` is certified is an opened boundary. -/
theorem cert_go_bd {μ : Mode} {Q : Fl k Qc → Clause (Fl k Qc) → Tm → Prop} {q : Qc} {o : Side}
    {t : Tm} (h : Cert μ M.clauses Q t (.flag (.go q o))) : Bd t := by
  cases h with
  | flag hc _ hcl =>
    obtain ⟨p, r, rfl⟩ := M.goClause_F hc
    have hcl' : Cert μ M.clauses Q t (.F p r) := hcl
    cases hcl' with
    | F hl hr _ _ => exact ⟨_, _, rfl, hl, hr⟩

/-! ### One crossing of the machine -/

/-- The symbol read by the crossing at control `q`, orientation `o` and environment `X`. -/
def sym (q : Qc) (o : Side) (X : Env k) : Fin k := (X.find (M.d0 q o).toPtr).read M.blank

/-- The control after that crossing. -/
def succ (q : Qc) (o : Side) (X : Env k) : Qc := (M.delta q (M.sym q o X)).2

/-- The environment after that crossing (Lemma 3). -/
def succEnv (q : Qc) (o : Side) (X : Env k) : Env k :=
  X.cross (M.entry q o X) (X.find (M.d0 q o).toPtr)

/-- The configuration represented after the crossing is the machine's next configuration. -/
theorem next_cfgOf (q : Qc) (o : Side) (X : Env k) :
    M.next (cfgOf q o X) = cfgOf (M.succ q o X) (M.pop q).opp (M.succEnv q o X) :=
  (cross_cfg M q o X (M.entry q o X) (Side.opp_ne _) (Found.ptrOK_ptr _) rfl).symm

/-- The symbol read by the next crossing from the configuration `c`. -/
def readSym (c : Cfg k Qc) : Fin k :=
  match M.pop c.q with
  | .L => (popStack M.blank c.left).1
  | .R => (popStack M.blank c.right).1

theorem readSym_cfgOf (q : Qc) (o : Side) (X : Env k) :
    M.readSym (cfgOf q o X) = M.sym q o X := by
  unfold Machine.sym
  rw [Env.find_read]
  cases hp : M.pop q <;> cases o <;> simp [Machine.readSym, Machine.d0, cfgOf, hp, Side.toPtr]

/-- **The machine's trace**: the first `n` crossings from the configuration `c`, each as the
control before the crossing and the symbol read.  It stops at a halting control. -/
def trace : Nat → Cfg k Qc → List (Qc × Fin k)
  | 0, _ => []
  | n + 1, c => if M.halts c.q then [] else (c.q, M.readSym c) :: trace n (M.next c)

theorem trace_cfgOf {q : Qc} {o : Side} {X : Env k} (hq : M.halts q = false) (n : Nat) :
    M.trace (n + 1) (cfgOf q o X) =
      (q, M.sym q o X) :: M.trace n (cfgOf (M.succ q o X) (M.pop q).opp (M.succEnv q o X)) := by
  simp [Machine.trace, hq, M.readSym_cfgOf, M.next_cfgOf]

theorem trace_halted {c : Cfg k Qc} (hq : M.halts c.q = true) (n : Nat) : M.trace n c = [] := by
  cases n with
  | zero => rfl
  | succ n => simp [Machine.trace, hq]

/-! ### The one-crossing version and the reader -/

/-- **The one-crossing version** of the machine: a control is a control of `M` with the symbol
read by the crossing that led to it, if any.  A control reached by a crossing is halting, so
its `Back` is `F(u,u) ∨ R(f₀(Back))` and ends at the next F.  The first crossing from a
control `(q, none)` is the crossing of `M` from `q`. -/
def once : Machine k (Qc × Option (Fin k)) where
  blank := M.blank
  halts := fun c => c.2.isSome || M.halts c.1
  pop := fun c => M.pop c.1
  delta := fun c s => ((M.delta c.1 s).1, ((M.delta c.1 s).2, some s))

/-- **The output reader.**  At a boundary node `t` with control `q` and orientation `o`:
stop if `q` halts; otherwise walk from the flag `Go` of the one-crossing version along the
successful path.  If the walk ends at the flag `Back` of a successor control `(q′, s)` at a
node `t′`, emit the transition `(q, s)` and continue at `t′` with `q′`.  The first argument
bounds the number of crossings read. -/
def readFrom : Nat → Qc → Side → Tm → List (Qc × Fin k)
  | 0, _, _, _ => []
  | fuel + 1, q, o, t =>
    if M.halts q then [] else
      match walk .plain M.once.clauses t (.flag (.go (q, none) o)) with
      | some (.back (q', some s) o', t') => (q, s) :: readFrom fuel q' o' t'
      | _ => []

/-- The decoded trace of a tree: the reader started at the root with the initial control `q0`
and orientation R.  The size of the tree bounds the number of crossings it can hold. -/
def read (q0 : Qc) (t : Tm) : List (Qc × Fin k) := M.readFrom t.size q0 .R t

theorem readFrom_succ (fuel : Nat) (q : Qc) (o : Side) (t : Tm) :
    M.readFrom (fuel + 1) q o t =
      if M.halts q then [] else
        match walk .plain M.once.clauses t (.flag (.go (q, none) o)) with
        | some (.back (q', some s) o', t') => (q, s) :: M.readFrom fuel q' o' t'
        | _ => [] := rfl

/-- `der_cross` for the one-crossing version, in terms of `M`: every derivation of its `Go`
at a reduct of `P·X` uses the boundary clause `F(u,u)` of the successor control's `Back` at
the node at `M.crossAddr q o X`, a reduct of the next boundary. -/
theorem once_cross {Q : Fl k (Qc × Option (Fin k)) → Clause (Fl k (Qc × Option (Fin k))) →
    Tm → Prop} {q : Qc} {o : Side} {X : Env k} {t : Tm} (hq : M.halts q = false)
    (ht : IRed (P (6 * k) ⬝ X.tm) t)
    (hh : Der .plain M.once.clauses Q t (.flag (.go (q, none) o))) :
    IRed (P (6 * k) ⬝ (M.succEnv q o X).tm) (t.sub (M.crossAddr q o X)) ∧
      Q (.back (M.succ q o X, some (M.sym q o X)) (M.pop q).opp) (.F .u .u)
        (t.sub (M.crossAddr q o X)) := by
  obtain ⟨hr, c, hc, hQ, _⟩ :=
    der_cross M.once (μ := .plain) (show M.once.halts (q, none) = false from hq) ht hh
  have hc' : c = .F .u .u := by
    have h1 : c ∈ M.once.goClauses (M.succ q o X, some (M.sym q o X)) (M.pop q).opp := hc
    simpa [Machine.goClauses, Machine.once] using h1
  subst hc'
  exact ⟨hr, hQ⟩

/-- **The reader's step is the machine's crossing, and its end is unique.**  At an innermost
reduct `t` of the boundary `P·X` with a nonhalting control `q`: if the walk ends, it ends at
the flag `Back` of the machine's successor control with the symbol the machine reads, at the
node of `t` at the address `M.crossAddr q o X`; that node is an innermost reduct of the next
boundary `P·X′` and is strictly smaller than `t`. -/
theorem walk_cross {q : Qc} {o : Side} {X : Env k} {t : Tm}
    {r : Fl k (Qc × Option (Fin k)) × Tm} (hq : M.halts q = false)
    (ht : IRed (P (6 * k) ⬝ X.tm) t)
    (hw : walk .plain M.once.clauses t (.flag (.go (q, none) o)) = some r) :
    r = (.back (M.succ q o X, some (M.sym q o X)) (M.pop q).opp, t.sub (M.crossAddr q o X)) ∧
    IRed (P (6 * k) ⬝ (M.succEnv q o X).tm) (t.sub (M.crossAddr q o X)) ∧
    (t.sub (M.crossAddr q o X)).size < t.size := by
  have hh := holds_of_walk_flag hw
  have hd := walk_der M.once.clauses_pathy t _ rfl hh r hw
  obtain ⟨hr, he⟩ := M.once_cross hq ht hd
  obtain ⟨l, r', rfl⟩ := M.once.go_app hh
  exact ⟨(he rfl).symm, hr, Tm.sub_size_lt l r' true _⟩

/-- One step of the reader where the one-crossing `Go` holds. -/
theorem readFrom_of_holds {fuel : Nat} {q : Qc} {o : Side} {X : Env k} {t : Tm}
    (hq : M.halts q = false) (ht : IRed (P (6 * k) ⬝ X.tm) t)
    (hh : holds .plain M.once.clauses t (.flag (.go (q, none) o)) = true) :
    M.readFrom (fuel + 1) q o t =
      (q, M.sym q o X) ::
        M.readFrom fuel (M.succ q o X) (M.pop q).opp (t.sub (M.crossAddr q o X)) := by
  obtain ⟨r, hw⟩ := walk_flag_some hh
  obtain ⟨rfl, _, _⟩ := M.walk_cross hq ht hw
  rw [readFrom_succ, hw]
  simp [hq]

/-! ### Soundness: the decoded trace is an initial segment of the machine's trace -/

/-- At every innermost reduct of a boundary `P·X`, whatever the reader decodes is an initial
segment of the machine's trace from the configuration represented by `q`, `o`, `X`. -/
theorem readFrom_sound : ∀ (fuel : Nat) (q : Qc) (o : Side) (X : Env k) (t : Tm),
    IRed (P (6 * k) ⬝ X.tm) t → ∃ n, M.readFrom fuel q o t = M.trace n (cfgOf q o X) := by
  intro fuel
  induction fuel with
  | zero => intro q o X t _; exact ⟨0, rfl⟩
  | succ fuel ih =>
    intro q o X t ht
    cases hq : M.halts q with
    | true => exact ⟨0, by simp [readFrom_succ, hq, Machine.trace]⟩
    | false =>
      cases hw : walk .plain M.once.clauses t (.flag (.go (q, none) o)) with
      | none => exact ⟨0, by rw [readFrom_succ, hw]; simp [hq, Machine.trace]⟩
      | some r =>
        obtain ⟨hr, hi, _⟩ := M.walk_cross hq ht hw
        obtain ⟨n, hn⟩ := ih (M.succ q o X) (M.pop q).opp (M.succEnv q o X) _ hi
        refine ⟨n + 1, ?_⟩
        rw [M.readFrom_of_holds hq ht (holds_of_walk_flag hw), hn, M.trace_cfgOf hq]

/-- **Output, soundness** (Theorem 1: "On any finite innermost reduct of E(w) the decoded
trace is a prefix of the machine's trace on w").  No fairness is assumed. -/
theorem read_prefix (q0 : Qc) (w : List (Fin k)) {t : Tm} (h : IRed (encode w) t) :
    ∃ n, M.read q0 t = M.trace n ⟨q0, [], w⟩ := by
  have h1 := M.readFrom_sound t.size q0 .R (encodeEnv w) t h
  rwa [cfgOf_encode] at h1

/-! ### Completeness: every finite prefix is decoded on some reduct, and stays decoded -/

/-- `M.Good n q o X x`: the node `x` is an innermost reduct of the boundary `P·X`, it is
opened, and, for `n ≥ 1` and a nonhalting control, it carries a permanent certificate of the
next crossing, in which the node where `Back` ends at an F is again good for `n - 1`. -/
def Good : Nat → Qc → Side → Env k → Tm → Prop
  | 0, _, _, X, x => IRed (P (6 * k) ⬝ X.tm) x ∧ Bd x
  | n + 1, q, o, X, x => IRed (P (6 * k) ⬝ X.tm) x ∧ Bd x ∧
      (M.halts q = false →
        Cert .plain M.once.clauses
          (fun _ c y => c = .F .u .u →
            Good n (M.succ q o X) (M.pop q).opp (M.succEnv q o X) y)
          x (.flag (.go (q, none) o)))

variable {M}

theorem Good.ired : ∀ {n : Nat} {q : Qc} {o : Side} {X : Env k} {x : Tm},
    M.Good n q o X x → IRed (P (6 * k) ⬝ X.tm) x
  | 0, _, _, _, _, h => h.1
  | _ + 1, _, _, _, _, h => h.1

theorem Good.bd : ∀ {n : Nat} {q : Qc} {o : Side} {X : Env k} {x : Tm},
    M.Good n q o X x → Bd x
  | 0, _, _, _, _, h => h.2
  | _ + 1, _, _, _, _, h => h.2.1

/-- Goodness survives an innermost step. -/
theorem Good.istep : ∀ {n : Nat} {q : Qc} {o : Side} {X : Env k} {x x' : Tm},
    M.Good n q o X x → IStep x x' → M.Good n q o X x'
  | 0, _, _, _, _, _, h, hs => ⟨h.1.tail hs, h.2.istep hs⟩
  | _ + 1, _, _, _, _, _, h, hs =>
    ⟨h.1.tail hs, h.2.1.istep hs, fun hq =>
      (h.2.2 hq).istep (fun _ _ _ _ hy hs' hc => Good.istep (hy hc) hs') hs⟩

/-- Goodness survives every finite innermost reduction. -/
theorem Good.stable {n : Nat} {q : Qc} {o : Side} {X : Env k} {x x' : Tm}
    (h : M.Good n q o X x) (hs : IRed x x') : M.Good n q o X x' :=
  Star.preserve (P := fun x => M.Good n q o X x) (fun _ _ hs h => h.istep hs) hs h

variable (M)

/-- The boundary `P·X` contracted once, both arms unopened. -/
theorem bd_open (X : Env k) :
    IRed (P (6 * k) ⬝ X.tm) (G ⬝ X.tm ⬝ (menu 0 (6 * k) ⬝ X.tm)) ∧
      Bd (G ⬝ X.tm ⬝ (menu 0 (6 * k) ⬝ X.tm)) :=
  ⟨.single (.root G_normal (menu_normal _ _) X.tm_normal),
    _, _, rfl, fails_G X.tm_normal X.tm_sealed, fails_menu 0 _ X.tm_normal X.tm_inQ⟩

/-- For every `n` every boundary has a good innermost reduct. -/
theorem good_exists : ∀ (n : Nat) (q : Qc) (o : Side) (X : Env k), ∃ x, M.Good n q o X x
  | 0, _, _, X => ⟨_, bd_open X⟩
  | n + 1, q, o, X => by
    cases hq : M.halts q with
    | true => exact ⟨_, (bd_open X).1, (bd_open X).2, fun h => by rw [hq] at h; cases h⟩
    | false =>
      obtain ⟨m, hm⟩ := good_exists n (M.succ q o X) (M.pop q).opp (M.succEnv q o X)
      obtain ⟨l, r, rfl, hl, hr⟩ := hm.bd
      have he : Cert .plain M.once.clauses
          (fun _ c y => c = .F .u .u →
            M.Good n (M.succ q o X) (M.pop q).opp (M.succEnv q o X) y)
          (l ⬝ r) (.flag (.back (M.succ q o X, some (M.sym q o X)) (M.pop q).opp)) :=
        .flag (c := .F .u .u) (by simp [Machine.clauses, Machine.goClauses, Machine.once])
          (fun _ => hm) (.F hl hr (.u rfl) (.u rfl))
      have hQ : BdOnly (fun (_ : Fl k (Qc × Option (Fin k))) (c : Clause (Fl k (Qc × Option (Fin k))))
          (y : Tm) => c = .F .u .u →
            M.Good n (M.succ q o X) (M.pop q).opp (M.succEnv q o X) y) :=
        fun _ c _ hne hc => absurd hc hne
      obtain ⟨t, ht, hc⟩ := build_cross (μ := .plain) M.once hQ (q, none) o X hq hm.ired he
      exact ⟨t, ht, M.once.cert_go_bd hc, fun _ => hc⟩

/-- At a good node the reader decodes the first `n` crossings. -/
theorem readFrom_good : ∀ (n : Nat) (q : Qc) (o : Side) (X : Env k) (x : Tm) (fuel : Nat),
    M.Good n q o X x → x.size ≤ fuel → M.trace n (cfgOf q o X) <+: M.readFrom fuel q o x
  | 0, _, _, _, _, _, _, _ => List.nil_prefix
  | n + 1, q, o, X, x, fuel, h, hf => by
    cases hq : M.halts q with
    | true =>
      rw [M.trace_halted (by rw [cfgOf_q]; exact hq)]
      exact List.nil_prefix
    | false =>
      have hc := h.2.2 hq
      have hh := hc.holds
      obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by have := x.size_pos; omega⟩
      have hgood : M.Good n (M.succ q o X) (M.pop q).opp (M.succEnv q o X)
          (x.sub (M.crossAddr q o X)) := (M.once_cross hq h.1 hc.der).2 rfl
      have hsz : (x.sub (M.crossAddr q o X)).size < x.size := by
        obtain ⟨l, r, rfl⟩ := M.once.go_app hh
        exact Tm.sub_size_lt l r true _
      obtain ⟨rest, hrest⟩ := readFrom_good n _ _ _ _ fuel hgood (by omega)
      rw [M.readFrom_of_holds hq h.1 hh, M.trace_cfgOf hq]
      exact ⟨rest, by rw [List.cons_append, hrest]⟩

/-- **Output, completeness and permanence** (Theorem 1: "every finite machine prefix is
eventually decoded and stays decoded", in the form used for fair schedules and ticks).  For
every `n` there is a finite innermost reduct of `E(w)` such that on it, and on every further
innermost reduct of it, the decoded trace begins with the first `n` crossings of the
machine.  The machine need not halt. -/
theorem read_complete (q0 : Qc) (w : List (Fin k)) (n : Nat) :
    ∃ t0, IRed (encode w) t0 ∧
      ∀ t, IRed t0 t → M.trace n ⟨q0, [], w⟩ <+: M.read q0 t := by
  obtain ⟨x, hx⟩ := M.good_exists n q0 .R (encodeEnv w)
  refine ⟨x, hx.ired, fun t ht => ?_⟩
  have h1 := M.readFrom_good n q0 .R (encodeEnv w) t t.size (hx.stable ht) (Nat.le_refl _)
  rwa [cfgOf_encode] at h1

end Machine
end STape
