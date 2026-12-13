import G3.PacketRows

/-!
Recovering a checked row from a sequence of graph edges. In particular,
the first and last positions, the printed data and all constraints on
the four tape projections are consequences of the local tests.
-/
namespace G3.PacketRows
open Orbit Horizontal Horizontal.Raw Vertical

variable {m n : Nat} {M : Machine m n} {a b : Strip m n}

namespace Strip

def len (a : Strip m n) := a.width-3

def project (a : Strip m n) (f : Cell n → Sym n) : Tape n :=
  List.ofFn (fun i : Fin a.len => f (a.atPos (i.val+1)).cell)

def raw (a : Strip m n) : Raw m n :=
  ⟨(a.atPos 0).head,⟨a.project Cell.x,a.project Cell.y⟩,⟨a.project Cell.u,a.project Cell.v⟩⟩

theorem count (a : Strip m n) : a.raw.count = a.len := by simp [Raw.count,raw,project]

theorem col (a : Strip m n) (f : Cell n → Sym n) {i : Nat} (hi : i < a.len) :
    column (a.project f) i = f (a.atPos (i+1)).cell := by
  simp [column,project,hi]

theorem outside (a : Strip m n) (f : Cell n → Sym n) {i : Nat} (hi : a.len ≤ i) :
    column (a.project f) i = none := by
  rw [column,List.getElem?_eq_none (by simpa [project])]
  rfl

def state (M : Machine m n) (a : Strip m n) (i : Nat) : ControlState n :=
  if i = 0 then .beginRow M a.raw.head else (a.atPos i).t

end Strip

namespace Solid

theorem head0 (h : Solid M a) : (a.atPos 0).shape = .header :=
  (h.head 0 h.pos).mpr rfl

theorem pen_iff (h : Solid M a) {i : Nat} (hi : i < a.width) :
    (a.atPos i).shape = .pen ↔ i+2 = a.width := by
  refine ⟨h.toPacked.pen hi,?_⟩
  intro e
  have k := (h.last (i+1) (by omega)).mpr e
  have t := (h.glue i (by omega)).2
  rw [Token.src,k,Token.dst] at t
  cases z : (a.atPos i).shape <;> simp [z] at t ⊢
  split at t <;> simp_all

theorem size (h : Solid M a) : 4 ≤ a.width := by
  have hk := h.head0
  have lo : 2 ≤ a.width := by
    have := h.pos
    have bad : a.width ≠ 1 := fun e => by
      have t := (h.last 0 h.pos).mpr e.symm
      rw [hk] at t
      contradiction
    omega
  have mid : 3 ≤ a.width := by
    have bad : a.width ≠ 2 := fun e => by
      have t := (h.pen_iff h.pos).mpr e.symm
      rw [hk] at t
      contradiction
    omega
  have bad : a.width ≠ 3 := fun e => by
    have t := (h.pen_iff (show 1 < a.width by omega)).mpr e.symm
    have z := (h.glue 0 (by omega)).2
    simp [Token.dst,hk,Token.src,t] at z
  omega

theorem width (h : Solid M a) : a.raw.row.width = a.width := by
  change a.raw.count+3 = a.width
  rw [Strip.count,Strip.len]
  have := h.size
  omega

theorem kind (h : Solid M a) {i : Nat} (hi : i < a.width) :
    (a.atPos i).kind = a.raw.head.kind := by
  induction i with
  | zero => rfl
  | succ i ih => exact (h.glue i hi).1.symm.trans (ih (by omega))

theorem body (h : Solid M a) {i : Nat} (hi : i < a.len) :
    (a.atPos (i+1)).shape = .body := by
  unfold Strip.len at hi
  have k : i+1 < a.width := by omega
  have a₁ := h.head _ k
  have a₂ := h.pen_iff k
  have a₃ := h.last _ k
  cases e : (a.atPos (i+1)).shape <;> first | rfl | simp_all only [true_iff] <;> omega

theorem input (h : Solid M a) {i : Nat} (hi : i < a.len) :
    (a.atPos (i+1)).s = a.state M i := by
  have w : i+1 < a.width := by unfold Strip.len at hi; omega
  have e := (h.glue i w).2
  rw [Token.src,h.body hi,Token.dst] at e
  by_cases u : i = 0
  · subst i
    rw [h.head0] at e
    exact (Node.scan.inj (Option.some.inj e)).symm
  · have b : (a.atPos i).shape = .body := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero u
      exact h.body (by omega)
    rw [b] at e
    rw [Strip.state,ite_eq_right u]
    simp only at e
    split at e
    · cases e
    · exact (Node.scan.inj (Option.some.inj e)).symm

theorem step (h : Solid M a) {i : Nat} (hi : i < a.len) :
    (a.state M i).step (a.atPos (i+1)).cell = some (a.state M (i+1)) := by
  have w : i+1 < a.width := by unfold Strip.len at hi; omega
  have e := h.legal _ w
  rw [Token.legal,h.body hi] at e
  rw [← h.input hi]
  exact e.1

theorem accept (h : Solid M a) : (a.state M a.len).accept := by
  have := h.size
  have nz : a.len ≠ 0 := by unfold Strip.len; omega
  obtain ⟨i,eq⟩ := Nat.exists_eq_succ_of_ne_zero nz
  have k : i < a.len := by omega
  have e : i+1+1+2 = a.width := by unfold Strip.len at eq; omega
  have r := h.legal (i+1) (by omega)
  rw [Token.legal,h.body k] at r
  have g := (h.glue (i+1) (by omega)).2
  rw [Token.dst,h.body k,Token.src,(h.pen_iff _).mpr e] at g
  · rw [eq]
    apply r.2
    cases t : (a.atPos (i+1)).finish <;> simp_all only [Bool.false_eq_true, ↓reduceIte,
      Option.some.injEq,reduceCtorEq]
  · omega

private theorem scan_of_steps {xs ys us vs : Tape n} (s : Nat → ControlState n)
    (y : ys.length = xs.length) (u : us.length = xs.length) (v : vs.length = xs.length)
    (e : ∀ i, i < xs.length → (s i).step (sample xs ys us vs i) = some (s (i+1)))
    (t : (s xs.length).accept) : (s 0).Scan xs ys us vs := by
  induction xs generalizing s ys us vs with
  | nil =>
    simp at y u v
    subst ys us vs
    exact t
  | cons x xs ih =>
    cases ys with
    | nil => simp at y
    | cons b ys =>
      cases us with
      | nil => simp at u
      | cons c us =>
        cases vs with
        | nil => simp at v
        | cons d vs =>
          simp only [List.length_cons,Nat.succ.injEq] at y u v
          refine ⟨s 1,e 0 (Nat.succ_pos _),ih (fun j => s (j+1)) y u v ?_ t⟩
          intro i hi
          simpa only [sample,column,List.getElem?_cons_succ] using e (i+1) (Nat.succ_lt_succ hi)

theorem valid (h : Solid M a) : Valid M a.raw := by
  rw [ControlState.valid_iff]
  have e := h.legal 0 h.pos
  rw [Token.legal,h.head0] at e
  refine ⟨e.1,?_⟩
  apply scan_of_steps (a.state M) (by simp [Strip.raw,Strip.project])
    (by simp [Strip.raw,Strip.project]) (by simp [Strip.raw,Strip.project])
  · intro i hi
    have k : i < a.len := by simpa [Strip.raw,Strip.project] using hi
    simp only [sample,Strip.raw,Strip.col a _ k]
    exact h.step k
  · change (a.state M a.raw.count).accept
    rw [Strip.count]
    exact h.accept

theorem state_eq (h : Solid M a) {i : Nat} (hi : i ≤ a.len) :
    scanAt M a.raw i = a.state M i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have k : i < a.len := hi
    have t := (column_ports h.valid (i := i) (by rw [Strip.count]; exact k)).2.1
    rw [ih (by omega)] at t
    simp only [cellAt,sample,Strip.raw,Strip.col a _ k] at t
    exact Option.some.inj (t.symm.trans (h.step k))

end Solid

theorem counters {s t : ControlState n} {p : Cell n} (e : s.step p = some t) :
    t.count.val = min (s.count.val+1) 9 ∧ t.parity.val = (s.parity.val+1)%2 := by
  rw [ControlState.step] at e
  split at e
  · rw [Option.bind_eq_some_iff] at e
    obtain ⟨l,_,k⟩ := e
    obtain ⟨r,_,rfl⟩ := Option.map_eq_some_iff.mp k
    exact ⟨rfl,rfl⟩
  · contradiction

theorem scan_clock {u : Raw m n} (h : Valid M u) {i : Nat} (hi : i ≤ u.count) :
    (scanAt M u i).count.val = min i 9 ∧
    (scanAt M u i).parity.val = (u.head.kind.phase+i)%2 := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    obtain ⟨k,l⟩ := ih (by omega)
    obtain ⟨a,b⟩ := counters (column_ports h (i := i) hi).2.1
    constructor <;> omega

end G3.PacketRows
