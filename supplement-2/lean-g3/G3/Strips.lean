import G3.Eliminate
import G3.Tidy

namespace G3.Packets.Program
open Supply Lineage Encoding

variable {i j : Nat} {P : Program} {w v : Word} {ws : List Word}

theorem Own.fronts (a : P.Own i w v) (j : Nat) : P.Own i (front j w) v := by
  intro u b e
  rcases List.append_eq_append_iff.mp e with ⟨p,_,h⟩ | ⟨p,h,t⟩
  · exact a p b h
  · cases p with
    | nil => exact a [] b t.symm
    | cons s p =>
      have eq : s = .plus none := (List.cons.inj t).1.symm
      have mem : s ∈ List.replicate j Sign.minus := by rw [h]; simp
      simp [eq] at mem

def join (P : Program) (ws : List Word) (v : Word) :=
  (ws.flatMap (front P.k)) ++ v

theorem join_cons (P : Program) (w : Word) (ws : List Word) (v : Word) :
    P.join (w :: ws) v = front P.k w ++ P.join ws v := by simp [join]

def Within (P : Program) (i : Nat) (ws : List Word) (v : Word) :=
  ∀ u w t, ws = u ++ w :: t → P.Own i w (P.join t v)

theorem Entry.join (e : P.Entry v) (ws : List Word) : P.Entry (P.join ws v) := by
  cases ws with
  | nil => exact e
  | cons w ws =>
    rw [join_cons]
    exact ⟨w ++ P.join ws v,by simp [Program.join,e.ne],by simp [front]⟩

theorem assemble (tidy : ∀ w ∈ ws, Tidy P.k i w ∧ Ending P.a w)
    (self : P.Within i ws v) (tail : P.Strip i v) (e : P.Entry v) :
    P.Strip i (P.join ws v) := by
  induction ws with
  | nil => exact tail
  | cons w ws ih =>
    obtain ⟨h,fin⟩ := tidy w (by simp)
    have pat : P.Pattern (fun _ => True) w := h.pattern fun _ _ _ _ => trivial
    rw [join_cons]
    exact .cons (pat.fronts _) (fin.prepend _) (e.join ws)
      ((self [] w ws rfl).fronts _)
      (ih (fun _ m => tidy _ (.tail _ m)) (fun u x t k => self (w::u) x t (by rw [k]; rfl)))

theorem Strip.pad (h : P.Strip i v) (e : P.Entry v) :
    P.Strip i (front P.a v) := by
  have p : P.Pattern (fun _ => True) (List.replicate P.a .minus) := by
    simpa [front] using (Pattern.fronts (P := P) (B := fun _ => True) .nil P.a)
  apply Strip.cons p ⟨[],rfl⟩ e _ h
  intro u b eq
  have mem : Sign.plus none ∈ List.replicate P.a Sign.minus := by
    rw [eq]
    exact List.mem_append_right _ (List.mem_append_left _
      (List.mem_replicate.mpr ⟨by have := P.a_pos; omega,rfl⟩))
  simp at mem

structure LocalChecks (P : Program) (i : Nat) (ws : List Word) : Prop where
  shape : P.WordShape i
  unmarked : Sign.plus (some i) ∉ P.E
  fixed : .minus :: P.r = front P.a (P.join ws [])
  pieces : ∀ w ∈ ws, Tidy P.k i w ∧ Ending P.a w
  ordinary : ∀ w ∈ P.ys, ∀ v, P.Tail v → P.Own i w v
  inside : ∀ v, P.Tail v → P.Within i ws v

theorem LocalChecks.strip (q : P.LocalChecks i ws) (h : P.Tail v) : P.Strip i v := by
  induction h with
  | last => exact .last (by simp [endWord,front,q.unmarked])
  | more mem t ih =>
    obtain ⟨pat,f⟩ := q.shape.packet _ mem
    exact .cons (pat.fronts _) (f.prepend _) t.entry ((q.ordinary _ mem _ t).fronts _) ih

theorem LocalChecks.checks (q : P.LocalChecks i ws) : P.Checks i := by
  refine ⟨q.shape,q.unmarked,fun _ a _ h => (q.ordinary _ a _ h).fronts _,?_⟩
  intro v t
  have eq : (.minus :: P.r) ++ v = front P.a (P.join ws v) := by
    rw [q.fixed]; simp [join,front]
  rw [eq]
  exact (assemble q.pieces (q.inside _ t) (q.strip t) t.entry).pad (t.entry.join _)

theorem Tail.of_words {ys : List Word} (mem : ∀ w ∈ ys, w ∈ P.config.ys) :
    P.Tail (ys.flatten ++ (P.endWord ++ [.minus])) := by
  induction ys with
  | nil => exact .last
  | cons w ys ih =>
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (mem w (by simp))
    rw [List.flatten_cons,List.append_assoc]
    exact .more hu (ih (fun _ h => mem _ (.tail _ h)))

theorem proposal_iff : Proposal i P.config.ys P.launch P.endWord ↔
    ∃ v, P.Tail v ∧ Accepts i (P.launch ++ v) := by
  constructor
  · rintro ⟨ys,hy,a⟩
    exact ⟨_,Tail.of_words hy,a⟩
  · rintro ⟨v,t,a⟩
    obtain ⟨ys,mem,rfl⟩ := t.words
    exact ⟨ys,mem,a⟩

end G3.Packets.Program
