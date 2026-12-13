import G3.Pay
import G3.WordShape
import G3.Sound
import G3.Detector

namespace G3.Packets.Program
open Supply Lineage Exclude

variable {P : Program} {i : Nat} {w v x : Word}

/-- After a grant has paid for the last 2k negatives and the next k
    negatives, the two residual spellings must fail in both orders.
    This only concerns grants within ONE particular packet. -/
def Own (P : Program) (i : Nat) (w v : Word) :=
  ∀ u b, w = u ++ padded (P.a+P.k) (front P.ell b) →
    Avoid i (front P.ell b ++ v) (v.drop P.k)

def Entry (P : Program) (v : Word) := ∃ y, y ≠ [] ∧ v = front P.k y

theorem Entry.ne (e : P.Entry v) : v ≠ [] := by
  obtain ⟨y,h,rfl⟩ := e
  simp [front,h]

theorem Entry.avoid {j} (e : P.Entry v) (hj : j ≤ P.k)
    (endPair : j = P.k → Avoid i ((Sign.minus :: x) ++ v) (v.drop P.k)) :
    Avoid i (padded j (.minus :: x) ++ v) v := by
  obtain ⟨y,ne,rfl⟩ := e
  have a : (front P.k y).drop P.k = y := by simp [front]
  rw [a] at endPair
  have u : x ++ front P.k y ≠ [] := by simp [front,ne]
  simpa only [padded,List.append_assoc,List.cons_append] using pay_le u ne hj endPair

theorem Own.after {B : Word → Prop} (e : P.Entry v) (o : P.Own i w v)
    (pattern : P.Pattern B w) (ret : AfterRun P.a w x) :
    Avoid i (x ++ v) v := by
  have ok := pattern.long (R := fun r => ∃ b, r = front P.ell b)
    (fun b _ => ⟨b,rfl⟩)
  obtain ⟨j,r,hj,rfl,⟨b,rfl⟩,full⟩ := ret.grant ok
  apply e.avoid (x := front (P.g+5) b) hj
  intro eq
  obtain ⟨u,split,_⟩ := full eq
  exact o u b split

/-- A fixed strip may be an arbitrary sequence of complete packets.
    Each packet test only refers to the packet and its own suffix. -/
inductive Strip (P : Program) (i : Nat) : Word → Prop
  | last {w : Word} : Sign.plus (some i) ∉ w → Strip P i w
  | cons {w v : Word} {B : Word → Prop} : P.Pattern B w → Ending P.a w →
      P.Entry v → P.Own i w v → Strip P i v → Strip P i (w ++ v)

theorem Strip.reject (h : P.Strip i w) : ¬ SuffixAccepts i w := by
  induction h with
  | last absent =>
    rintro ⟨a,b,rfl,p,q,t,rfl,_,_⟩
    exact absent (by simp)
  | cons pat last e own _ ih =>
    intro h
    rcases suffix_step h e.ne (last.last P.a_pos) with r | ⟨t,r,bad⟩
    · exact ih r
    · exact bad (own.after e pat (r.after last))

theorem Tail.entry (h : P.Tail v) : P.Entry v := by
  cases h with
  | last => exact ⟨P.E ++ [.minus],by simp,by simp [endWord,front]⟩
  | @more w v _ t =>
    have ne : v ≠ [] := by cases t <;> simp [endWord,front,k]
    exact ⟨w ++ v,by simp [ne],by simp [front]⟩

structure Checks (P : Program) (i : Nat) : Prop where
  shape : P.WordShape i
  unmarked : Sign.plus (some i) ∉ P.E
  same : ∀ w ∈ P.ys, ∀ v, P.Tail v → P.Own i (front P.k w) v
  fixed : ∀ v, P.Tail v → P.Strip i ((.minus :: P.r) ++ v)

theorem Checks.strip (c : P.Checks i) (h : P.Tail v) : P.Strip i v := by
  induction h with
  | last => exact .last (by simp [endWord,front,c.unmarked])
  | more mem t ih =>
    obtain ⟨pat,endw⟩ := c.shape.packet _ mem
    exact .cons (pat.fronts _) (endw.prepend _) t.entry (c.same _ mem _ t) ih

theorem Checks.no_writer (c : P.Checks i) (mem : w ∈ P.ys) (t : P.Tail v) :
    ¬ SuffixAccepts i (Lineage.writer P.d (front P.k w) ++ v) := by
  intro h
  obtain ⟨pat,endw⟩ := c.shape.packet _ mem
  have he : Ending P.a (front P.k w) := endw.prepend _
  have last : Ending P.a (Lineage.writer P.d (front P.k w)) :=
    (he.prepend [.minus]).prepend _
  rcases suffix_step h t.entry.ne (last.last P.a_pos) with hv | ⟨r,ret,bad⟩
  · exact (c.strip t).reject hv
  rcases ret.writer he P.a_pos with ⟨j,hj,rfl⟩ | run
  · have lt : j < P.k := by unfold d at hj; unfold k; omega
    exact bad (t.entry.avoid (Nat.le_of_lt lt) (fun eq => (Nat.ne_of_lt lt eq).elim))
  · exact bad ((c.same _ mem _ t).after t.entry (pat.fronts _) run)

theorem Checks.final (c : P.Checks i) (w : Word) (f : P.final w) :
    Sign.plus (some i) ∉ w := by
  obtain ⟨u,eq⟩ := (c.shape.final w f).2.2
  intro m
  have a : Sign.plus (some i) ∈ P.E ++ [.minus] := by rw [eq]; exact List.mem_append_right _ m
  simp [c.unmarked] at a

theorem Checks.read (c : P.Checks i) (h : P.Trace i) :
    ∃ v, P.Tail v ∧ Accepts i (P.launch ++ v) := by
  rcases h with ⟨v,t,a⟩ | ⟨w,mem,v,t,a⟩
  · have eq : P.launch ++ v = padded P.m ((.minus :: P.r) ++ v) := by simp [launch,padded]
    rw [eq] at a
    rcases from_pad a with r | r
    · exact ⟨v,t,by rwa [eq]⟩
    · exact ((c.fixed _ t).reject r).elim
  · exact (c.no_writer mem t a).elim

theorem Tail.words (h : P.Tail v) : ∃ ys : List Word,
    (∀ w ∈ ys, w ∈ P.config.ys) ∧ v = ys.flatten ++ (P.endWord ++ [.minus]) := by
  induction h with
  | last => exact ⟨[],by simp,rfl⟩
  | @more w v mem _ ih =>
    obtain ⟨ys,sub,rfl⟩ := ih
    refine ⟨front P.k w :: ys,?_,by simp⟩
    intro a m
    rcases List.mem_cons.mp m with rfl|h
    · exact List.mem_map.mpr ⟨_,mem,rfl⟩
    · exact sub a h

open STape STape.Tm
theorem Checks.proposal (c : P.Checks i) {x : Tm} (r : IRed P.term x) (hit : Raw i x) :
    Proposal i P.config.ys P.launch P.endWord := by
  obtain ⟨v,t,a⟩ := c.read (trace c.shape.layout c.shape.sources c.final c.unmarked r hit)
  obtain ⟨ys,mem,rfl⟩ := t.words
  exact ⟨ys,mem,a⟩

theorem Checks.iff (c : P.Checks i) :
    (∃ x, IRed P.term x ∧ Raw i x) ↔ Proposal i P.config.ys P.launch P.endWord := by
  constructor
  · rintro ⟨x,r,h⟩
    exact c.proposal r h
  · intro prop
    exact (raw_iff_ticks P.d P.config.ys P.launch P.endWord i).mpr
      (proposal_ticks (show 0 < P.d by unfold d; omega) P.config.nonempty prop)

theorem Checks.ticks (c : P.Checks i) :
    (∃ n, detects i (STape.ticks n P.term) = true) ↔
      Proposal i P.config.ys P.launch P.endWord := by
  simp only [detects_spec]
  exact (raw_iff_ticks P.d P.config.ys P.launch P.endWord i).symm.trans c.iff

theorem Checks.fair (c : P.Checks i) :
    (∀ r : IRun, r.tree 0 = P.term → r.Fair → ∃ n, detects i (r.tree n) = true) ↔
      Proposal i P.config.ys P.launch P.endWord := by
  simp only [detects_spec]
  exact (raw_iff_fair P.d P.config.ys P.launch P.endWord i).symm.trans c.iff

end G3.Packets.Program
