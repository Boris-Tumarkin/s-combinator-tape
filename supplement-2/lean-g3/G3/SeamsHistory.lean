import G3.SeamsRows
import G3.Physical

/-! Global physical rows. Consecutive visits share the same actual strip,
but may have independent menu spellings. The hypotheses contain the
packet shapes, the literal initial data, the permitted Q-to-D advances
and the terminal packet. All vertical tests and within-row B-to-A joins
are extracted from the sign reading. -/
namespace G3.Seams
open Reading
open Orbit (Machine Config)
open PacketRows

variable {k m n : Nat} {M : Machine m n} {input : Config m n}
  {d z : Strip m n} {a b : Word} {p q : Prop}

def PairOK (s t : Rail k M) : Prop := Facing M s.row t.row ∧ s.Clean ∧ t.Clean

/-- A physical extension between adjacent comparisons. The two indices
after the rails are the next Q and D header words respectively. -/
inductive Exit (s t : Rail k M) : Word → Word → Prop → Prop where
  | pass {r : Nat} {x a y bodyB : Word} (left : Bool) :
      r < k → Body k bodyB → bodyB.count N + 3043 ≤ r →
      Choice k a x → QEnd k y →
      s.post (s.lastPair t) =
        (stem k bodyB left ++ dFront k r) ++ (run (2*k) N ++ x) →
      t.post (s.lastPair t) = stem k bodyB (!left) ++ (qFront k r ++ grant k y) →
      Exit s t a (preB (k-1) ++ y) (x = run k N ++ a)

theorem Exit.iff {s t : Rail k M} (hk : 6010 ≤ k) (op : s.Opposite t)
    (e : Exit s t a b p) :
    Reads (s.front 0) (t.front 0) ↔ PairOK s t ∧ p ∧ Reads a b := by
  cases e with
  | pass left h₁ h₂ h₃ ch hy u v =>
    rw [Rail.row_iff hk op,u,v,extension_iff hk h₁ h₂ h₃ ch hy left]
    simp only [PairOK,and_assoc]

private theorem flip {x y : Word} : Reads x y ↔ Reads y x := ⟨Reads.swap,Reads.swap⟩

/-- Starting at a D,Q comparison, either reach the actual terminal
packet or cross Q and D and continue. Equality of repeated strips is
literal equality of all packet labels, including their finite guesses. -/
inductive Lines (k : Nat) (M : Machine m n) :
    Strip m n → Strip m n → Word → Word → Prop → Prop where
  | last (d q : Rail k M) {p : Prop} :
      d.Opposite q → Terminal M q.row →
      Exit d q (preA (k-1) false) (preB (k-1)) p →
      Lines k M d.row q.row (d.front 0) (q.front 0) (PairOK d q ∧ p)
  | more (d q e q' : Rail k M) {z : Strip m n} {u v : Word} {p r w : Prop} :
      d.Opposite q → e.Opposite q' → q.row = q'.row → Advances q'.row e.row →
      Exit d q (q'.front 0) (e.front 0) p →
      Exit e q' v u r →
      Lines k M e.row z u v w →
      Lines k M d.row z (d.front 0) (q.front 0)
        (PairOK d q ∧ p ∧ PairOK e q' ∧ r ∧ w)

theorem Lines.iff (hk : 6010 ≤ k) (l : Lines k M d z a b p) :
    Reads a b ↔ p := by
  induction l with
  | last d q op _ e =>
    rw [e.iff hk op,and_iff_left (show Reads (preA (k-1) false) (preB (k-1)) from
      (Reads.runs _).swap.append (Reads.leading false))]
  | more d q e q' op op' _ _ a b _ ih =>
    rw [a.iff hk op,flip (x := q'.front 0),b.iff hk op']
    exact and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr_right fun _ => flip.trans ih

theorem Lines.finish (l : Lines k M d z a b p) (init : Through M input d)
    (h : p) : Last M input z := by
  induction l with
  | last d q _ terminal _ =>
    exact ⟨h.1.2.2.packed,terminal,_,init,h.1.1⟩
  | more d q e q' _ _ eq next _ _ _ ih =>
    obtain ⟨⟨f,_,c⟩,_,⟨f',ce,_⟩,_,w⟩ := h
    rw [← eq] at f' next
    exact ih (.more init c.packed f ce.packed f'.symm next) w

/-- The first Q and the first D header are the fixed literal launch. -/
inductive Started (k : Nat) (M : Machine m n) (input : Config m n) :
    Strip m n → Word → Word → Prop → Prop where
  | start (q d : Rail k M) {z : Strip m n} {u v : Word} {p w : Prop} :
      d.Opposite q → q.row = launch M input → (d.row.atPos 0).B M = firstD M input →
      Advances q.row d.row → Exit d q v u p →
      Lines k M d.row z u v w →
      Started k M input z (q.front 0) (d.front 0) (PairOK d q ∧ p ∧ w)

theorem Started.iff (hk : 6010 ≤ k) (s : Started k M input z a b p) :
    Reads a b ↔ p := by
  cases s with
  | start q d op _ _ _ e l =>
    rw [flip,e.iff hk op]
    exact and_congr_right fun _ => and_congr_right fun _ => flip.trans (l.iff hk)

theorem Started.finish (s : Started k M input z a b p) (h : p) : Last M input z := by
  cases s with
  | start q d _ eq first advance _ l =>
    obtain ⟨⟨f,c,_⟩,_,w⟩ := h
    rw [eq] at f advance
    exact l.finish (.start c.packed first f.symm advance) w

/-- The actual index, marked header and both recovered machine
configurations of a physical reading. -/
theorem Started.report (hk : 6010 ≤ k) (s : Started k M input z a b p)
    (read : Reads a b) {i : Nat} (tag : (z.atPos 0).head.mark = some i) :
    let t := (z.width - Vertical.width input - 4) / 4
    z.raw.row.cfg = Orbit.run M.step input t ∧
    z.raw.prediction = M.step z.raw.row.cfg ∧
    i = Machine.tag z.raw.row.cfg.control (M.top z.raw.row.cfg) := by
  exact PacketRows.event_iff.mp ⟨z,s.finish ((s.iff hk).mp read),rfl,tag,rfl,rfl⟩

theorem Started.halts (hk : 6010 ≤ k) (s : Started k M input z a b p)
    (read : Reads a b) (tag : (z.atPos 0).head.mark = some 10) :
    ∃ t, (Orbit.run M.step input t).control.val = m := by
  exact (PacketRows.halt_iff M input).mp ⟨_,_,_,z,s.finish ((s.iff hk).mp read),rfl,tag,rfl,rfl⟩

end G3.Seams

