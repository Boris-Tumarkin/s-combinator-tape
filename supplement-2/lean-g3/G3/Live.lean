import G3.Future
import G3.ShortGrant

namespace G3.Packets
open Exclude Supply Menu Lineage
abbrev Point := Cursor Data

def Avoid (i : Nat) (w v : Word) :=
  ¬ AcceptsFrom i w v ∧ ¬ AcceptsFrom i v w

variable {i : Nat} {u v x y : Word}

theorem Avoid.self (h : ¬ SuffixAccepts i x) : Avoid i x x :=
  ⟨fun a => h ⟨[],x,rfl,a⟩,fun a => h ⟨[],x,rfl,a⟩⟩

theorem Avoid.advance (h : Avoid i (u ++ x) (v ++ y))
    (r : Reading.Reads (u.map bit) (v.map bit)) : Avoid i x y := by
  have pre : ∀ {a b t s : Word}, Reading.Reads (a.map bit) (b.map bit) →
      AcceptsFrom i t s → AcceptsFrom i (a ++ t) (b ++ s) := by
    rintro a b t s e ⟨m,n,z,rfl,rfl,d⟩
    exact ⟨a ++ m,b ++ n,z,by simp,by simp,by simpa only [List.map_append] using e.append d⟩
  exact ⟨fun a => h.1 (pre r a),fun a => h.2 (pre r.swap a)⟩

theorem Avoid.pay (n : Nat) (h : Avoid i (padded n x) (front n y)) :
    Avoid i x y := by
  apply Avoid.advance h
  rw [List.map_replicate,List.map_replicate]
  exact (Reading.Reads.runs n).swap

theorem ret_avoid {w t : Word} (r : Lineage.Return w t) (v : Word)
    (quiet : ¬ SuffixAccepts i (w ++ v)) : Avoid i (t ++ v) v := by
  obtain ⟨before,p,j,rfl,read⟩ := r
  apply Avoid.advance (u := p ++ [.plus j]) (v := (p ++ [.plus j]) ++ t) _ read
  simp only [List.append_assoc]
  apply Avoid.self
  rintro ⟨a,b,e,h⟩
  exact quiet ⟨before ++ a,b,by simpa [List.append_assoc] using congrArg (before ++ ·) e,h⟩

namespace Program
variable {P : Program} {z : Data} {w : Word} {I : Point → Prop} {l n : Point}

def Suffix (P : Program) (z : Data) (r : Word) :=
  ∃ b, P.Grant P.saved z b ∧ r = front P.ell b

structure Fit (P : Program) (z : Data) (w : Word) : Prop where
  base : z ≠ .stop → P.saved z
  ends : ∃ u, w = u ++ [.minus]
  last : z ≠ .stop → Ending P.a w
  long : Grants P.a P.k w (P.Suffix z)

structure Layout (P : Program) (i : Nat) : Prop where
  big : P.m < negatives (.minus :: P.r)
  launch : ∀ {z}, P.saved z → P.Fit z (.minus :: P.r)
  writer : ∀ {z w}, P.saved z → w ∈ P.ys → P.Fit z (front P.k w)
  body : ∀ {z w}, P.Body P.saved z w → P.Fit z w
  grant : ∀ {z w}, P.Grant P.saved z w → P.Fit z w
  short : ∀ {z w}, P.Grant P.saved z w → ∀ j, j ≤ 2 → P.Fit z (padded j (front P.ell w))
  shield : ∀ {z w}, P.Grant P.saved z w → BFront i (w ++ P.future z)

def Clean (P : Program) (i : Nat) (x : Point) :=
  P.Fit x.label x.word ∧ ¬ SuffixAccepts i (x.full P.future)

structure Group (P : Program) (i : Nat) (I : Point → Prop) : Prop where
  clean : ∀ t, I t → P.Clean i t
  pair : ∀ t u, I t → I u → Avoid i (t.full P.future) (u.full P.future)

/-- The uniform continuation is used only to refute spurious pairs. -/
def Live (P : Program) (i : Nat) (p : Data) :=
  ∃ I, P.Group i I ∧ Interior id I p

theorem Fit.ne (h : P.Fit z w) : w ≠ [] := by
  obtain ⟨u,rfl⟩ := h.ends
  simp

theorem Clean.one (a : P.Clean i l) : P.Live i (l.data id) :=
  ⟨fun x => x = l, ⟨by rintro _ rfl; exact a,by rintro _ _ rfl rfl; exact Avoid.self a.2⟩,
    Interior.input (x := l) rfl a.1.ne⟩

theorem Clean.both (a : P.Clean i l) (b : P.Clean i n)
    (h : Avoid i (l.full P.future) (n.full P.future)) :
    P.Live i (.union (l.data id) (n.data id)) := by
  let I := fun x => x = l ∨ x = n
  have g : P.Group i I := by
    constructor
    · rintro _ (rfl|rfl)
      · exact a
      · exact b
    · rintro _ _ (rfl|rfl) (rfl|rfl)
      · exact Avoid.self a.2
      · exact h
      · exact ⟨h.2,h.1⟩
      · exact Avoid.self b.2
  exact ⟨I,g,Interior.both (Together.input (.inl rfl) (.inr rfl)) a.1.ne b.1.ne⟩

theorem Group.quiet (g : P.Group i I) : ¬ Future i I P.future := by
  rintro (⟨u,v,hu,hv,h⟩|⟨x,⟨a,ha⟩,h⟩)
  · exact (g.pair _ _ hu hv).1 h
  · exact (g.clean _ ha).2 ⟨a,x.full P.future,by simp [Cursor.pre,Cursor.full],h⟩

theorem Group.avoid (g : P.Group i I) (h : Together I l n) :
    Avoid i (l.full P.future) (n.full P.future) :=
  ⟨fun k => g.quiet (h.back k),fun k => g.quiet (h.swap.back k)⟩

end Program
end G3.Packets
