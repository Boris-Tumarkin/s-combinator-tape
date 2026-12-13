import G3.DecodePackets

/-!
At the packet boundary the label test is imposed on actual tokens.
A raw stack word is obtained only after the packet checks. Its length
is determined by the physical number of tokens.
-/
namespace G3.PacketRows
open Orbit Orbit.Machine Horizontal Horizontal.Raw Vertical

variable {m n : Nat} {M : Machine m n} {x : Config m n}
    {u v : Raw m n} {g f : Assignment n} {a b d z : Strip m n}

theorem token_A (h : Valid M u) (g : Assignment n) {i : Nat} (hi : i < u.row.width)
    (r : roleA u.head.kind i = true) :
    (token M u g i).A = incomingA M u g i := by
  rw [Token.A,token_data h g hi,token_src h g hi]
  simp [token,r,incomingA]

theorem token_B (h : Valid M u) (g : Assignment n) {i : Nat} (hi : i < u.row.width)
    (r : roleA u.head.kind i = false) :
    (token M u g i).B M = outgoingB M u g i := by
  rw [Token.B,token_data h g hi,token_dst h g hi]
  simp [token,r,outgoingB]

theorem make_facing (hu : Valid M u) (hv : Valid M v) (c : Cross M u g v f) :
    Facing M (make M u g) (make M v f) := by
  intro i hi hj
  change i < u.row.width at hi
  change i < v.row.width at hj
  change Match M (token M u g i) (token M v f i)
  rcases c i hi hj with ⟨r,s,h⟩|⟨s,r,h⟩
  · refine .inl ⟨(token_role hu g hi).trans r,(token_role hv f hj).trans s,?_⟩
    rw [token_A hu g hi r,token_B hv f hj s]
    exact (slots_iff ..).mp h
  · refine .inr ⟨(token_role hv f hj).trans s,(token_role hu g hi).trans r,?_⟩
    rw [token_A hv f hj s,token_B hu g hi r]
    exact (slots_iff ..).mp h

def launch (M : Machine m n) (x : Config m n) : Strip m n :=
  make M (SlotHistory.first M x) (SlotHistory.single M (SlotHistory.second M x))

def firstD (M : Machine m n) (x : Config m n) : Label m n :=
  outgoingB M (SlotHistory.second M x) (fun _ _ => none) 0

theorem launch_packed (M : Machine m n) (x : Config m n) : Packed M (launch M x) :=
  make_packed (initial_fit M x).valid _

/-- The first Q and its extra D header are literal. Later Q-to-D
passages check advances only against the actual last packet. -/
inductive Through (M : Machine m n) (x : Config m n) : Strip m n → Prop where
  | start {d : Strip m n} : Packed M d → (d.atPos 0).B M = firstD M x →
      Facing M (launch M x) d → Advances (launch M x) d → Through M x d
  | more {d q e : Strip m n} : Through M x d → Packed M q → Facing M d q →
      Packed M e → Facing M q e → Advances q e → Through M x e

theorem Through.packed (h : Through M x d) : Packed M d := by cases h <;> assumption

theorem Through.sound (h : Through M x d) : Prefix M x d.raw := by
  induction h with
  | start v _ c e =>
    have t := c.arrow (launch_packed M x) v e
    rw [launch,SlotHistory.first,make_raw (initial_fit M x).valid] at t
    exact .first (c.symm.solid v (launch_packed M x)).valid t
  | more p v c w t k ih =>
    exact .more ih (c.symm.solid v p.packed).valid (c.compare p.packed v)
      (t.symm.solid w v).valid (t.arrow v w k)

theorem make_through (h : SlotHistory.Through M x u g) : Through M x (make M u g) := by
  induction h with
  | @start g v c =>
    refine .start (make_packed v g) ?_ (make_facing (initial_fit M x).valid v c) .launch
    change (token M _ g 0).B M = _
    rw [token_B v g (show 0 < (SlotHistory.second M x).row.width by
          change 0 < (SlotHistory.second M x).count+3; omega) (by change roleA .S 0 = false; decide)]
    rfl
  | more p v c w t k ih =>
    exact .more ih (make_packed v _) (make_facing p.sound.valid v c)
      (make_packed w _) (make_facing v w t) k

/-- The fixed terminal labels have no remaining carry or control fields. -/
def terminalA (m n : Nat) : Label m n :=
  ⟨⟨.F,.pen,.inr (none,none),.inr (none,none),none⟩,some .pen,fun _ => none⟩

def terminalB (m n : Nat) : Label m n :=
  ⟨⟨.F,.last,.inr (none,none),.inr (none,none),none⟩,none,fun _ => none⟩

def Terminal (M : Machine m n) (z : Strip m n) : Prop :=
  (z.atPos (z.width-2)).A = terminalA m n ∧
  (z.atPos (z.width-1)).B M = terminalB m n

def Last (M : Machine m n) (x : Config m n) (z : Strip m n) : Prop :=
  Packed M z ∧ Terminal M z ∧ ∃ d, Through M x d ∧ Facing M d z

theorem Last.sound (h : Last M x z) : Finish M x z.raw := by
  obtain ⟨v,⟨_,e⟩,d,p,c⟩ := h
  have s := c.symm.solid v p.packed
  have k : (z.atPos (z.width-1)).datum.kind = .F := congrArg (fun l => l.datum.kind) e
  rw [Token.datum_kind,s.kind (by have := v.pos; omega)] at k
  exact ⟨s.valid,k,_,p.sound,c.compare p.packed v⟩

theorem make_terminal (h : Valid M u) (k : u.head.kind = .F)
    (e : ∀ i, g (u.count+1) i = none) : Terminal M (make M u g) := by
  have t : g (u.count+1) = fun _ => none := funext e
  have p := make_packed h g
  have ua : u.count+1 < u.row.width := by change u.count+1 < u.count+3; omega
  have ub : u.count+2 < u.row.width := by change u.count+2 < u.count+3; omega
  have br : roleA u.head.kind (u.count+2) = false :=
    (token_role h g ub).symm.trans (p.last_role rfl)
  have ar : roleA u.head.kind (u.count+1) = true := by
    have r := p.flip (u.count+1) ub
    change (token M u g (u.count+2)).role = !(token M u g (u.count+1)).role at r
    rw [token_role h g ub,token_role h g ua,br] at r
    simpa using r.symm
  change (token M u g (u.count+1)).A = _ ∧ (token M u g (u.count+2)).B M = _
  have a : (token M u g (u.count+1)).shape = .pen := by
    simp [token,show ¬u.count+1 ≤ u.count by omega]
  have b : (token M u g (u.count+2)).shape = .last :=
    (p.last (u.count+2) ub).mpr rfl
  have a₁ : (token M u g (u.count+1)).guess = fun _ => none := by
    simp [token,ar,t]
  have b₁ : (token M u g (u.count+2)).guess = fun _ => none := by
    simp [token,br,t]
  have ka : (token M u g (u.count+1)).kind = .F := k
  have kb : (token M u g (u.count+2)).kind = .F := k
  rw [Token.A,Token.B,Token.datum,Token.datum,Token.src,Token.dst,a,b,a₁,b₁,ka,kb]
  exact ⟨rfl,rfl⟩

theorem make_last (h : SlotHistory.Last M x u g) : Last M x (make M u g) := by
  obtain ⟨v,k,e,_,_,p,c⟩ := h
  exact ⟨make_packed v _,make_terminal v k e,_,make_through p,make_facing p.sound.valid v c⟩

/-- Report from a packet history. The index counts physical tokens of
the final Q. Each printed stack is recovered by dropping zero padding. -/
def Event (M : Machine m n) (x : Config m n) (s j : Nat) (old new : Config m n) : Prop :=
  ∃ z, Last M x z ∧ (z.width-width x-4)/4 = s ∧ (z.atPos 0).head.mark = some j ∧
    z.raw.row.cfg = old ∧ z.raw.prediction = new

theorem event_iff {s j : Nat} {old new : Config m n} :
    Event M x s j old new ↔
    old = run M.step x s ∧ new = M.step old ∧ j = tag old.control (M.top old) := by
  constructor
  · rintro ⟨z,h,k,e,t,r⟩
    refine Vertical.event_iff.mp ⟨_,h.sound,?_,e,t,r⟩
    obtain ⟨v,_,_,p,c⟩ := h
    rw [index,(c.symm.solid v p.packed).width]
    exact k
  · intro h
    obtain ⟨u,g,l,k,e,t,r⟩ := SlotHistory.event_iff.mpr h
    refine ⟨_,make_last l,k,e,?_⟩
    rw [make_raw l.1]
    exact ⟨t,r⟩

theorem halt_iff (M : Machine m n) (x : Config m n) :
    (∃ s old new, Event M x s 10 old new) ↔ ∃ s, (run M.step x s).control.val = m := by
  rw [← Machine.halt_iff M (width x) x]
  simp only [event_iff,report_iff]

end G3.PacketRows
