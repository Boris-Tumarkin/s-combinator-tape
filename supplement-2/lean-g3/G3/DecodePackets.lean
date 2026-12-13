import G3.Recover

namespace G3.PacketRows
open Orbit Horizontal Horizontal.Raw Vertical

variable {m n : Nat} {M : Machine m n} {a b : Strip m n}

private theorem place_body {w i : Nat} (hi : i < w-3) :
    place w (i+1) = if i = 0 then .first else .cell := by
  unfold place
  (repeat' split) <;> first | rfl | omega

private theorem place_pen {w i : Nat} (hi : i+1+2 = w) (h : 4 ≤ w) :
    place w (i+1) = .pen := by
  unfold place
  (repeat' split) <;> first | rfl | omega

private theorem place_last {w i : Nat} (hi : i+1+1 = w) (h : 4 ≤ w) :
    place w (i+1) = .last := by
  unfold place
  (repeat' split) <;> first | rfl | omega

theorem Solid.data (h : Solid M a) {i : Nat} (hi : i < a.width) :
    (a.atPos i).datum = Vertical.data a.raw i := by
  rw [Token.datum,Vertical.data,h.width,h.kind hi]
  cases i with
  | zero =>
    rw [h.head0]
    simp [Strip.raw,place,value]
    split <;> simp_all
  | succ i =>
    have lo := h.size
    by_cases k : i < a.len
    · have c := (scan_clock h.valid (i := i) (by rw [Strip.count]; omega)).1
      rw [h.state_eq (by omega),← h.input k] at c
      have e : (a.atPos (i+1)).s.count.val = 0 ↔ i = 0 := by omega
      rw [h.body k,place_body k]
      simp only [value,Strip.raw,Strip.col a _ k]
      simp [e]
    · have alt : i+1+2 = a.width ∨ i+1+1 = a.width := by
        unfold Strip.len at k
        omega
      rcases alt with left|right
      · rw [(h.pen_iff hi).mpr left,place_pen left lo]
        simp [value,Strip.raw,Strip.outside a _ (Nat.le_of_not_lt k)]
      · rw [(h.last _ hi).mpr right,place_last right lo]
        simp [value,Strip.raw,Strip.outside a _ (Nat.le_of_not_lt k)]

theorem Facing.compare (h : Facing M a b) (p : Packed M a) (q : Packed M b) :
    Compare a.raw b.raw := by
  have u := h.solid p q
  have v := h.symm.solid q p
  intro i hi hj
  rw [u.width] at hi
  rw [v.width] at hj
  rw [← u.data hi,← v.data hj]
  exact (h i hi hj).compatible

theorem Facing.adjacent (h : Facing M a b) (p : Packed M a) (q : Packed M b) :
    Adjacent M.step a.raw.row b.raw.row :=
  (h.compare p q).sound (h.solid p q).valid (h.symm.solid q p).valid

/-- A Q-end packet and the next D header supply this condition, even
when the pieces earlier in Q have not yet been identified. -/
def Advances (a b : Strip m n) : Prop :=
  (a.atPos (a.width-1)).kind.Next (b.atPos 0).kind

theorem Facing.arrow (h : Facing M a b) (p : Packed M a) (q : Packed M b)
    (k : Advances a b) : Arrow a.raw b.raw := by
  have u : (a.atPos (a.width-1)).kind = a.raw.head.kind :=
    (h.solid p q).kind (by have := p.pos; omega)
  unfold Advances at k
  rw [u] at k
  exact ⟨h.compare p q,k.clock.1⟩

def token (M : Machine m n) (u : Raw m n) (g : Assignment n) (i : Nat) : Token m n :=
  ⟨u.head,
    if i = 0 then .header else if i ≤ u.count then .body else
      if i = u.count+1 then .pen else .last,
    cellAt u (i-1),scanAt M u (i-1),scanAt M u i,decide (i = u.count),
    if roleA u.head.kind i then g i else if i = 0 then fun _ => none else g (i-1)⟩

def make (M : Machine m n) (u : Raw m n) (g : Assignment n) : Strip m n :=
  ⟨u.row.width,token M u g⟩

variable {u v : Raw m n} {g f : Assignment n}

theorem make_raw (h : Valid M u) (g : Assignment n) : (make M u g).raw = u := by
  have e : (make M u g).len = u.count := by simp [Strip.len,make,row]
  have pr (x : Tape n) (l : x.length = u.count) (r : Cell n → Sym n)
      (t : ∀ i, r (cellAt u i) = column x i) :
      (make M u g).project r = x := by
    apply List.ext_getElem
    · simp [Strip.project,e,l]
    · intro i _ hi
      simp only [Strip.project,List.getElem_ofFn,make,token,Nat.add_sub_cancel]
      rw [t i,column,List.getElem?_eq_getElem hi,Option.join_some]
  obtain ⟨i,j,_⟩ := h.input
  obtain ⟨k,l,_⟩ := h.output
  rw [Strip.raw,pr _ i Cell.x (fun _ => rfl),pr _ j Cell.y (fun _ => rfl),
      pr _ k Cell.u (fun _ => rfl),pr _ l Cell.v (fun _ => rfl)]
  rfl

theorem token_role (h : Valid M u) (g : Assignment n) {i : Nat} (hi : i < u.row.width) :
    (token M u g i).role = roleA u.head.kind i := by
  have lo := h.cutoff
  have parity := h.parity
  change i < u.count+3 at hi
  change (u.count+3)%2 ≠ u.head.kind.phase%2 at parity
  cases i with
  | zero => rfl
  | succ i =>
    by_cases c : i < u.count
    · have clock := (scan_clock h (i := i) (by omega)).2
      simp only [Token.role,token,Nat.succ_ne_zero,↓reduceIte,show i+1 ≤ u.count from c,
        Nat.add_sub_cancel,roleA,decide_eq_decide]
      omega
    · have e : ¬i+1 ≤ u.count := c
      by_cases d : i = u.count
      · subst i
        simp [Token.role,token,roleA,e]
        omega
      · simp [Token.role,token,roleA,e,d]
        omega

theorem token_src (_h : Valid M u) (g : Assignment n) {i : Nat} (hi : i < u.row.width) :
    (token M u g i).src = before M u i := by
  change i < u.count+3 at hi
  cases i with
  | zero => rfl
  | succ i =>
    by_cases c : i < u.count
    · simp [Token.src,token,before,after,c,show i+1 ≤ u.count from c]
    · have e : ¬i+1 ≤ u.count := c
      by_cases d : i = u.count
      · subst i
        simp [Token.src,token,before,after,e,c]
      · have t : i = u.count+1 := by omega
        subst i
        simp [Token.src,token,before,after,e,c]

theorem token_dst (h : Valid M u) (g : Assignment n) {i : Nat} (hi : i < u.row.width) :
    (token M u g i).dst M = after M u i := by
  change i < u.count+3 at hi
  have := h.cutoff
  cases i with
  | zero => exact (header_port h).symm
  | succ i =>
    by_cases c : i+1 ≤ u.count
    · rcases Nat.lt_or_eq_of_le c with k|k
      · simp [Token.dst,token,after,c,k,Nat.ne_of_lt k]
      · simp [Token.dst,token,after,k,show u.count ≠ 0 by omega]
    · by_cases d : i = u.count
      · subst i
        simp [Token.dst,token,after,c,show ¬u.count + 1 < u.count by omega]
      · have t : i = u.count+1 := by omega
        subst i
        simp [Token.dst,token,after,c,show ¬u.count+1+1 < u.count by omega,
          show u.count+1+1 ≠ u.count by omega]

theorem token_legal (h : Valid M u) (g : Assignment n) {i : Nat} (hi : i < u.row.width) :
    (token M u g i).legal M := by
  cases i with
  | zero =>
    have e := token_role h g hi
    change (token M u g 0).head.new = _ ∧ _
    refine ⟨h.control,?_⟩
    intro r c
    rw [e] at r
    simp [token,r]
  | succ i =>
    by_cases k : i < u.count
    · obtain ⟨_,t,r⟩ := column_ports h k
      have ok : i+1 = u.count → (scanAt M u (i+1)).accept := by
        intro d
        rcases r with e|e
        · simp [after,d] at e
        · exact e.2
      simp only [Token.legal,token,Nat.succ_ne_zero,show i+1 ≤ u.count from k,
        ↓reduceIte,Nat.add_sub_cancel,decide_eq_true_eq]
      exact ⟨t,ok⟩
    · by_cases d : i = u.count
      · subst i
        simp [Token.legal,token,show ¬u.count+1 ≤ u.count by omega]
      · simp [Token.legal,token,show ¬i+1 ≤ u.count from k,d]

theorem make_packed (h : Valid M u) (g : Assignment n) : Packed M (make M u g) := by
  have lo := h.cutoff
  refine ⟨by change 0 < u.count+3; omega, fun _ hi => token_legal h g hi,?_,?_,?_,?_,?_⟩
  · intro i _
    simp only [make,token]
    (repeat' split) <;> simp_all
  · intro i hi
    change i < u.count+3 at hi
    change (token M u g i).shape = .last ↔ i+1 = u.count+3
    simp only [token]
    (repeat' split) <;> simp <;> omega
  · intro i hi
    change i+1 < u.row.width at hi
    simp only [make,token_role h g hi,token_role h g (show i < u.row.width by omega),
      roleA]
    by_cases t : (u.head.kind.phase + i) % 2 = 1 <;> simp [t] <;> omega
  · intro i hi r
    change i+1 < u.row.width at hi
    have k : i < u.row.width := by omega
    refine ⟨⟨rfl,(token_dst h g k).trans (token_src h g hi).symm⟩,?_⟩
    have a : roleA u.head.kind i = true := (token_role h g k).symm.trans r
    have b : roleA u.head.kind (i+1) = false := by
      simp [roleA] at a ⊢
      omega
    simp [make,token,a,b]
  · exact fun _ _ _ => rfl

theorem token_data (h : Valid M u) (g : Assignment n) {i : Nat} (hi : i < u.row.width) :
    (token M u g i).datum = data u i := by
  have s : Solid M (make M u g) := by
    refine ⟨make_packed h g,?_⟩
    intro j hj
    change j+1 < u.row.width at hj
    exact ⟨rfl,(token_dst h g (show j < u.row.width by omega)).trans (token_src h g hj).symm⟩
  have t := s.data hi
  rw [make_raw h] at t
  exact t

end G3.PacketRows
