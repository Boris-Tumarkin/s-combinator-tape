import G3.SeamsAt

namespace G3.Encoding.Frame
open Supply PacketRows
open RowWord
open Orbit (Machine)
open Vertical (color)
open Packets (front)
open Reading (preB)
variable {m n i j : Nat} {M : Machine m n} {d q : Strip m n}
  {u v : Word} {s : Bool}

def gate (M : Machine m n) (d : Strip m n) (u : Word) (j : Nat) : Word :=
  if (d.atPos j).role then remA M d u j
  else sideB ((d.atPos j).B M) (post M d u j)

theorem postN (h : Begins u) (r : (d.atPos j).role = false) :
    Begins (post M d u j) := by
  simp only [post,r,Bool.false_eq_true,ite_false,postB]
  split
  · exact h
  · have aux (c : Bool) (t : Word) (ne : t ≠ []) : Begins (tail (k m n) c t) := by
      have := k_ge m n
      have ok : ∀ a : Nat, 0 < a → ∀ b : Reading.Word,
          Begins (plain (Reading.run a Reading.N ++ b) ++ t) := by
        intro a h b
        rw [Seams.ncons h]
        exact ⟨plain _ ++ t,rfl,by simp [ne]⟩
      cases c
      · exact ok (3*k m n) (by omega) _
      · exact ok (2*k m n) (by omega) []
    apply aux
    simp [suffix,front]
    have := k_ge m n
    omega

private theorem post_ne (_h : Begins u) (r : (d.atPos j).role = true) :
    post M d u j ≠ [] := by
  simp only [post,r,ite_true,grants,plain]
  intro z
  have ne : Seams.grants (k m n) [] ≠ [] := by
    simp [Seams.grants]
    have := k_ge m n
    omega
  exact ne (List.map_eq_nil_iff.mp (List.append_eq_nil_iff.mp z).1)

theorem body (r : (d.atPos j).role = true) (t : (q.atPos j).role = false)
    (hu : Begins u) (hv : Begins v)
    (h : ReadingAt i s (gate M d u j) (gate M q v j)) :
    PacketRows.Match M (d.atPos j) (q.atPos j) ∧
      ReadingAt i s (post M d u j) (post M q v j) := by
  simp only [gate,r,t,ite_true,Bool.false_eq_true,ite_false,remA] at h
  obtain ⟨test,rest⟩ := h.body (post_ne hu r) (postN hv t)
  exact ⟨.inl ⟨r,t,test⟩,rest⟩

theorem advance_body (op : (d.atPos j).role ≠ (q.atPos j).role)
    (hu : Begins u) (hv : Begins v)
    (h : ReadingAt i s (gate M d u j) (gate M q v j)) :
    PacketRows.Match M (d.atPos j) (q.atPos j) ∧
      ReadingAt i s (post M d u j) (post M q v j) := by
  cases r : (d.atPos j).role <;> cases t : (q.atPos j).role
  · exact (op (r.trans t.symm)).elim
  · obtain ⟨test,rest⟩ := body t r hv hu h.swap
    exact ⟨test.symm,by simpa using rest.swap⟩
  · exact body r t hu hv h
  · exact (op (r.trans t.symm)).elim

theorem advance_seam (pd : Frame M d) (pq : Frame M q)
    (ud : j+1 < d.width) (uq : j+1 < q.width)
    (r : (d.atPos j).role = false) (t : (q.atPos j).role = true)
    (hu : Begins u) (hv : Begins v)
    (h : ReadingAt i s (post M d u j) (post M q v j)) :
    shade (d.atPos (j+1)).A = color (d.atPos j).kind ∧
    ReadingAt i s (gate M d u (j+1)) (gate M q v (j+1)) := by
  have d' : (d.atPos (j+1)).role = true := by rw [pd.flip _ ud,r]; rfl
  have q' : (q.atPos (j+1)).role = false := by rw [pq.flip _ uq,t]; rfl
  have next : post M d u j = tail (k m n) (color (d.atPos j).kind)
      (front (k m n) (decorated (k m n) (shade (d.atPos (j+1)).A)
        (remA M d u (j+1)))) := by
    simp only [post,r,Bool.false_eq_true,ite_false,postB,Nat.ne_of_lt ud]
    rw [pd.lead_pair _ ud d']
    simp only [pair,shade,remA,post,d',ite_true,postB]
  have inner : post M q v j = grants (k m n)
      (outB (k m n) ((q.atPos (j+1)).B M) (post M q v (j+1))) := by
    simp only [post,t,q',ite_true,Bool.false_eq_true,ite_false]
  rw [next,inner] at h
  simp only [gate,d',q',ite_true,Bool.false_eq_true,ite_false]
  exact h.seam (post_ne hu d') (postN hv q').ne

theorem after (pd : Frame M d) (pq : Frame M q)
    (hd : D d) (hq : Q q) (hu : Begins u) (hv : Begins v)
    (h : ReadingAt i s (gate M d u 0) (gate M q v 0))
    (ud : j < d.width) (uq : j < q.width) :
    PacketRows.Match M (d.atPos j) (q.atPos j) ∧
    ReadingAt i s (post M d u j) (post M q v j) := by
  induction j with
  | zero =>
    exact advance_body (by rw [show _ = false from hd,show _ = true from hq]; decide) hu hv h
  | succ j ih =>
    obtain ⟨test,rest⟩ := ih (by omega) (by omega)
    have op : (d.atPos (j+1)).role ≠ (q.atPos (j+1)).role := by
      rw [pd.flip _ ud,pq.flip _ uq]
      rcases test with ⟨r,t,_⟩|⟨r,t,_⟩ <;> rw [r,t] <;> decide
    apply advance_body op hu hv
    rcases test with ⟨r,t,_⟩|⟨r,t,_⟩
    · simpa using (advance_seam pq pd uq ud t r hv hu rest.swap).2.swap
    · exact (advance_seam pd pq ud uq t r hu hv rest).2

private theorem prior (pd : Frame M d) (u : i < d.width)
    (e : (d.atPos i).shape = .pen) : i+2 = d.width := by
  have j : i+1 < d.width := by
    have ne : i+1 ≠ d.width := by
      intro f
      have t := (pd.last _ u).mpr f
      rw [e] at t
      contradiction
    omega
  have glue := (pd.packet i j (by rw [Token.role,e])).1.2
  apply (pd.last _ j).mp
  rw [Token.dst,e] at glue
  cases f : (d.atPos (i+1)).shape <;> simp [Token.src,f] at glue ⊢

/-- Recover width before invoking Packed, which already asks for
seam colors even on the longer of the two strips. -/
theorem width (pd : Frame M d) (pq : Frame M q) (h : Facing M d q) (le : q.width ≤ d.width) :
    d.width = q.width + 1 := by
  let j := q.width - 1
  have u : j + 1 = q.width := by have := pq.pos; unfold j; omega
  have e := (Token.pos_last _).mpr ((pq.last j (by omega)).mpr u)
  have c := (h j (by omega) (by omega)).compatible
  have f : (d.atPos j).shape = .pen := by
    apply (Token.pos_pen _).mp
    rcases c with ⟨_,p,_⟩ | ⟨_,p,_⟩ <;> rw [e] at p
    · cases (d.atPos j).datum.pos <;> simp_all [Vertical.Place.follows]
    · cases f : (d.atPos j).datum.pos <;> simp [f,Vertical.Place.follows] at p ⊢
  have := pd.prior (by omega) f
  omega


private theorem is_head (a : Token m n) : a.datum.pos = .header ↔ a.shape = .header := by
  cases h : a.shape <;> simp [Token.datum,h]
  split <;> simp

private theorem head_match {a b : Token m n} (h : PacketRows.Match M a b) :
    a.shape = .header ↔ b.shape = .header := by
  rw [← is_head,← is_head]
  have both : ∀ x y : Vertical.Place, x.follows y = true → (x = .header ↔ y = .header) := by
    intro x y h
    cases x <;> cases y <;> simp [Vertical.Place.follows] at h ⊢
  rcases h.compatible with ⟨_,p,_⟩ | ⟨_,p,_⟩
  · exact both _ _ p
  · exact (both _ _ p).symm

private theorem packed_side (pd : Frame M d) (pq : Frame M q)
    (hu : Begins u) (hv : Begins v) (f : Facing M d q)
    (read : ∀ j, j < d.width → j < q.width →
      ReadingAt i s (post M d u j) (post M q v j)) : Packed M d := by
  have covered : ∀ j, j < d.width → (d.atPos j).role = true → j < q.width := by
    intro j h r
    by_cases e : q.width ≤ d.width
    · have diff := pd.width pq f e
      have last : j+1 ≠ d.width := by
        intro eq
        rw [pd.last_role eq] at r
        contradiction
      omega
    · omega
  have header : ∀ j, j < d.width → ((d.atPos j).shape = .header ↔ j = 0) := by
    intro j hj
    cases r : (d.atPos j).role with
    | false => exact pd.head j hj r
    | true =>
      have l := covered j hj r
      have a := f j hj l
      rw [head_match a]
      apply pq.head j l
      rcases a with ⟨_,b,_⟩|⟨_,b,_⟩
      · exact b
      · exact (Bool.false_ne_true (b.symm.trans r)).elim
  refine ⟨pd.pos,pd.legal,header,pd.last,pd.flip,pd.packet,?_⟩
  intro j hj r
  have next : (d.atPos (j+1)).role = true := by rw [pd.flip _ hj,r]; rfl
  have vj := covered _ hj next
  have t : (q.atPos j).role = true := by
    rcases f j (by omega) (by omega) with ⟨a,_,_⟩|⟨a,_,_⟩
    · exact (Bool.false_ne_true (r.symm.trans a)).elim
    · exact a
  have shade_eq := (advance_seam pd pq hj vj r t hu hv (read j (by omega) (by omega))).1
  have cell : (d.atPos (j+1)).datum.pos ≠ .header := by
    rw [ne_eq,is_head,header _ hj]
    omega
  simpa only [shade,Token.A,ite_eq_right cell,Token.datum_kind] using shade_eq.symm

theorem cross (pd : Frame M d) (pq : Frame M q) (hd : D d) (hq : Q q)
    (hu : Begins u) (hv : Begins v)
    (h : ReadingAt i s (plain (preB (k m n-1)) ++ enter M d u) (remA M q v 0)) :
    Packed M d ∧ Packed M q ∧ Facing M d q ∧
      ReadingAt i s (post M d u (min d.width q.width - 1))
        (post M q v (min d.width q.width - 1)) := by
  have r : ReadingAt i s (gate M d u 0) (gate M q v 0) := by
    have d₀ : (d.atPos 0).role = false := hd
    have q₀ : (q.atPos 0).role = true := hq
    have nd : 0+1 ≠ d.width := by have := pd.roles.1; omega
    rw [gate,gate,ite_eq_right (show (d.atPos 0).role ≠ true by simp [d₀]),ite_eq_left q₀]
    rw [enter,pd.skip_header d₀] at h
    simpa only [sideB,post,postB,d₀,Bool.false_eq_true,ite_false,ite_eq_right nd] using h
  have f : Facing M d q := fun _ a b => (after pd pq hd hq hu hv r a b).1
  have rr : ∀ j, j < d.width → j < q.width → ReadingAt i s (post M d u j) (post M q v j) :=
    fun _ a b => (after pd pq hd hq hu hv r a b).2
  have := pd.pos
  have := pq.pos
  exact ⟨packed_side pd pq hu hv f rr,
    packed_side (s := !s) pq pd hv hu f.symm (fun j a b => (rr j b a).swap),
    f,rr _ (by omega) (by omega)⟩

end G3.Encoding.Frame

