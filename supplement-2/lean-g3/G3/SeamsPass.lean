import G3.SeamsCross

/-! Transfer the actual signed residual across a physical row exit.
The same tag and the same choice of which path stops are retained. -/
namespace G3.Encoding.Frame
open Supply PacketRows
open RowWord
open Orbit (Machine)
open Vertical (slotsB Label)
open Reading (run P N preB)
open Packets (front)

variable {m n i : Nat} {M : Machine m n} {d q : Strip m n}
  {u v : Word} {s : Bool} {x : Reading.Word}

/-- The only two Q continuations, the terminal dummy and a complete
D header ending at a genuine next packet. -/
def Ready (m n : Nat) (v : Word) : Prop :=
  v = [.minus] ∨ ∃ (h : Label m n) (c : Bool) (w : Word), w ≠ [] ∧
    v = outB (k m n) h (tail (k m n) c (front (k m n) w))

theorem Ready.ne (h : Ready m n v) : v ≠ [] := by
  rcases h with rfl|⟨_,_,_,n,rfl⟩
  · simp
  · simp [outB,tail,front,n]

theorem Ready.cut (h : Ready m n v) (e : Cut i v x) : Seams.QEnd (k m n) x := by
  rcases h with rfl|⟨H,c,w,nw,rfl⟩
  · obtain ⟨a,b,f,stop,rfl⟩ := e
    cases a with
    | nil => exact .stop
    | cons a t =>
      obtain ⟨_,rfl⟩ := List.append_eq_nil_iff.mp (List.cons.inj f).2.symm
      rcases stop with h|⟨t,h⟩ <;> cases h
  · obtain ⟨z,hz,rfl⟩ := e.plain_left (by simp [tail,front,nw])
    obtain ⟨y,hy,rfl⟩ := hz.plain_left (by simp [front,nw])
    obtain ⟨u,hu,rfl⟩ := hy.front nw
    simpa only [Seams.outB,Seams.body,List.append_nil,List.append_assoc] using
      (show Seams.QEnd (k m n)
        (Seams.body (slotsB H) ++ (run (k m n-2) P ++
          (Seams.tail (k m n) c [] ++ (run (k m n) N ++ u)))) from by
        have r := Seams.QEnd.header (bodyB H) (.intended u) c
        cases c <;> simpa [Seams.tail,Seams.sepA] using r)

private theorem post_last_signed (p : Packed M d) (u : Word) :
    post M d u (d.width-1) = u := by
  have a : (d.atPos (d.width-1)).role = false := (RowWord.roles p).2.2
  simp only [post,a,Bool.false_eq_true,ite_false,postB,show d.width-1+1=d.width by
    have := p.pos; omega,ite_true]

private theorem post_pen_signed (p : Packed M d) (u : Word) :
    post M d u (d.width-2) =
      grants (k m n) (outB (k m n) ((RowWord.last d).B M) u) := by
  obtain ⟨w,r,_⟩ := RowWord.roles p
  unfold pen at r
  have e : d.width-2+1 = d.width-1 := by omega
  simp only [post,r,ite_true,e,postB,show d.width-1+1=d.width by omega,RowWord.last]

private theorem inner_part {a : Label m n}
    (h : Part i s (grants (k m n) (outB (k m n) a u)) x) (ne : u ≠ []) :
    ∃ y, Part i s u y ∧
      x = Seams.grants (k m n) (Seams.outB (k m n) (slotsB a) y) := by
  obtain ⟨_,g,rfl⟩ := h.plain_left (by simp [outB,ne])
  obtain ⟨_,l,rfl⟩ := g.takeB ne
  exact ⟨_,l,by simp [Seams.grants,Seams.sepB,Seams.grant]⟩

private theorem extra_bit (a : Label m n) (w : Reading.Word) :
    Seams.grants (k m n) (Seams.outB (k m n) (slotsB a) (Seams.uCore (k m n) ++ w)) =
    Seams.extra (k m n) (Seams.body (slotsB a)) ++ w := by
  simp only [Seams.grants,Seams.grant,Seams.sepB,Seams.outB,Seams.body,
    Seams.extra,Seams.middle,List.append_assoc]

private theorem dx_part (h : Part i s (dx m n u) x) (ne : u ≠ []) :
    ∃ y, Part i s u y ∧ x =
      (Seams.uCore (k m n) ++ Seams.dFront (k m n) (r m n)) ++
      (run (2*k m n) N ++ (run (k m n) N ++ y)) := by
  change Part _ _ (dEnd m n ++ front (k m n) u) _ at h
  have miss : Sign.plus (some i) ∉ dEnd m n := by
    simp only [dEnd,core,dFront,List.mem_append,plain_miss,false_or]
    simp [front]
  obtain ⟨_,g,rfl⟩ := h.pull (by simp [front,ne]) miss
  obtain ⟨_,l,rfl⟩ := g.pull ne (by simp)
  exact ⟨_,l,by simp [dEnd,front,run,N,bit]⟩

private theorem qx_part (h : Part i s (qx m n v) x) (ne : v ≠ []) :
    ∃ y, Part i s v y ∧ x = Seams.uCore (k m n) ++
      (Seams.qFront (k m n) (r m n) ++ Seams.grant (k m n) y) := by
  change Part _ _ (qEnd m n ++ grant (k m n) v) _ at h
  have miss : Sign.plus (some i) ∉ qEnd m n := by
    simp only [qEnd,core,qFront,List.mem_append,plain_miss,false_or,not_false_eq_true]
  obtain ⟨_,g,rfl⟩ := h.pull (by simp [grant,ne]) miss
  obtain ⟨_,l,rfl⟩ := g.plain_left ne
  exact ⟨_,l,by simp [qEnd,Seams.grant]⟩

theorem dx_begins (m n : Nat) (u : Word) : Begins (dx m n u) := by
  simp only [dx,dEnd,List.append_assoc]
  exact core_begins _

theorem qx_begins (m n : Nat) (v : Word) : Begins (qx m n v) := by
  simp only [qx,qEnd,List.append_assoc]
  exact core_begins _

theorem pass (pd : Frame M d) (pq : Frame M q) (hd : D d) (hq : Q q)
    (hu : u ≠ []) (hv : Ready m n v)
    (h : ReadingAt i s (plain (preB (k m n-1)) ++ enter M d (dx m n u))
      (remA M q (qx m n v) 0)) :
    Packed M d ∧ Packed M q ∧ Facing M d q ∧
      ReadingAt i s u (plain (preB (k m n-1)) ++ v) := by
  obtain ⟨a,b,f,r⟩ := pd.cross pq hd hq (dx_begins ..) (qx_begins ..) h
  refine ⟨a,b,f,?_⟩
  rcases Nat.le_total d.width q.width with w|w
  · have z := f.symm.width b a w
    rw [Nat.min_eq_left w,post_last_signed a,show d.width-1=q.width-2 by omega,
      post_pen_signed b] at r
    obtain ⟨_,_,rx,ry,read⟩ := r.unpack
    obtain ⟨_,px,rfl⟩ := dx_part rx hu
    obtain ⟨_,l,rfl⟩ := inner_part ry (qx_begins ..).ne
    obtain ⟨_,py,rfl⟩ := qx_part l hv.ne
    rw [extra_bit] at read
    exact ReadingAt.pack px (py.prepend _) (Seams.extension_force (k_ge m n) (r_lt m n)
      (bodyB _) (.intended _) (hv.cut py.cut) false true read).2
  · have z := f.width a b w
    rw [Nat.min_eq_right w,post_last_signed b,show q.width-1=d.width-2 by omega,
      post_pen_signed a] at r
    obtain ⟨_,_,rx,ry,read⟩ := r.unpack
    obtain ⟨_,l,rfl⟩ := inner_part rx (dx_begins ..).ne
    obtain ⟨_,px,rfl⟩ := dx_part l hu
    obtain ⟨_,py,rfl⟩ := qx_part ry hv.ne
    rw [List.append_assoc (Seams.uCore _),extra_bit,← List.append_assoc (Seams.extra _ _)] at read
    exact ReadingAt.pack px (py.prepend _) (Seams.extension_force (k_ge m n) (r_lt m n)
      (bodyB _) (.intended _) (hv.cut py.cut) true false read).2

end G3.Encoding.Frame

