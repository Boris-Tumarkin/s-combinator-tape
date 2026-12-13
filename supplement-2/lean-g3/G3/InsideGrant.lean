import G3.MachineShape
import G3.SeamsPiece

/-! Locations of the full grants within one specific signed packet. -/
namespace G3.Encoding
open Supply Packets Lineage
open Reading (run P N bar)
open Vertical (Label slotsB color)
open PacketRows (Packet)
open Orbit (Machine)

variable {m n j d t : Nat} {Q : Word → Prop} {x y z : Word}

/-- Scan for the whole positive part of the grant. The predicate
describes its residual spelling, including the negative prelude. -/
private def Scan (d : Nat) (Q : Word → Prop) (w : Word) : Prop :=
  ∀ u v, w = u ++ padded d v → Q v

private theorem Scan.suffix (h : Scan d Q (x ++ y)) : Scan d Q y :=
  fun u v e => h (x ++ u) v (by rw [e,List.append_assoc])

private theorem Scan.split (h : Scan d Q x) (pos : 0 < d) (len : y.length ≤ d)
    (hit : y.length = d → Q (.minus :: x)) :
    Scan d Q (y ++ .minus :: x) := by
  intro u v eq
  rcases List.append_eq_append_iff.mp eq with ⟨a,_,e⟩ | ⟨a,ey,e⟩
  · cases a with
    | nil => cases d with
      | zero => omega
      | succ d => cases e
    | cons s a => exact h a v (List.cons.inj e).2
  · rw [ey,List.length_append] at len
    unfold padded at e
    rcases List.append_eq_append_iff.mp e with ⟨b,ea,ev⟩ | ⟨b,ep,ex⟩
    · rw [ea,List.length_append,List.length_replicate] at len
      have := List.length_eq_zero_iff.mp (show b.length = 0 by omega)
      subst b
      subst v
      exact hit (by rw [ey,ea,List.length_append,List.length_append,List.length_replicate]; omega)
    · cases b with
      | nil =>
        rw [List.append_nil] at ep
        rw [← ep,List.length_replicate] at len
        rw [List.nil_append] at ex
        rw [← ex]
        exact hit (by rw [ey,← ep,List.length_append,List.length_replicate]; omega)
      | cons s b =>
        have hs := (List.cons.inj ex).1
        subst s
        have no : Sign.minus ∈ List.replicate d (Sign.plus none) := by rw [ep]; simp
        simp at no

private theorem Scan.short (h : Scan d Q x) (size : y.length < d) :
    Scan d Q (y ++ .minus :: x) :=
  h.split (by omega) (by omega) (by intro e; omega)

private theorem Scan.negs (h : Scan d Q x) (pos : 0 < d) (j : Nat) :
    Scan d Q (plain (run j N) ++ x) := by
  induction j with
  | zero => exact h
  | succ j ih => exact ih.short (y := []) pos

private theorem Scan.before (h : Scan d Q x) (size : y.length < d) (hj : 0 < j) :
    Scan d Q (y ++ (plain (run j N) ++ x)) := by
  cases j with
  | zero => omega
  | succ j => exact (h.negs (by omega) j).short size

private theorem Scan.empty (pos : 0 < d) : Scan d Q [] := by
  intro u v e
  have l := congrArg List.length e
  simp [padded] at l
  omega

private def Negative (x : Word) := ∃ t, x = Sign.minus :: t

private theorem Scan.pre (h : Scan d Q x) (neg : Negative x) (size : y.length < d) :
    Scan d Q (y ++ x) := by
  obtain ⟨t,rfl⟩ := neg
  have post : Scan d Q t := Scan.suffix (x := [.minus]) h
  exact post.short size

private theorem Scan.give (h : Scan (3*d) Q x) (hk : 6010 ≤ d)
    (hit : Q (plain (Reading.preB (d-1)) ++ x)) :
    Scan (3*d) Q (grant d x) := by
  have tail : Scan (3*d) Q (.plus none :: .minus :: x) :=
    h.short (y := [.plus none]) (by simp; omega)
  have base := tail.negs (by omega) (d-2)
  have ok : Q (.minus :: (plain (run (d-2) N) ++ (.plus none :: .minus :: x))) := by
    rw [show d-1 = (d-2)+1 by omega,Reading.preB,plain_app,List.append_assoc] at hit
    exact hit
  have whole := base.split (y := plain (run (3*d) P)) (by omega)
    (by rw [plain_length,List.length_replicate]; omega) (fun _ => ok)
  rw [grant,Seams.grant,List.append_nil,plain_app,List.append_assoc,Reading.preB,
    plain_app,List.append_assoc,show d-1 = (d-2)+1 by omega]
  exact whole

private theorem Scan.out (h : Scan (3*k m n) Q x) (neg : Negative x)
    (b : Label m n) : Scan (3*k m n) Q (outB (k m n) b x) := by
  apply h.pre neg
  have size := lengthB b
  rw [Seams.body,List.length_append] at size
  simp only [plain_length,Seams.outB,List.length_append,List.length_nil,List.length_replicate]
  have := k_eq m n
  omega

private theorem Scan.both (h : Scan (3*k m n) Q x) (neg : Negative x)
    (b : Label m n) (hit : ∀ c, Q (piece c b ++ x)) :
    Scan (3*k m n) Q (grants (k m n) (outB (k m n) b x)) := by
  have hk := k_ge m n
  let d := k m n
  have sec := (h.out neg b).give hk (by
    simpa only [piece,Seams.suffix,Bool.false_eq_true,ite_false,plain_app,List.append_assoc,
      outB] using hit false)
  have mid := sec.before (y := plain (bar (Certificate.lock 3))) (j := d-2)
    (by rw [plain_length,Reading.bar_length,Certificate.length_lock]; omega)
    (by unfold d; omega)
  have first := mid.give hk (by
    simpa only [piece,Seams.suffix,ite_true,Seams.sepB,grant,Seams.grant,List.append_nil,
      plain_app,List.append_assoc,outB,d] using hit true)
  simpa only [grants,grant,Seams.grants,Seams.sepB,Seams.grant,plain_app,List.append_assoc,
    List.append_nil,d] using first

private theorem Scan.out_a (h : Scan (3*k m n) Q x) (a : Label m n) :
    Scan (3*k m n) Q (outA (k m n) a x) := by
  have stampLen : (stamp a).length ≤ 1 := by
    unfold stamp mark
    cases a.datum.marked <;> simp
  let pre := plain (Reading.preA (k m n-1) false) ++ stamp a ++
    plain (Certificate.lock 1 ++ Reading.slots (Certificate.lock 2) (Vertical.slotsA a))
  have l : pre.length < 3*k m n := by
    simp only [pre,List.length_append,plain_length,Reading.preA,Reading.lead,List.length_replicate,
      Bool.false_eq_true,ite_false,List.length_cons,List.length_nil]
    have := lengthA a
    rw [List.length_append] at this
    have := k_eq m n
    omega
  have g := h.before l (j := k m n-2) (by have := k_ge m n; omega)
  simpa only [outA,pre,plain_app,List.append_assoc] using g

private theorem Scan.separator (h : Scan (3*d) Q x) (hk : 6010 ≤ d) (neg : Negative x) :
    Scan (3*d) Q (plain (Seams.sepA d []) ++ x) := by
  apply h.pre neg
  simp only [plain_length,Seams.sepA,Reading.preA,Reading.lead,List.length_append,
    List.length_replicate,List.length_cons,List.length_nil,Certificate.length_lock,
    Bool.false_eq_true,ite_false]
  omega

private theorem Scan.decorated (h : Scan (3*d) Q x) (hk : 6010 ≤ d) (c : Bool) :
    Scan (3*d) Q (G3.Encoding.decorated d c x) := by
  cases c with
  | false => exact h
  | true =>
    have neg : Negative (plain (run (3*d) N) ++ x) := by
      rw [show 3*d = 3*d-1+1 by omega]
      exact ⟨_,rfl⟩
    have t := (h.negs (by omega) (3*d)).separator hk neg
    simpa only [G3.Encoding.decorated,Seams.decorated,ite_true,Seams.sepA,plain_app,
      List.append_assoc,List.append_nil] using t

private theorem neg_run (hj : 0 < j) (x : Word) :
    Negative (plain (run j N) ++ x) := by
  cases j with
  | zero => omega
  | succ j => exact ⟨_,rfl⟩

private theorem tail_ok (hk : 6010 ≤ d) (c : Bool) :
    Scan (3*d) Q (tail d c []) ∧ Negative (tail d c []) := by
  have a := (Scan.empty (d := 3*d) (Q := Q) (by omega)).negs (by omega) (2*d)
  have b := neg_run (j := 2*d) (by omega : 0 < 2*d) []
  cases c with
  | true => simpa [tail,Seams.tail] using And.intro a b
  | false =>
    have t := (a.separator hk b).negs (by omega) (3*d)
    have r := neg_run (j := 3*d) (by omega)
      (plain (Seams.sepA d []) ++ (plain (run (2*d) N) ++ []))
    simpa only [tail,Seams.tail,Bool.false_eq_true,ite_false,Seams.sepA,plain_app,
      List.append_assoc,List.append_nil] using And.intro t r

private theorem Scan.core (h : Scan (3*d) Q x) (hk : 6010 ≤ d) :
    Scan (3*d) Q (G3.Encoding.core d ++ x) ∧ Negative (G3.Encoding.core d ++ x) := by
  have last := h.short (y := plain (run (d-1) P))
    (by rw [plain_length,List.length_replicate]; omega)
  have sep := (last.negs (by omega) 20).separator hk (neg_run (by decide) _)
  constructor
  · simpa only [G3.Encoding.core,Seams.uCore,Seams.sepA,plain_app,List.append_assoc,
      List.append_nil,show plain [N] = [Sign.minus] by rfl,List.cons_append,
      List.nil_append] using sep.negs (by omega) 20
  · simp only [G3.Encoding.core,Seams.uCore,plain_app,List.append_assoc]
    exact neg_run (by decide) _

private theorem Scan.qend (h : Scan (3*k m n) Q x) :
    Scan (3*k m n) Q (qEnd m n ++ x) ∧ Negative (qEnd m n ++ x) := by
  have hk := k_ge m n
  have hr := r_lt m n
  have g := h.before (y := plain (run (r m n) P ++ [P])) (j := k m n-2)
    (by rw [plain_length,List.length_append,List.length_replicate]; simp; omega) (by omega)
  simpa only [qEnd,qFront,Seams.qFront,plain_app,List.append_assoc] using g.core hk

private theorem dend_ok (m n : Nat) :
    Scan (3*k m n) Q (dEnd m n) ∧ Negative (dEnd m n) := by
  have hk := k_ge m n
  have hr := r_lt m n
  have h := Scan.empty (d := 3*k m n) (Q := Q) (by omega)
  have g := h.before (y := plain (run (k m n-2) P)) (j := 2*k m n)
    (by rw [plain_length,List.length_replicate]; omega) (by omega)
  have h' := g.short (y := plain (run (r m n) P))
    (by rw [plain_length,List.length_replicate]; omega)
  simpa only [dEnd,dFront,Seams.dFront,front,plain_app,List.append_assoc,plain_neg,
    show plain [N] = [Sign.minus] by rfl,List.cons_append,List.nil_append,
    show plain (N :: run (k m n-2) P) = Sign.minus :: plain (run (k m n-2) P) by rfl]
    using h'.core hk

private theorem finish_ok (M : Machine m n) (p : Packet m n) :
    Scan (3*k m n) (InsideGrant M p) (finish M p) ∧ Negative (finish M p) := by
  have hk := k_ge m n
  unfold finish
  split
  · cases opt : p.2.2 with
    | none => exact dend_ok m n
    | some t =>
      obtain ⟨tailScan,neg⟩ := tail_ok (Q := InsideGrant M p) hk (color t.kind)
      have body := tailScan.out neg (t.B M)
      have head : Scan (3*k m n) (InsideGrant M p) (header (t.B M)) := by
        unfold header
        rw [show (t.B M).datum.kind = t.kind from PacketRows.Token.datum_kind _]
        refine body.give hk ?_
        refine .inr ⟨t,opt,?_⟩
        simp only [piece,Seams.suffix,Bool.false_eq_true,ite_false,plain_app,outB,
          List.append_assoc]
      exact head.qend
  · exact tail_ok hk _

private theorem packet_scan (M : Machine m n) (p : Packet m n) :
    Scan (3*k m n) (InsideGrant M p) (packet M p) := by
  obtain ⟨h,neg⟩ := finish_ok M p
  have cells := h.both neg (p.2.1.B M) (fun c => .inl ⟨c,rfl⟩)
  exact (cells.out_a p.1.A).decorated (k_ge m n) _

theorem grant_local {M : Machine m n} {p : Packet m n} {u w : Word}
    (eq : packet M p = u ++ padded (3*k m n) (front (k m n - 1) w)) :
    InsideGrant M p (front (k m n - 1) w) := packet_scan M p u _ eq

/-- No legality or later reading hypotheses. The grant is in the B
cell or in the optional extra header of this very packet. -/
theorem grant_inside {M : Machine m n} {p : Packet m n} {u w : Word}
    (eq : front (k m n) (packet M p) = u ++ padded (3*k m n) (front (k m n - 1) w)) :
    InsideGrant M p (front (k m n - 1) w) := by
  have t := (packet_scan M p).negs (by have := k_ge m n; omega) (k m n)
  rw [plain_neg] at t
  exact t u _ eq

end G3.Encoding
