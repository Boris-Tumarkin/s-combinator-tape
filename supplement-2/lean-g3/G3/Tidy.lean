import G3.Encoding

/- The signed packet grammar. Every long positive payment appears in
one grant constructor, with its exact continuation, including marks. -/
namespace G3.Encoding
open Supply Lineage Packets
open Reading (bar slots run P N)
open Certificate (lock lock_spec)
open Vertical (Label slotsA slotsB)

variable {k i n m j : Nat} {x y w : Word}

inductive Tidy (k i : Nat) : Word → Prop
  | nil : Tidy k i []
  | piece {u v : Word} : u.length < 2*k → Tidy k i v → Tidy k i (u ++ .minus :: v)
  | long {v : Word} : BFront i v → Sign.plus none ∈ v → Tidy k i v →
      Tidy k i (padded (3*k) (front (k-1) v))

theorem Tidy.pattern {p : Packets.Program} {B : Word → Prop}
    (h : Tidy p.k i w)
    (cover : ∀ (v : Word), BFront i v → Sign.plus none ∈ v →
      (∃ s, w = s ++ padded 2 (front p.ell v)) → B v) :
    p.Pattern B w := by
  induction h with
  | nil => exact .nil
  | @piece u v small _ ih =>
    refine .short small (ih ?_)
    rintro t a b ⟨s,e⟩
    exact cover t a b ⟨u ++ .minus :: s, by simp [e]⟩
  | @long v shield pos _ ih =>
    have le : 2 ≤ 3 * p.k := by unfold Program.k; omega
    have pre : p.k-1 = p.ell := rfl
    rw [pre]
    refine .grant (by unfold Program.a; omega) (cover v shield pos ?_) (ih ?_)
    · refine ⟨List.replicate (3*p.k-2) (.plus none),?_⟩
      rw [pre,padded,padded,← List.append_assoc,List.replicate_append_replicate,
        Nat.sub_add_cancel le]
    · rintro t a b ⟨s,e⟩
      exact cover t a b ⟨padded (3*p.k) (front (p.k-1) s),by simp [e,padded,front]⟩

theorem plain_app (a b : Reading.Word) : plain (a ++ b) = plain a ++ plain b :=
  List.map_append

theorem plain_length (a : Reading.Word) : (plain a).length = a.length := List.length_map _

theorem plain_neg (n : Nat) : plain (run n N) = List.replicate n Sign.minus :=
  List.map_replicate

theorem plain_pos (n : Nat) : plain (run n P) = List.replicate n (Sign.plus none) :=
  List.map_replicate

theorem plain_pn : plain [P,N] = [Sign.plus none,Sign.minus] := rfl

theorem plain_lead : plain (Reading.lead false) = [Sign.minus,Sign.plus none] := rfl

theorem Tidy.negs (hk : 6010 ≤ k) (n : Nat) (h : Tidy k i x) :
    Tidy k i (plain (run n N) ++ x) := by
  induction n with
  | zero => exact h
  | succ n ih => exact .piece (u := []) (by simp; omega) ih

theorem Tidy.before (hk : 6010 ≤ k) (h : Tidy k i x) (size : y.length < 2*k)
    (hn : 0 < n) : Tidy k i (y ++ (plain (run n N) ++ x)) := by
  cases n with
  | zero => omega
  | succ n => exact .piece size (h.negs hk n)

def Fence (k i : Nat) (x : Word) := ∃ t, x = .minus :: t ∧ Tidy k i t

theorem Fence.neg (hk : 6010 ≤ k) (hn : 0 < n) (h : Tidy k i x) :
    Fence k i (plain (run n N) ++ x) := by
  cases n with
  | zero => omega
  | succ n => exact ⟨_,rfl,h.negs hk n⟩

theorem Fence.before (h : Fence k i x) (size : y.length < 2*k) : Tidy k i (y ++ x) := by
  obtain ⟨t,rfl,h⟩ := h
  exact .piece size h

theorem Fence.tidy (hk : 6010 ≤ k) (h : Fence k i x) : Tidy k i x :=
  h.before (y := []) (by simp; omega)

theorem Tidy.pn (hk : 6010 ≤ k) (h : Tidy k i x) :
    Tidy k i (.plus none :: .minus :: x) :=
  .piece (u := [.plus none]) (by simp; omega) h

theorem Tidy.out_a (hk : 6010 ≤ k) (a : Label m n)
    (small : (lock 1 ++ slots (lock 2) (slotsA a)).length ≤ k)
    (h : Tidy k i x) : Tidy k i (outA k a x) := by
  have stampLen : (stamp a).length ≤ 1 := by
    unfold stamp mark
    cases a.datum.marked <;> simp
  have size : (Sign.plus none :: (stamp a ++ plain (lock 1 ++ slots (lock 2) (slotsA a)))).length
      < 2*k := by
    rw [List.length_cons,List.length_append,plain_length]
    omega
  have rest := h.before hk size (n := k-2) (by omega)
  have first : Tidy k i (plain (run (k-1) P) ++ .minus ::
      ((Sign.plus none :: (stamp a ++ plain (lock 1 ++ slots (lock 2) (slotsA a)))) ++
        (plain (run (k-2) N) ++ x))) :=
    .piece (by rw [plain_length,List.length_replicate]; omega) rest
  simpa only [outA,Reading.preA,plain_app,List.append_assoc,List.cons_append,List.nil_append,plain_lead] using first

private theorem unmarked_plain (i : Nat) (w : Reading.Word) :
    Sign.plus (some i) ∉ plain w := by
  rintro e
  obtain ⟨b,_,eq⟩ := List.mem_map.mp e
  cases b <;> cases eq

theorem Tidy.give (hk : 6010 ≤ k) (h : Tidy k i x) (shield : BFront i (.plus none :: .minus :: x)) :
    Tidy k i (grant k x) := by
  have p : Tidy k i (.plus none :: .minus :: x) := h.pn hk
  have b := Tidy.long shield (by simp) p
  simpa only [grant,Seams.grant,Reading.preB,List.append_nil,plain_app,plain_neg,plain_pos,
    padded,front,List.append_assoc,List.cons_append,List.nil_append,plain_pn] using b


theorem Tidy.give_lock (hk : 6010 ≤ k) (t : Nat)
    (h : Tidy k i (plain (bar (lock t)) ++ x)) :
    Tidy k i (grant k (plain (bar (lock t)) ++ x)) := by
  apply h.give hk
  apply BFront.lock
  · rw [bit_plain]
    exact (lock_spec t).complement
  · rw [plain,← List.map_take]
    exact unmarked_plain _ _

theorem Fence.out_b (hk : 6010 ≤ k) (b : Label m n)
    (small : (Seams.body (slotsB b)).length ≤ k)
    (f : Fence k i x) : Tidy k i (grant k (outB k b x)) := by
  have size : (plain (Seams.body (slotsB b)) ++ plain (run (k-2) P)).length < 2*k := by
    rw [List.length_append,plain_length,plain_length,List.length_replicate]
    omega
  have t := f.before size
  have eq : outB k b x =
      (plain (Seams.body (slotsB b)) ++ plain (run (k-2) P)) ++ x := by
    simp only [outB,Seams.body,Seams.outB,List.append_nil,plain_app,List.append_assoc]
  rw [eq]
  simp only [Seams.body,plain_app,List.append_assoc] at t ⊢
  exact t.give_lock hk _

theorem Tidy.both (hk : 6010 ≤ k) (g : Tidy k i (grant k x)) :
    Tidy k i (grants k x) := by
  have size : (plain (bar (lock 3))).length < 2*k := by
    rw [plain_length,Reading.bar_length,Certificate.length_lock]
    omega
  have t := (g.before hk size (n := k-2) (by omega)).give_lock hk 3
  simpa only [grants,grant,Seams.grants,Seams.sepB,Seams.grant,plain_app,List.append_assoc,
    List.append_nil] using t

/-- A separator on the A side consumes a following negative delimiter. -/
theorem Fence.separator (hk : 6010 ≤ k) (h : Fence k i x) :
    Tidy k i (plain (Seams.sepA k []) ++ x) := by
  have size : (Sign.plus none :: (plain (lock 3) ++ plain (run (k-2) P))).length < 2*k := by
    rw [List.length_cons,List.length_append,plain_length,plain_length,
      Certificate.length_lock,List.length_replicate]
    omega
  have rest := h.before size
  have first : Tidy k i (plain (run (k-1) P) ++ .minus ::
      ((Sign.plus none :: (plain (lock 3) ++ plain (run (k-2) P))) ++ x)) :=
    .piece (by rw [plain_length,List.length_replicate]; omega) rest
  simpa only [Seams.sepA,Reading.preA,plain_app,List.append_assoc,List.cons_append,
    List.nil_append,List.append_nil,plain_lead] using first

theorem Tidy.decoration (hk : 6010 ≤ k) (h : Tidy k i x) (c : Bool) :
    Tidy k i (decorated k c x) := by
  cases c with
  | false => exact h
  | true =>
    have t := (Fence.neg hk (n := 3*k) (by omega) h).separator hk
    simpa only [decorated,Seams.decorated,ite_true,Seams.sepA,plain_app,List.append_assoc,
      List.append_nil] using t

theorem Tidy.end_tail (hk : 6010 ≤ k) (h : Tidy k i x) (c : Bool) :
    Fence k i (tail k c x) := by
  cases c with
  | true => simpa [tail,Seams.tail] using Fence.neg hk (n := 2*k) (by omega) h
  | false =>
    have t := (Fence.neg hk (n := 2*k) (by omega) h).separator hk
    have t' := Fence.neg hk (n := 3*k) (by omega) t
    simpa only [tail,Seams.tail,Bool.false_eq_true,ite_false,Seams.sepA,plain_app,
      List.append_assoc,List.append_nil] using t'

theorem Tidy.core (hk : 6010 ≤ k) (h : Tidy k i x) :
    Fence k i (G3.Encoding.core k ++ x) := by
  have last : Tidy k i (plain (run (k-1) P) ++ .minus :: x) :=
    .piece (by rw [plain_length,List.length_replicate]; omega) h
  have t := (Fence.neg hk (n := 20) (by decide) last).separator hk
  have whole := Fence.neg hk (n := 20) (by decide) t
  simpa only [G3.Encoding.core,Seams.uCore,Seams.sepA,plain_app,List.append_assoc,
    List.append_nil,show plain [N] = [Sign.minus] by rfl,List.cons_append,
    List.nil_append] using whole

theorem Tidy.d (hk : 6010 ≤ k) (hj : j < k) (h : Tidy k i x) :
    Fence k i (G3.Encoding.core k ++ (dFront k j ++ front (2*k) x)) := by
  have tail := h.before hk (y := plain (run (k-2) P)) (n := 2*k)
    (by rw [plain_length,List.length_replicate]; omega) (by omega)
  have z : Tidy k i (plain (run j P) ++ .minus ::
      (plain (run (k-2) P) ++ (plain (run (2*k) N) ++ x))) :=
    .piece (by rw [plain_length,List.length_replicate]; omega) tail
  simpa only [dFront,Seams.dFront,plain_app,List.append_assoc,plain_neg,front,
    show plain [N] = [Sign.minus] by rfl,List.cons_append,List.nil_append,
    show plain (N :: run (k-2) P) = Sign.minus :: plain (run (k-2) P) by rfl] using z.core hk

theorem Tidy.q (hk : 6010 ≤ k) (hj : j < k) (h : Tidy k i x) :
    Fence k i ((G3.Encoding.core k ++ qFront k j) ++ x) := by
  have size : (plain (run j P ++ [P])).length < 2*k := by
    rw [plain_length,List.length_append,List.length_replicate]
    simp
    omega
  have z := h.before hk size (n := k-2) (by omega)
  simpa only [qFront,Seams.qFront,plain_app,List.append_assoc] using z.core hk
end G3.Encoding
