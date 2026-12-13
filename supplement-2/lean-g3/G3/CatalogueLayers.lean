import G3.MachineShape
import G3.SeamsLaunch

/- Prefixing a launch catalogue with each actual unsigned token fragment.
All grants are inspected. A later marker may truncate the last fragment. -/
namespace G3.Encoding
open Reading (run preA preB bar P N)
open Vertical (Label slotsA slotsB)
open Seams (Catalogue Barrier GrantAt startsN)
open Certificate (lock length_lock)

variable {m n d j : Nat} {ss y z x : Reading.Word}

theorem cat_tail (hd : 6010 ≤ d) (h : Catalogue d ss y x) (c : Bool) :
    Catalogue d ss y (Seams.tail d c x) := by
  cases c with
  | true => exact .short (.neg (by omega) _) h
  | false =>
    have a := Barrier.before_neg (k := d)
      (x := [P] ++ lock 3 ++ run (d-2) P) (n := 2*d) (by
        simp only [List.length_append,List.length_cons,List.length_nil,length_lock,List.length_replicate]
        omega) (by omega)
    have b := Barrier.short (k := d) (x := run (d-1) P) (by rw [List.length_replicate]; omega)
    have c := Catalogue.short (Barrier.neg (by omega : 0 < d) (3*d)) (.short b (.short a h))
    simpa only [Seams.tail,Bool.false_eq_true,ite_false,Seams.sepA,preA,Reading.lead,
      List.append_assoc,List.cons_append,List.nil_append] using c

theorem cat_deco (hd : 6010 ≤ d) (h : Catalogue d ss y x) (c : Bool) :
    Catalogue d ss y (Seams.decorated d c x) := by
  cases c with
  | false => exact h
  | true =>
    have a := Barrier.before_neg (k := d)
      (x := [P] ++ lock 3 ++ run (d-2) P) (n := 3*d) (by
        simp only [List.length_append,List.length_cons,List.length_nil,length_lock,List.length_replicate]
        omega) (by omega)
    have b := Barrier.short (k := d) (x := run (d-1) P) (by rw [List.length_replicate]; omega)
    simpa only [Seams.decorated,ite_true,Seams.sepA,preA,Reading.lead,
      List.append_assoc,List.cons_append,List.nil_append,Bool.false_eq_true,ite_false]
      using Catalogue.short b (.short a h)

theorem cat_outA (a : Label m n) (h : Catalogue (k m n) ss y x) :
    Catalogue (k m n) ss y (Seams.outA (k m n) a.datum.marked.isSome (slotsA a) x) := by
  have hk := k_ge m n
  let sig := if a.datum.marked.isSome then [P] else []
  have l : sig.length ≤ 1 := by unfold sig; split <;> decide
  have len := lengthA a
  rw [List.length_append] at len
  have size := k_eq m n
  have b := Barrier.short (k := k m n) (x := run (k m n-1) P)
    (by rw [List.length_replicate]; omega)
  have t := Barrier.before_neg (k := k m n)
    (x := [P] ++ sig ++ lock 1 ++ Reading.slots (lock 2) (slotsA a)) (n := k m n-2)
    (by simp only [List.length_append,List.length_cons,List.length_nil]; omega) (by omega)
  simpa only [Seams.outA,preA,Reading.lead,sig,List.append_assoc,List.cons_append,List.nil_append]
    using Catalogue.short b (.short t h)

private theorem cat_lead (hk : 6010 ≤ d) (h : Catalogue d ss y x) :
    Catalogue d ss y (preB (d-1) ++ x) := by
  have a := Barrier.short (k := d) (x := [P]) (by simp; omega)
  exact .short ((Barrier.neg (by omega) (d-1)).append a) h

private theorem cat_drop_negative (hk : 6010 ≤ d)
    (h : Catalogue d ss y (N :: x)) : Catalogue d ss y x := by
  generalize eq : N :: x = w at h
  induction h with
  | final small =>
    rw [← eq,List.length_cons] at small
    exact .final (by omega)
  | @short a b ha _ ih =>
    cases a with
    | nil => exact ih eq
    | cons s a =>
      obtain ⟨_,e⟩ := List.cons.inj eq
      rw [e]
      apply Catalogue.short _ (by assumption)
      intro p q u v eq demand hit
      exact ha (p := s::p) (q := q) (by rw [eq]; rfl) demand hit
  | long _ _ _ =>
    rw [Seams.grant,Reading.run,show 3*d = (3*d-1)+1 by omega, List.replicate_succ] at eq
    simp [N,P] at eq

theorem cat_grant (b : Label m n) (h : Catalogue (k m n) ss y x)
    (neg : startsN x)
    (whereAt : GrantAt (k m n) ss y (Seams.outB (k m n) (slotsB b) x)) :
    Catalogue (k m n) ss y (Seams.grant (k m n) (Seams.outB (k m n) (slotsB b) x)) := by
  have hk := k_ge m n
  obtain ⟨u,rfl⟩ := neg
  have sub : Catalogue (k m n) ss y u := by
    exact cat_drop_negative hk h
  have len := lengthB b
  have sz := k_eq m n
  have t := Barrier.short (k := k m n)
    (x := Seams.body (slotsB b) ++ run (k m n-2) P)
    (by rw [List.length_append,List.length_replicate,len]; omega)
  apply Catalogue.long whereAt
  apply cat_lead hk
  simpa only [Seams.body,Seams.outB,List.append_assoc,List.cons_append,List.nil_append]
    using Catalogue.short t sub


theorem cat_grants (hk : 6010 ≤ d) (h : Catalogue d ss y (Seams.grant d x)) :
    Catalogue d ss y (Seams.grants d x) := by
  have g : Barrier d (bar (lock 3) ++ run (d-2) N) :=
    .before_neg (by rw [Reading.bar_length,length_lock]; omega) (by omega)
  apply Catalogue.long (.separator _)
  apply cat_lead hk
  simpa only [List.append_assoc] using Catalogue.short g h

theorem cat_dend (hk : 6010 ≤ d) (hj : j < d)
    (h : Catalogue d ss y x) :
    Catalogue d ss y ((Seams.uCore d ++ Seams.dFront d j) ++ (run (2*d) N ++ x)) := by
  have first : Barrier d (run j P ++ [N]) :=
    .short (by rw [List.length_replicate]; omega)
  have last : Barrier d (run (d-2) P ++ run (2*d) N) :=
    .before_neg (by rw [List.length_replicate]; omega) (by omega)
  have mid : Barrier d (run (d-1) P ++ [N]) :=
    .short (by rw [List.length_replicate]; omega)
  have lockPart : Barrier d (([P] ++ lock 3 ++ run (d-2) P) ++ run 20 N) :=
    .before_neg (by simp only [List.length_append,List.length_cons,List.length_nil,
      List.length_replicate,length_lock]; omega) (by decide)
  have core := (Barrier.neg (k := d) (by omega) 20).append
    (mid.append (lockPart.append mid))
  simpa only [Seams.uCore,Seams.dFront,preA,Reading.lead,Bool.false_eq_true,
    ite_false,List.append_assoc,List.cons_append,List.nil_append] using
      Catalogue.short (core.append (first.append last)) h

theorem cat_qend (hk : 6010 ≤ d) (hj : j < d)
    (h : Catalogue d ss y x) :
    Catalogue d ss y (Seams.uCore d ++ (Seams.qFront d j ++ x)) := by
  have last : Barrier d ((run j P ++ [P]) ++ run (d-2) N) :=
    .before_neg (by simp only [List.length_append,List.length_replicate,List.length_cons,
      List.length_nil]; omega) (by omega)
  have mid : Barrier d (run (d-1) P ++ [N]) :=
    .short (by rw [List.length_replicate]; omega)
  have lockPart : Barrier d (([P] ++ lock 3 ++ run (d-2) P) ++ run 20 N) :=
    .before_neg (by simp only [List.length_append,List.length_cons,List.length_nil,
      List.length_replicate,length_lock]; omega) (by decide)
  have core := (Barrier.neg (k := d) (by omega) 20).append
    (mid.append (lockPart.append mid))
  simpa only [Seams.uCore,Seams.qFront,preA,Reading.lead,Bool.false_eq_true,
    ite_false,List.append_assoc,List.cons_append,List.nil_append] using
      Catalogue.short (core.append last) h

theorem cat_stop (hk : 6010 ≤ d) : Catalogue d ss y (Seams.grant d []) :=
  .long .stop (cat_lead hk (.final (by simp; omega)))

end G3.Encoding

