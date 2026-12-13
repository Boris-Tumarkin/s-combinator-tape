import G3.Compiler
import G3.Tidy

/-! The compiled signs, with their actual tags and saved suffixes, have
the word shape used by the all-branches verifier. -/

namespace G3.Encoding
open Supply Lineage Packets
open Vertical (Label slotsA slotsB color)
open Orbit (Machine Config)
open PacketRows (Packet)

variable {m n i : Nat} {w : Word}

private theorem ready_pair (a b : Label m n) (h : Fence (k m n) i w) :
    Tidy (k m n) i (pair a b w) := by
  have hk := k_ge m n
  have size : (Certificate.lock 1 ++ Reading.slots (Certificate.lock 2) (slotsA a)).length
      ≤ k m n := by rw [lengthA,k_eq]; omega
  exact ((h.out_b hk b (bodyB b).small).both hk |>.out_a hk a size).decoration hk _

private theorem ready_header (a : Label m n) (h : Tidy (k m n) i w) :
    Tidy (k m n) i (header a ++ w) := by
  have hk := k_ge m n
  have t := (h.end_tail hk (color a.datum.kind)).out_b hk a (bodyB a).small
  simpa only [header,grant,outB,tail,List.append_assoc,List.append_nil] using t

private theorem ready_finish (M : Machine m n) (p : Packet m n) (h : Tidy (k m n) i w) :
    Fence (k m n) i (finish M p ++ w) := by
  have hk := k_ge m n
  have hr := r_lt m n
  unfold finish
  split
  · cases p.2.2 with
    | none =>
      simpa only [dEnd,front,List.append_assoc,List.append_nil] using h.d hk hr
    | some t =>
      rw [List.append_assoc]
      exact (ready_header (t.B M) h).q hk hr
  · simpa only [tail,List.append_nil,List.append_assoc] using h.end_tail hk (color p.2.1.kind)

theorem ready_packet (M : Machine m n) (p : Packet m n) (h : Tidy (k m n) i w) :
    Tidy (k m n) i (packet M p ++ w) := by
  have t := ready_pair p.1.A (p.2.1.B M) (ready_finish M p h)
  simpa only [packet,pair,decorated,outA,grants,outB,List.append_assoc] using t

private theorem ready_opening (M : Machine m n) (x : Config m n) (h : Tidy (k m n) i w) :
    Tidy (k m n) i (opening M x ++ w) := by
  unfold opening
  generalize PacketRows.items (PacketRows.launch M x) none true = ps
  induction ps with
  | nil => exact h
  | cons p ps ih =>
    rw [List.flatMap_cons]
    simpa only [front,plain_neg,List.append_assoc] using
      (ready_packet M p ih).negs (k_ge m n) (k m n)

theorem ready_first (M : Machine m n) (x : Config m n) :
    Tidy (k m n) i (firstEnd M x ++ secondPart M x) := by
  have one : Tidy (k m n) i (secondPart M x) := by
    simpa only [secondPart,List.append_nil] using
      ready_header (PacketRows.firstD M x) (Tidy.nil (i := i))
  let q := PacketRows.launch M x
  have last := ready_pair (q.atPos (q.width-2)).A ((q.atPos (q.width-1)).B M)
    (one.q (k_ge m n) (r_lt m n))
  simpa only [firstEnd,q,pair,decorated,outA,grants,outB,qEnd,List.append_assoc] using last

theorem ready_launch (M : Machine m n) (x : Config m n) :
    Tidy (k m n) i (.minus :: rest M x) := by
  have near := ready_first (i := i) M x
  have middle := ready_opening M x (near.negs (k_ge m n) (k m n))
  rw [rest_eq]
  simpa only [firstPart,front,plain_neg,List.append_assoc] using
    middle.negs (k_ge m n) (2*k m n)

theorem ready_terminal (m n i : Nat) : Tidy (k m n) i (terminal m n ++ [.minus]) := by
  have hk := k_ge m n
  have last : Tidy (k m n) i [.minus] := .piece (u := []) (by simp; omega) .nil
  have dummy := last.give hk (BFront.dummy i)
  have ok := ready_pair (PacketRows.terminalA m n) (PacketRows.terminalB m n)
    (dummy.q hk (r_lt m n))
  simpa only [terminal,pair,decorated,outA,grants,outB,qEnd,grant,List.append_assoc,
    List.append_nil] using ok

private theorem tail_ending (c : Bool) (k : Nat) : Ending (2*k) (tail k c []) := by
  cases c with
  | true =>
    refine ⟨[],?_⟩
    simp only [tail,Seams.tail,ite_true,List.append_nil,plain_neg,List.nil_append]
  | false =>
    refine ⟨plain (Reading.run (3*k) Reading.N ++ Seams.sepA k []),?_⟩
    simp only [tail,Seams.tail,Bool.false_eq_true,ite_false,Seams.sepA,List.append_nil,
      plain_app,plain_neg,List.append_assoc]

private theorem header_ending (a : Label m n) : Ending (2*k m n) (header a) :=
  ((tail_ending (color a.datum.kind) (k m n)).prepend _).prepend _

theorem packet_ending (M : Machine m n) (p : Packet m n) :
    Ending (2*k m n) (packet M p) := by
  have endPart : Ending (2*k m n) (finish M p) := by
    unfold finish
    split
    · cases p.2.2 with
      | none =>
        refine ⟨core (k m n) ++ dFront (k m n) (r m n),?_⟩
        simp only [dEnd,front,List.append_nil]
      | some t => exact (header_ending (t.B M)).prepend _
    · exact tail_ending _ _
  unfold packet pair decorated outA grants outB
  exact (((endPart.prepend _).prepend _).prepend _).prepend _

theorem first_ending (M : Machine m n) (x : Config m n) :
    Ending (2*k m n) (firstEnd M x ++ secondPart M x) :=
  (header_ending (PacketRows.firstD M x)).prepend _

theorem launch_ending (M : Machine m n) (x : Config m n) :
    Ending (2*k m n) (.minus :: rest M x) := by
  rw [rest_eq]
  exact (header_ending (PacketRows.firstD M x)).prepend _

theorem wordShape (M : Machine m n) (x : Config m n) (i : Nat) :
    (program M x i).WordShape i := by
  constructor
  · simp only [program]
    exact big M x
  · refine ⟨?_,launch_ending M x⟩
    apply Tidy.pattern (p := program M x i) (ready_launch M x)
    rintro w shield pos ⟨u,e⟩
    exact ⟨shield,pos,u,.inl e⟩
  · intro w hw
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw
    have t : Tidy (k m n) i (packet M p) := by
      simpa only [List.append_nil] using ready_packet M p (Tidy.nil (i := i))
    refine ⟨?_,packet_ending M p⟩
    apply Tidy.pattern (p := program M x i) t
    rintro w shield pos ⟨u,e⟩
    exact ⟨shield,pos,u,.inr ⟨_,List.mem_map.mpr ⟨p,hp,rfl⟩,e⟩⟩
  · apply Tidy.pattern (p := program M x i) (ready_terminal m n i)
    rintro w shield pos ⟨u,e⟩
    exact ⟨shield,pos,u ++ List.replicate 2 (.plus none) ++
      List.replicate (program M x i).ell .minus, by simpa [padded,front,List.append_assoc] using e⟩
  · exact fun _ h => h
  · exact fun _ h => h

end G3.Encoding

