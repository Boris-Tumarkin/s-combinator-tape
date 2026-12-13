import G3.TrackRows
import G3.Propose

/-! Preserve the index and the actual final strip when constructing a reading.
    Two visits to the same event tag can have different post-mark words. -/
namespace G3.Encoding
open Supply PacketRows RowWord
open Packets (front)
open Orbit (Machine Config)
open Reading (Reads preA preB)
variable {m n i : Nat} {M : Machine m n} {x : Config m n}
    {z : Strip m n} {xs : List (Packet m n)}

private theorem final_header (p : Packed M z) (tag : (z.atPos 0).head.mark = some i) :
    remA M z (qx m n [.minus]) 0 =
    plain (preA (k m n-1) false) ++ .plus (some i) :: postMark M z := by
  have mk : mark (z.atPos 0).A = some i := by
    rw [← tag]
    suffices ∀ a : Token m n, a.shape = .header → mark a.A = a.head.mark from
      this _ ((p.head 0 p.pos).mpr rfl)
    rintro ⟨⟨k,q,c,v⟩,s,t,u,w,b,g⟩ rfl
    cases k <;> rfl
  simp only [remA,outA,stamp,mk,postMark,Option.toList,List.map_cons,List.map_nil,
    List.append_assoc,List.cons_append,List.nil_append]

/-- A successful reading with the post-mark suffix of this particular
    printed history. The full spelling on both sides is identical. -/
theorem produced_read (h : Produced M x z xs) (tag : (z.atPos 0).head.mark = some i) :
    ∃ a b, printedWord M x xs = a ++ .plus (some i) :: postMark M z ∧
      printedWord M x xs = b ++ [.minus] ∧ Reads (a.map bit) (b.map bit) := by
  obtain ⟨pz,terminal,_,d,ys,w,c,rfl⟩ := h
  have pd := w.sound.packed
  have hd := drow w
  have hq := hd.next pd pz c
  let a := plain (preA (k m n-1) false)
  let b := remA M z (qx m n []) 0
  have stop : Reads (a.map bit) (preB (k m n-1) ++ ([] : Word).map bit) := by
    unfold a
    rw [bit_plain,List.map_nil,List.append_nil]
    exact (Reads.runs _).swap.append (Reads.leading false)
  have done := pass pd pz hd hq c (v := []) Seams.QEnd.stop stop
  have read := rewind w done
  have full :
      printedWord M x (ys ++ items z none true) =
      RowWord.begin M x ++ (blocks M ys ++ (suffix M z 0 (qx m n []) ++ [.minus])) := by
    rw [printedWord,blocks_append,List.append_assoc (blocks M ys),
      ← List.append_assoc (blocks M (items z none true)),terminal_row pz terminal]
    rfl
  refine ⟨prefixWord M x ys a,prefixWord M x ys b,?_,?_,read⟩
  · have endx : qx m n [] ++ [.minus] = qx m n [.minus] := by simp [qx,grant]
    rw [full,suffix_append,endx,qstart pz _ hq,final_header pz tag]
    simp only [prefixWord,a,front,List.append_assoc]
  · rw [full,qstart pz _ hq,prefixWord]
    simp only [b,front,List.append_assoc]

private theorem legal_words {P : Packets.Program} {ys : List Word}
    (mem : ∀ y ∈ ys, y ∈ P.config.ys) :
    P.Tail (ys.flatten ++ (P.endWord ++ [.minus])) := by
  induction ys with
  | nil => exact .last
  | cons a ys ih =>
    have tail := ih (fun p hp => mem p (List.mem_cons_of_mem _ hp))
    rw [List.flatten_cons,List.append_assoc]
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (mem a (by simp))
    exact .more hw tail

theorem produced_tail (h : Produced M x z xs) (i : Nat) :
    (program M x i).Tail (blocks M xs ++ (front (k m n) (terminal m n) ++ [.minus])) := by
  have e := legal_words (P := program M x i) (words_mem h i)
  rw [words_flatten] at e
  exact e

/-- The chosen time is retained even when the same instruction and top
    occur again. Both cursors use one concrete legal tail. -/
theorem time_witness (M : Machine m n) (x : Config m n) (t : Nat) :
    let old := Orbit.run M.step x t
    let i := Machine.tag old.control (M.top old)
    let P := program M x i
    ∃ v a b z, P.Tail v ∧
      P.launch ++ v = a ++ .plus (some i) :: postMark M z ∧
      P.launch ++ v = b ++ [.minus] ∧
      Reads (a.map bit) (b.map bit) ∧ Last M x z ∧
      (z.atPos 0).head.mark = some i ∧ (z.width - Vertical.width x - 4)/4 = t := by
  intro old i P
  have printed : Printed M x t i old (M.step old) := printed_iff.mpr ⟨rfl,rfl,rfl⟩
  obtain ⟨z,xs,h,time,tag,_⟩ := printed
  obtain ⟨a,b,ha,hb,r⟩ := produced_read h tag
  exact ⟨_,a,b,z,produced_tail h i,ha,hb,r,h.sound,tag,time⟩

end G3.Encoding
