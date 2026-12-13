import G3.PrintBack

/-!
From an actual printed history to an accepted signed proposal. Neither
the read words nor their endpoints are postulated. The two prefixes are
cut out of a single literal launch, palette list and terminal.
-/
namespace G3.Encoding
open Supply PacketRows RowWord
open Packets (front)
open Orbit (Machine Config)
open Reading (Reads run P N preB preA)

variable {m n s i : Nat} {M : Machine m n} {x old new : Config m n}
    {z : Strip m n} {xs : List (Packet m n)}

private theorem head_mark (p : Packed M z) :
    mark (z.atPos 0).A = (z.atPos 0).head.mark := by
  suffices ∀ a : Token m n, a.shape = .header → mark a.A = a.head.mark from
    this _ ((p.head 0 p.pos).mpr rfl)
  rintro ⟨⟨k,q,c,v⟩,s,t,u,w,b,g⟩ rfl
  cases k <;> rfl

private theorem stamped (p : Packed M z) (tag : (z.atPos 0).head.mark = some i)
    (v : Word) :
    ∃ t, remA M z v 0 = plain (preA (k m n-1) false) ++ .plus (some i) :: t := by
  unfold remA outA stamp
  rw [head_mark p,tag]
  simp only [Option.toList,List.map_cons,List.map_nil,List.append_assoc,List.cons_append,
    List.nil_append]
  exact ⟨_,rfl⟩

def printedWord (M : Machine m n) (x : Config m n) (xs : List (Packet m n)) :=
  RowWord.begin M x ++ (blocks M xs ++ (front (k m n) (terminal m n) ++ [.minus]))

theorem accepted (h : Produced M x z xs) (tag : (z.atPos 0).head.mark = some i) :
    Accepts i (printedWord M x xs) := by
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
  have end_eq :
      printedWord M x (ys ++ items z none true) = prefixWord M x ys b ++ [.minus] := by
    rw [printedWord,blocks_append,List.append_assoc (blocks M ys),
      ← List.append_assoc (blocks M (items z none true)),terminal_row pz terminal,
      qstart pz _ hq,prefixWord,List.append_assoc,List.append_assoc]
    rfl
  obtain ⟨t,e⟩ := stamped pz tag (qx m n [])
  change b = a ++ Sign.plus (some i) :: t at e
  refine ⟨prefixWord M x ys a,prefixWord M x ys b,t ++ [.minus],?_,end_eq,read⟩
  rw [end_eq,e]
  simp only [prefixWord,front,List.append_assoc,List.cons_append]

def words (M : Machine m n) (xs : List (Packet m n)) : List Word :=
  xs.map (fun p => front (k m n) (packet M p))

theorem words_flatten (M : Machine m n) (xs : List (Packet m n)) :
    (words M xs).flatten = blocks M xs := by simp [words,blocks,List.flatMap_def]

theorem words_mem (h : Produced M x z xs) (i : Nat) :
    ∀ y ∈ words M xs, y ∈ (program M x i).config.ys := by
  intro y hy
  obtain ⟨p,t,rfl⟩ := List.mem_map.mp hy
  exact List.mem_map.mpr ⟨packet M p,List.mem_map.mpr ⟨p,h.mem p t,rfl⟩,rfl⟩

theorem proposal (h : Printed M x s i old new) :
    Proposal i (program M x i).config.ys (program M x i).launch (program M x i).endWord := by
  obtain ⟨z,xs,p,_,t,_⟩ := h
  refine ⟨words M xs,words_mem p i,?_⟩
  rw [words_flatten]
  exact accepted p t

theorem halt_proposal (h : ∃ t, (Orbit.run M.step x t).control.val = m) :
    let p := program M x 10
    Proposal 10 p.config.ys p.launch p.endWord := by
  obtain ⟨_,_,_,t⟩ := (printed_halt_iff M x).mpr h
  exact proposal t

open STape STape.Tm

theorem occurs (h : Printed M x s i old new) : ∃ t, IRed (seed M x) t ∧ Raw i t := by
  let p := program M x i
  have pos : 0 < p.d := Nat.succ_pos _
  exact proposal_occurs pos p.config.nonempty (proposal h)

theorem halt_occurs (h : ∃ t, (Orbit.run M.step x t).control.val = m) :
    ∃ t, IRed (seed M x) t ∧ Raw 10 t := by
  obtain ⟨_,_,_,t⟩ := (printed_halt_iff M x).mpr h
  exact occurs t

end G3.Encoding
