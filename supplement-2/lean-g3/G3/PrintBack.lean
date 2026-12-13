import G3.RowExit

/-!
Rewind through the printed list while keeping both endpoints literal.
The two remainders u and v may differ. The list of packets before those
remainders is identical on both visits.
-/
namespace G3.Encoding.RowWord
open Supply PacketRows
open Packets (front)
open Orbit (Machine Config)
open Vertical (Label slotsA slotsB color)
open Reading (Reads run P N preB preA)
variable {m n : Nat} {M : Machine m n} {x : Config m n} {d q : Strip m n}
  {xs : List (Packet m n)} {u v : Word}

theorem qlaunch (M : Machine m n) (x : Config m n) : Q (launch M x) := by
  have t := token_role (Vertical.initial_fit M x).valid
    (Vertical.SlotHistory.single M (Vertical.SlotHistory.second M x))
    (show 0 < (Vertical.SlotHistory.first M x).row.width from (launch_packed M x).pos)
  exact t.trans (by change Vertical.roleA .I 0 = true; decide)

theorem D.next (h : D d) (a : Packed M d) (b : Packed M q) (c : Facing M d q) : Q q := by
  rcases c 0 a.pos b.pos with ⟨r,_⟩|⟨r,_⟩
  · unfold D at h
    rw [h] at r
    contradiction
  · exact r

theorem Q.next (h : Q q) (a : Packed M q) (b : Packed M d) (c : Facing M q d) : D d := by
  rcases c 0 a.pos b.pos with ⟨_,r,_⟩|⟨_,r,_⟩
  · exact r
  · unfold Q at h
    rw [h] at r
    contradiction

theorem drow (h : Written M x d xs) : D d := by
  induction h with
  | first p _ c _ _ => exact (qlaunch M x).next (launch_packed M x) p c
  | more w p c t r _ _ _ ih => exact (ih.next w.sound.packed p c).next p t r

def begin (M : Machine m n) (x : Config m n) := (program M x 10).launch

def prefixWord (M : Machine m n) (x : Config m n) (xs : List (Packet m n)) (u : Word) :=
  begin M x ++ (blocks M xs ++ front (k m n) u)

theorem count_bit (w : Word) : (w.map bit).count N = negatives w := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp_all [bit,negatives,N]

private theorem second (h : (d.atPos 0).B M = firstD M x) (y : Word) :
    secondPart M x ++ suffix M d 0 y = grant (k m n) (enter M d y) := by
  rw [secondPart,← h]
  simp only [header,enter,Token.B,Token.datum_kind,grant,outB,tail,
    List.append_nil,List.append_assoc]

private theorem first_prefix (p : Packed M d) (h : (d.atPos 0).B M = firstD M x)
    (y : Word) :
    prefixWord M x (items d none false) y =
      Lineage.padded (negatives (firstPart M x))
        (firstPart M x ++ grant (k m n) (enter M d (dx m n y))) := by
  rw [prefixWord,spell_d p]
  change Lineage.padded _ (Sign.minus :: rest M x) ++ _ = _
  have e : (program M x 10).m = negatives (firstPart M x) := by simp only [program]
  rw [e]
  rw [rest_eq,Lineage.padded,Lineage.padded,List.append_assoc,List.append_assoc,second h]

private theorem bit_padded (i : Nat) (y : Word) :
    (Lineage.padded i y).map bit = run i P ++ y.map bit := by
  simp [Lineage.padded,run,bit,P]

private theorem first_slow (M : Machine m n) (x : Config m n) (y : Word) :
    (firstPart M x ++ grant (k m n) y).map bit =
      run (3*k m n) N ++ (remA M (launch M x) (qx m n y) 0).map bit := by
  rw [first_row,front_append,suffix_append,qstart (launch_packed M x) _ (qlaunch M x),
      bit_front,bit_front,← List.append_assoc, Reading.Reads.run_add,
      show 2*k m n + k m n = 3*k m n by omega]
  rfl

private theorem first_rewind (p : Packed M d) (h : (d.atPos 0).B M = firstD M x)
    (c : Facing M (launch M x) d)
    (read : Reads (preB (k m n-1) ++ (enter M d (dx m n u)).map bit) (v.map bit)) :
    Reads ((prefixWord M x (items d none false) u).map bit)
          ((prefixWord M x (items d none false) v).map bit) := by
  have hd := (qlaunch M x).next (launch_packed M x) p c
  have r := pass p (launch_packed M x) hd (qlaunch M x) c.symm
    (enter_start p hd _) read.swap
  rw [first_prefix p h,first_prefix p h,bit_padded,bit_padded,first_slow,List.map_append,
    bit_grant,Seams.grant,← List.append_assoc (run _ P) ((firstPart M x).map bit)]
  apply Reading.Reads.append _ ((Reads.runs _).append r.swap)
  apply Seams.fund
  simp [run,P,N,List.count_replicate,count_bit]

theorem rewind (h : Written M x d xs) {u v : Word}
    (read : Reads (preB (k m n-1) ++ (enter M d (dx m n u)).map bit) (v.map bit)) :
    Reads ((prefixWord M x xs u).map bit) ((prefixWord M x xs v).map bit) := by
  induction h generalizing u v with
  | first p hd c _ _ => exact first_rewind p hd c read
  | @more d q e xs w pq c pe t _ _ _ ih =>
    have pd := w.sound.packed
    have hd := drow w
    have hq := hd.next pd pq c
    have he := hq.next pq pe t
    have one := pass pe pq he hq t.symm (enter_start pe he _) read.swap
    have two := pass pd pq hd hq c (enter_start pe he _) one.swap
    have eq (y : Word) :
        prefixWord M x (xs ++ items q (some (e.atPos 0)) false ++ items e none false) y =
        prefixWord M x xs (remA M q (qx m n (enter M e (dx m n y))) 0) := by
      rw [prefixWord,prefixWord,blocks_append,blocks_append,List.append_assoc,List.append_assoc,
        spell_both pq pe,qstart pq _ hq]
    rw [eq,eq]
    exact ih two

end G3.Encoding.RowWord
