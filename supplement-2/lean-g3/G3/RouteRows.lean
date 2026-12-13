import G3.Views
import G3.SeamsPass

namespace G3.Encoding.Parse
open RowWord Supply PacketRows
open Orbit (Machine Config)
open Reading (preB)
open Vertical (color)

variable {m n i : Nat} {s : Bool} {M : Machine m n} {x : Config m n}
  {xs ys : List (Packet m n)} {t : Token m n} {q : Strip m n} {w : Word}

def Drow (M : Machine m n) (t : Token m n) (xs : List (Packet m n)) :=
  (split M xs).strip (some t)
def Qrow (M : Machine m n) (xs : List (Packet m n)) := (split M xs).strip none

theorem ready (M : Machine m n) (t : Token m n) (xs : List (Packet m n)) :
    Frame.Ready m n (body M t xs) :=
  .inr ⟨_,_,_,q_ne M xs,by rw [body,stream_eq]⟩

/-- Compare an earlier Q with the D row immediately following it. The
    entire D row will be visited again. Its particular word and guesses
    are fixed before the next comparison. -/
theorem ahead (list : ValidList M xs) (ok : HeaderOK M (some t))
    (pq : Frame M q) (hq : Q q)
    (read : ReadingAt i s (dView M t xs) (remA M q (qx m n (body M t xs)) 0)) :
    Packed M (Drow M t xs) ∧ Packed M q ∧ Facing M q (Drow M t xs) ∧
    ReadingAt i (!s) (dView M t xs) (qView M (split M xs).rest) := by
  have vc := split_valid list
  have fd := Chunk.frame vc ok
  have hd := d_role (split M xs) ok
  have r := read
  rw [d_word list ok] at r
  obtain ⟨pd,p,cmp,_⟩ := Frame.cross fd pq hd hq (starts M _) (Frame.qx_begins _ _ _) r
  have e := (d_end_eq vc ok (cmp.solid pd p)).1
  rw [e] at r
  have pass := Frame.pass fd pq hd hq (q_ne _ _) (ready M t xs) r
  exact ⟨pd,p,cmp.symm,pass.2.2.2.swap⟩

def RowsToMark (M : Machine m n) (x : Config m n) (i : Nat) :=
  ∃ z, Last M x z ∧ (z.atPos 0).head.mark = some i

/-- A stage maintains exactly the physical suffix used on the two
    visits. The measure counts remaining variable packets. -/
theorem continue_rows {xs : List (Packet m n)} {t : Token m n} {s : Bool} (list : ValidList M xs) (ok : HeaderOK M (some t))
    (prefixRows : Through M x (Drow M t xs))
    (read : ReadingAt i s (dView M t xs) (qView M (split M xs).rest)) :
    RowsToMark M x i := by
  let d := split M xs
  let z := split M d.rest
  have vd : d.Valid M := split_valid list
  have vz : z.Valid M := split_valid vd.rest
  have fd := Chunk.frame vd ok
  have hd := d_role d ok
  have fq : Frame M (z.strip none) := Chunk.frame vz trivial
  have hq : Q (z.strip none) := (Chunk.base_frame vz).2
  have r := q_plain vd.rest read
  rw [d_word list ok] at r
  obtain ⟨pd,pz,cmp,_⟩ := Frame.cross fd fq hd hq (starts M _) (starts M _) r
  obtain ⟨de,p,ep⟩ := d_end_eq vd ok (cmp.solid pd pz)
  change ReadingAt i s (plain _ ++ enter M (d.strip (some t)) (d.ending M))
    (remA M (z.strip none) (z.ending M) 0) at r
  rw [de] at r
  have step : ∀ {v}, z.ending M = qx m n v → Frame.Ready m n v →
      ReadingAt i s (qView M d.rest) (plain (preB (k m n-1)) ++ v) := by
    intro v e hv
    rw [e] at r
    exact (Frame.pass fd fq hd hq (q_ne _ _) hv r).2.2.2
  rcases q_end_eq vz (cmp.symm.solid pz pd) with
      ⟨e,term⟩ | ⟨a,e,oa,adv⟩
  · have finalRead := step e (.inl rfl)
    rw [q_word vd.rest] at finalRead
    exact ⟨z.strip none,⟨pz,term,_,prefixRows,cmp⟩,
      finish_mark pz (starts M z).ne finalRead⟩
  · have pair := (step e (ready M a z.rest)).swap
    have second := q_plain vd.rest pair
    change ReadingAt i (!s) (dView M a z.rest)
      (remA M (z.strip none) (z.ending M) 0) at second
    rw [e] at second
    obtain ⟨pe,_,next,tail⟩ := ahead vz.rest oa fq hq second
    have carry : Through M x (Drow M a z.rest) :=
      .more prefixRows pz cmp pe next (adv _)
    have smaller : z.rest.length < xs.length := by
      have first : d.rest.length < xs.length := split_smaller ep
      have size := congrArg List.length (split_list M d.rest)
      change z.list.length = d.rest.length at size
      rw [Chunk.list,List.length_append] at size
      omega
    exact continue_rows vz.rest oa carry tail
termination_by xs.length
decreasing_by assumption

end G3.Encoding.Parse
