import G3.Track

/-!
Every successful row crossing fixes both physical spellings. We recover
the position of the selected tag from those spellings, including at
a reverse comparison, without assuming a priori that the packet list
was correctly assembled or had just one marked header.
-/

namespace G3.Encoding
open Supply PacketRows RowWord Parse
open Orbit (Machine Config)
open Packets (front)
variable {m n i : Nat} {M : Machine m n} {x : Config m n}
  {z : Strip m n} {u v : Word}

namespace Track

private theorem no_stamp {a : Token m n} (h : a.shape = .header → a.kind ≠ .F) :
    stamp a.A = [] := by
  cases e : a.shape with
  | header => simp [stamp,mark,Token.A,Token.datum,e,h e]
  | body | pen | last => simp [stamp,mark,Token.A,Token.datum,e]

private theorem clear_pair {a b : Token m n} (h : stamp a.A = [])
    (miss : Sign.plus (some i) ∉ v) :
    Sign.plus (some i) ∉ front (k m n) (pair a.A (b.B M) v) := by
  simp [front,pair,decorated,outA,grants,outB,plain_miss,h,miss]

private theorem clear_suffix {j : Nat} (s : Solid M z)
    (h : j = 0 → (z.atPos 0).role = true → (z.atPos 0).kind ≠ .F)
    (miss : Sign.plus (some i) ∉ v) :
    Sign.plus (some i) ∉ suffix M z j v := by
  have sz := s.size
  have endStamp : stamp (pen z).A = [] := by
    apply no_stamp
    intro e
    have := (s.head (z.width-2) (by omega)).mp e
    omega
  rw [suffix,List.mem_append]
  rintro (hit | hit)
  · obtain ⟨p,hp,eq⟩ := List.mem_flatMap.mp hit
    obtain ⟨l,hl,pickEq⟩ := List.mem_filterMap.mp hp
    obtain ⟨jl,up⟩ := List.mem_range'.mp hl
    unfold pick at pickEq
    split at pickEq
    · next role =>
      cases pickEq
      have first : stamp (z.atPos l).A = [] := by
        apply no_stamp
        intro e
        have i0 := (s.head l (by omega)).mp e
        subst l
        exact h (by omega) role
      apply clear_pair first _ eq
      unfold finish
      split
      · simp [dEnd,core,dFront,front,plain_miss]
      · simp [tail,plain_miss]
    · contradiction
  · exact clear_pair endStamp miss hit

theorem postMark_miss (s : Solid M z) (q : Q z) (i : Nat) :
    Sign.plus (some i) ∉ postMark M z := by
  have sz := s.size
  have miss : Sign.plus (some i) ∉ qx m n [.minus] := by
    simp [qx,qEnd,core,qFront,grant,plain_miss]
  have rest : Sign.plus (some i) ∉ suffix M z 2 (qx m n [.minus]) :=
    clear_suffix s (by intro e; contradiction) miss
  have q0 : (z.atPos 0).role = true := q
  simp [postMark,post,q0,postB,grants,outB,tail,plain_miss,show 2 ≠ z.width by omega,rest]

theorem terminal (h : Last M x z) (q : Q z) (tag : (z.atPos 0).head.mark = some i) :
    Located M x i (suffix M z 0 (qx m n [.minus])) := by
  have s : Solid M z := by
    obtain ⟨d,w,f⟩ := h.2.2
    exact f.symm.solid h.1 w.packed
  have mk : mark (z.atPos 0).A = some i := by
    rw [← tag]
    suffices ∀ a : Token m n, a.shape = .header → mark a.A = a.head.mark from
      this _ s.head0
    rintro ⟨⟨k,c,y,v⟩,r,t,u,w,b,g⟩ rfl
    cases k <;> rfl
  refine ⟨z,h,tag,front (k m n) (decorated (k m n) false
    (plain (Reading.preA (k m n-1) false))),?_,?_,postMark_miss s q i⟩
  · rw [lead h.1 0 h.1.pos q]
    simp only [front,decorated,remA,outA,stamp,mk,postMark,
      ite_true,Option.toList,List.map_cons,List.map_nil,List.append_assoc,
      List.cons_append,List.nil_append]
  · simp [front,decorated,plain_miss]

variable {xs : List (Packet m n)} {t : Token m n} {s : Bool}

private theorem beforeD (h : Solid M z) (role : D z)
    (loc : Located M x i (stream M xs)) :
    Located M x i (suffix M z 0 (dx m n (qView M xs))) := by
  rw [dx,← stream_eq,← suffix_append]
  apply loc.prepend
  apply clear_suffix h
  · intro _ bad
    rw [show (z.atPos 0).role = false from role] at bad
    contradiction
  · simp [dEnd,core,dFront,front,plain_miss]

private theorem beforeQ {e : Strip m n} (h : Solid M z) (adv : Advances z e)
    (loc : Located M x i (stream M xs)) :
    Located M x i (suffix M z 0 (qx m n (body M t xs))) := by
  have eq : qx m n (body M t xs) = (qEnd m n ++ header (t.B M)) ++ stream M xs := by
    simp only [qx,body,header,Token.B,Token.datum_kind,outB,tail,grant,
      List.append_assoc,List.append_nil]
  rw [eq,← suffix_append]
  apply loc.prepend
  apply clear_suffix h
  · intro _ _ bad
    unfold Advances at adv
    rw [h.kind (by have := h.pos; omega),← h.kind h.pos,bad] at adv
    cases adv
  · simp [qEnd,core,qFront,grant,header,outB,tail,plain_miss]

/-- Follow the common packet suffix down the two alternating traversals.
    Each validated physical row contributes a mark-free prefix except for
    the last Q. No monotonicity of the widths is used. -/
theorem rows {xs : List (Packet m n)} {t : Token m n} {s : Bool}
    (list : ValidList M xs) (ok : HeaderOK M (some t))
    (prefixRows : Through M x (Drow M t xs))
    (read : ReadingAt i s (dView M t xs) (qView M (split M xs).rest)) :
    Located M x i (stream M xs) := by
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
  have sd := cmp.solid pd pz
  have sz := cmp.symm.solid pz pd
  obtain ⟨de,p,ep⟩ := d_end_eq vd ok sd
  change ReadingAt i s (plain _ ++ enter M (d.strip (some t)) (d.ending M))
    (remA M (z.strip none) (z.ending M) 0) at r
  rw [de] at r
  have step : ∀ {v}, z.ending M = qx m n v → Frame.Ready m n v →
      ReadingAt i s (qView M d.rest) (plain (Reading.preB (k m n-1)) ++ v) := by
    intro v e hv
    rw [e] at r
    exact (Frame.pass fd fq hd hq (q_ne _ _) hv r).2.2.2
  rw [split_spell list _ ok]
  change Located M x i (suffix M (d.strip (some t)) 0 (d.ending M))
  rw [de]
  apply beforeD sd hd
  rw [split_spell vd.rest none trivial]
  change Located M x i (suffix M (z.strip none) 0 (z.ending M))
  rcases q_end_eq vz sz with ⟨e,term⟩ | ⟨a,e,oa,adv⟩
  · have finalRead := step e (.inl rfl)
    rw [q_word vd.rest] at finalRead
    rw [e]
    exact terminal ⟨pz,term,_,prefixRows,cmp⟩ hq (finish_mark pz (starts M z).ne finalRead)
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
    rw [e]
    exact beforeQ sz (adv (split M z.rest)) (rows vz.rest oa carry tail)
termination_by xs.length
decreasing_by assumption

end Track

theorem locate (hv : (program M x i).Tail v)
    (h : Accepts i ((program M x i).launch ++ v)) :
    Track.Located M x i ((program M x i).launch ++ v) := by
  obtain ⟨s,read⟩ := launch_read hv h
  apply Track.Located.prepend _ (launch_unmarked M x i)
  obtain ⟨xs,valid,rfl⟩ := tail_stream hv
  have ok := next_ok M x
  have r : ReadingAt i s (dView M (nextHead M x) xs)
      (remA M (launch M x) (qx m n (body M (nextHead M x) xs)) 0) := by
    rw [dView,initial_body]
    exact read
  obtain ⟨p,_,cmp,next⟩ := ahead valid ok (.of_packed (launch_packed M x)) (qlaunch M x) r
  have init : Through M x (Drow M (nextHead M x) xs) :=
    .start p (next_label M x) cmp (next_advance M x _)
  exact Track.rows valid ok init next

/-- Retain the particular post-mark signed word chosen by this reading. -/
theorem track {a b t : Word} (hv : (program M x i).Tail v)
    (ha : (program M x i).launch ++ v = a ++ .plus (some i) :: t)
    (hb : (program M x i).launch ++ v = b ++ [.minus])
    (r : Reading.Reads (a.map bit) (b.map bit)) :
    ∃ z, Last M x z ∧ (z.atPos 0).head.mark = some i ∧ t = postMark M z :=
  (locate hv ⟨a,b,t,ha,hb,r⟩).exact_tail ha

end G3.Encoding
