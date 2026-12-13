import G3.CatalogueLayers
import G3.InitialStrip
import G3.SeamsEnds
import G3.PrintBack
import G3.SeamsAt

/-! A physical launch and its signed continuation produce a catalogue
for every cut. Only the second header can answer the first header. -/
namespace G3.Encoding
open Supply
open Packets (front)
open Reading (run P N preA preB)
open Vertical (Label slotsA slotsB color)
open Orbit (Machine Config)
open PacketRows (Token Packet palette launch firstD)
open Seams (Catalogue GrantAt Barrier)
variable {m n i : Nat} {M : Machine m n} {input : Config m n}
  {A B : Label m n} {x y z : Reading.Word} {v t : Word}

def firstA (M : Machine m n) (input : Config m n) := ((launch M input).atPos 0).A

private theorem init_head (M : Machine m n) (input : Config m n) :
    ((launch M input).atPos 0).shape = .header :=
  ((PacketRows.launch_packed M input).head 0 (PacketRows.launch_packed M input).pos).mpr rfl

private theorem init_kind (M : Machine m n) (input : Config m n) :
    (firstA M input).datum.kind = .I := (Token.datum_kind _).trans rfl

private theorem init_pos (M : Machine m n) (input : Config m n) :
    (firstA M input).datum.pos = .header := by
  simp only [firstA,Token.A,Token.datum,init_head]

private theorem init_ok (M : Machine m n) (input : Config m n)
    (h : Reading.Compatible (slotsA (firstA M input)) (slotsB B)) :
    B.datum.kind = .S ∧ B.datum.pos = .header := by
  rcases ((Vertical.slots_iff _ _).mp h).1 with ⟨a,b,_⟩ | ⟨a,b,_⟩
  · rw [init_kind] at a
    rw [init_pos] at b
    constructor
    · generalize B.datum.kind = q at a ⊢
      cases a
      rfl
    · cases e : B.datum.pos <;> simp [Vertical.Place.follows,e] at b ⊢
  · rw [init_kind] at a
    generalize B.datum.kind = q at a
    cases a

private theorem not_head {p : Packet m n} (hp : p ∈ palette M) :
    (p.2.1.B M).datum.pos ≠ .header := by
  obtain ⟨_,_,_,role,_,glue,_⟩ := PacketRows.mem_palette.mp hp
  intro e
  have hh : p.2.1.shape = .header := by
    cases s : p.2.1.shape <;> simp [Token.B,Token.datum,s] at e ⊢
    split at e <;> contradiction
  have link := glue.2
  cases f : p.1.shape <;> simp [Token.dst,Token.src,hh,f,Token.role] at role link
  split at link <;> contradiction

private theorem cat_pair (f : Cut i (front (k m n) (pair A B t)) x) (beg : Begins t)
    (attr : mark A = some i → A.datum.pos = .header)
    (bad : ¬ Reading.Compatible (slotsA (firstA M input)) (slotsB B))
    (ih : ∀ z, Cut i t z → Catalogue (k m n) (slotsA (firstA M input)) y z) :
    Catalogue (k m n) (slotsA (firstA M input)) y x := by
  have hk := k_ge m n
  obtain ⟨_,c,rfl⟩ := f.front (pair_ne beg.ne)
  apply Catalogue.short (Barrier.neg (by omega) _)
  rcases c.pairEntry beg.ne attr with ⟨rfl,_⟩ | ⟨u,h,rfl⟩
  · apply Catalogue.final
    simp [Seams.decorated,preA,Reading.lead,run]
    omega
  exact cat_deco hk (cat_outA _ (cat_grants hk (cat_grant B (ih u h)
    (h.neg beg) (.other (Vertical.slot_lengths ..) (h.neg beg) bad)))) _

set_option maxHeartbeats 800000 in
theorem tail_catalogue (hv : (program M input i).Tail v) (f : Cut i v x) (y : Reading.Word) :
    Catalogue (k m n) (slotsA (firstA M input)) y x := by
  have hk := k_ge m n
  induction hv generalizing x with
  | last =>
    change Cut i (front (k m n) (terminal m n) ++ [.minus]) x at f
    rw [front_append,terminal,pair_append_cut,List.append_assoc] at f
    apply cat_pair f
    · rw [qEnd,List.append_assoc]; exact core_begins _
    · intro h; cases h
    · exact fun h => (show Orbit.Kind.F ≠ .S by decide) (init_ok M input h).1
    · intro z hz
      rw [hz.dummy]
      exact cat_qend hk (r_lt ..) (cat_stop hk)
  | @more w v hw hv ih =>
    obtain ⟨⟨a,b,o⟩,hp,rfl⟩ := List.mem_map.mp hw
    have ne := hv.entry.ne
    rw [front_append,packet,pair_append_cut] at f
    apply cat_pair f (finish_begins M _ _ ne) (pair_mark _)
      (fun h => not_head hp (init_ok M input h).2)
    intro z hz
    unfold finish at hz
    split at hz
    · cases o with
      | none =>
        obtain ⟨u,f,rfl⟩ := hz.d_left ne
        exact cat_dend hk (r_lt ..) (ih f)
      | some h =>
        obtain ⟨u,f,rfl⟩ := hz.q_left ne
        have neg := Seams.tail_starts (k := k m n) (by omega) (color (h.B M).datum.kind) u
        refine cat_qend hk (r_lt ..) (cat_grant _ (cat_tail hk (ih f) _) neg
          (.other (Vertical.slot_lengths ..) neg ?_))
        intro c
        exact PacketRows.no_second hp ((Token.datum_kind h).symm.trans (init_ok M input c).1)
    · obtain ⟨u,f,rfl⟩ := hz.tail_left ne
      exact cat_tail hk (ih f) _

private theorem cat_full_pair (A B : Label m n) (t : Word)
    (same : (firstA M input).datum.kind = B.datum.kind)
    (neg : Seams.startsN (t.map bit ++ x))
    (h : Catalogue (k m n) (slotsA (firstA M input)) y (t.map bit ++ x)) :
    Catalogue (k m n) (slotsA (firstA M input)) y
      ((front (k m n) (pair A B t)).map bit ++ x) := by
  have hk := k_ge m n
  have g := cat_grant B h neg (.other (Vertical.slot_lengths ..) neg (different same))
  have b := cat_deco hk (cat_outA A (cat_grants hk g)) (shade A)
  have c := Catalogue.short (Barrier.neg (by omega : 0 < k m n) (k m n)) b
  unfold pair
  simp only [RowWord.bit_front,bit_decorated,bit_outA,bit_grants,bit_outB,List.append_assoc]
  unfold shade at c
  cases e : (if A.datum.pos = .header then false else color A.datum.kind) <;>
    simpa [e,Seams.decorated,Seams.sepA,Seams.grants,Seams.grant,Seams.sepB,Seams.outA,
      Seams.outB,List.append_assoc] using c

private theorem fixed_kind {p : Packet m n} (hp : p ∈ fixedItems M input) :
    p.1.kind = .I ∧ p.2.1.kind = .I := by
  obtain ⟨j,_,e⟩ := List.mem_filterMap.mp hp
  split at e
  · cases e
    exact ⟨rfl,rfl⟩
  · contradiction

private theorem cat_fixed (ps : List (Packet m n)) (sub : ∀ p ∈ ps, p ∈ fixedItems M input)
    (h : Catalogue (k m n) (slotsA (firstA M input)) y x) :
    Catalogue (k m n) (slotsA (firstA M input)) y ((blocks M ps).map bit ++ x) := by
  have hk := k_ge m n
  induction ps with
  | nil => exact h
  | cons p ps ih =>
    have hp := sub p (by simp)
    have hn := (fixed_regular hp).2.1
    have hc := ih (fun p r => sub p (by simp [r]))
    rw [blocks,List.flatMap_cons,List.map_append,List.append_assoc,packet,finish,ite_eq_right hn]
    apply cat_full_pair
    · exact (init_kind ..).trans (((Token.datum_kind _).trans (fixed_kind hp).2).symm)
    · have e := Seams.tail_starts (k := k m n) (by omega) (color p.2.1.kind)
        ((blocks M ps).map bit ++ x)
      cases r : color p.2.1.kind <;> simpa [blocks,Seams.tail,Seams.sepA,r] using e
    · have e := cat_tail hk hc (color p.2.1.kind)
      cases r : color p.2.1.kind <;> simpa [blocks,Seams.tail,Seams.sepA,r] using e

private theorem cat_first (h : Catalogue (k m n) (slotsA (firstA M input)) y x) :
    Catalogue (k m n) (slotsA (firstA M input)) y ((firstPart M input).map bit ++ x) := by
  have hk := k_ge m n
  rw [firstPart,RowWord.bit_front,List.append_assoc,List.map_append,List.append_assoc]
  apply Catalogue.short (Barrier.neg (by omega) _)
  apply cat_fixed (fixedItems M input) (fun _ r => r)
  apply cat_full_pair
  · exact (init_kind ..).trans (Token.datum_kind ((launch M input).atPos ((launch M input).width-1))).symm
  · rw [qEnd,List.map_append,bit_core,List.append_assoc]
    exact Seams.u_starts _
  · rw [qEnd,List.map_append,bit_core,bit_qFront,List.append_assoc]
    exact cat_qend hk (r_lt ..) h

def launchTarget (M : Machine m n) (input : Config m n) (x : Reading.Word) :=
    Seams.outB (k m n) (slotsB (firstD M input))
      (Seams.tail (k m n) (color (firstD M input).datum.kind) x)

theorem launch_catalogue (hv : (program M input i).Tail v) (f : Cut i v x) :
    Catalogue (k m n) (slotsA (firstA M input)) (launchTarget M input x)
      ((Sign.minus :: rest M input).map bit ++ x) := by
  have hk := k_ge m n
  have g := cat_tail hk (tail_catalogue hv f (launchTarget M input x))
    (color (firstD M input).datum.kind)
  have b := cat_grant (firstD M input) g (Seams.tail_starts (by omega) _ _)
    (.second Seams.outB_real)
  rw [rest_eq,List.map_append,List.append_assoc]
  apply cat_first
  simp only [secondPart,header,bit_grant,bit_outB,bit_tail,List.map_nil]
  cases r : color (firstD M input).datum.kind <;>
    simpa [r,Seams.grant,Seams.outB,Seams.tail,Seams.sepA] using b

end G3.Encoding
