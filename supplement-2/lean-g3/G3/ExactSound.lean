import G3.ExactExit
import G3.ExactLow
import G3.TrackRows

namespace G3.WithTail
open STape STape.Tm Supply Exclude Menu Lineage Packets
open Packets.Program (unfold_saved noStop save ticket_free)
variable {P : Program} {i : Nat} {w : Word} {p z : Data} {hole : Tm}

theorem live_rules (l : P.Layout i) (c : Catalog P i (walk hole))
    (r : Live P i (walk hole) p) : Obligations P.config hole i (State P i (walk hole)) p := by
  obtain ⟨I,g,r⟩ := r
  exact rules r (g.boundary l c) (fun _ h => (Room.live ⟨I,g,h⟩).inc)

theorem room_rules (l : P.Layout i) (c : Catalog P i (walk hole)) (h : Room P i (walk hole) p) :
    Obligations P.config hole i (State P i (walk hole)) p := by
  have e := ends l c
  cases h with
  | live t => exact live_rules l c t
  | @stock z s h =>
    apply stock_rules (h := h) (C := State P i (walk hole)) (fun _ t => (Room.stock s t).inc) (.inl (ticket_free s))
    intro j b
    change State P i (walk hole) (.union (spell (padded j [.minus]) (ticket P.d z)) (ticket P.d z))
    rw [spell_padded]
    have f := ticket_free s
    apply Or.inl
    refine .mix (.token ?_) f
    change Token P.world P.world.k (up j (.minus (ticket P.d z)))
    rw [ticket,guard_eq]
    exact .mk (.j s) b (by change j ≤ P.g + 7; unfold Program.d at b; omega)
  | @write z w sz mem h =>
    have ne := noStop sz
    have fit := l.writer sz mem
    apply writer_rules (h := h) (C := State P i (walk hole)) (fun _ t => (Room.write sz mem t).inc) (saved_state e sz)
      ne (fit.last ne) P.positive
    · intro j b
      change State P i (walk hole) (.union (spell (padded j (.minus :: front P.k w)) z) z)
      rw [spell_padded]
      change State P i (walk hole) (.union (up j (.minus (spell (front P.k w) z))) z)
      rw [spell_front]
      have body : P.world.body (spell w z) := ⟨z,w,.inl ⟨sz,mem⟩,rfl⟩
      exact (Menu.Return.short (.mk (.k body) b
        (by change j ≤ P.g + 6; unfold Program.d at b; omega)) (unfold_saved sz).1).valid e
    · intro x r a
      exact restore l c fit sz a (same_site r _ (c.header w mem _ (P.future_tail z ne)))
  | @launch z sz h =>
    have ne := noStop sz
    have fit := l.launch sz
    apply launch_rules (C := State P i (walk hole)) (m := P.m) (r := P.r) h
      (fun _ t => (Room.launch sz t).inc) (saved_state e sz) ne
      (fit.last ne) P.positive l.big
    intro x r a
    exact restore l c fit sz a (same_site r _ (c.launch _ (P.future_tail z ne)))

theorem sites (e : Ends P.world (Room P i (walk hole))) : Sites P.config P.world (Room P i (walk hole)) := by
  constructor
  · intro p sp
    have s := save sp
    apply stock_printed (c := P.config) (p := p) (C := State P i (walk hole)) (fun _ t => (Room.stock s t).inc) (.inl (ticket_free s))
    intro j _
    rw [guard_eq]
    cases j with
    | zero => exact saved_state e s
    | succ j => exact .inr (.inl ⟨_,_,Nat.succ_pos j,.inl (.alone sp.1),.lock⟩)
  · intro p sp
    have s := save sp
    constructor
    · exact Site.printed (w := P.launch) (fun _ t => (Room.launch s t).inc) (saved_state e s)
    · intro Y mem
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp mem
      exact writer_printed (c := P.config) (p := p) (C := State P i (walk hole)) (fun _ t => (Room.write s hw t).inc) (saved_state e s)

theorem invariant (l : P.Layout i) (c : Catalog P i (walk hole)) : ExactLow.Closed P.config i hole (State P i (walk hole)) :=
  WithTail.closed (ends l c) (sites (ends l c)) (fun _ h => room_rules l c h)


/-- A concrete match identifies the bit string after the very mark
    chosen in a successful reading of a full spelling. -/
theorem raw_word (c : P.Checks i) {t w : Tm}
    (r : IRed P.term t) (hit : Inside (event i hole w) t) :
    ∃ v, P.Tail v ∧ Selected i (walk hole) (P.launch ++ v) := by
  apply Classical.byContradiction
  intro bad
  have cat := sources (target := walk hole) c (fun v h s => bad ⟨v,h,s⟩)
  exact ExactLow.no_hit (invariant c.shape.layout cat) P.endWord (.inl P.seed) r w hit

end G3.WithTail

namespace G3.Encoding
open STape STape.Tm Supply WithTail PacketRows
open Orbit (Machine Config)
variable {m n i : Nat} {M : Machine m n} {x : Config m n} {t u w : Tm}

/-- Universal statement about the actual left hole of each individual
    matching subtree. No history or row is an input to the walk. -/
theorem raw_payload (r : IRed (seed M x) t) (hit : Inside (event i u w) t) :
    ∃ z, Last M x z ∧ (z.atPos 0).head.mark = some i ∧
      walk u = (postMark M z).map bit := by
  obtain ⟨v,hv,a,b,tail,ha,hb,read,e⟩ := raw_word (localChecks M x i).checks r hit
  obtain ⟨z,l,mk,rfl⟩ := track hv ha hb read
  exact ⟨z,l,mk,e.symm⟩

end G3.Encoding
