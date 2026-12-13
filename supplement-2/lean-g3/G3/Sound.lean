import G3.Boundary
namespace G3.Packets.Program
open Exclude Supply Menu Lineage
variable {P : Program} {i : Nat} {w : Word} {p z : Data}

theorem positive (P : Program) : 0 < P.a := by unfold a k; omega

theorem ticket_free (s : P.saved z) : Free P.world (ticket P.d z) := by
  rw [ticket,guard_eq]
  exact .wr s

theorem site_rules (l : P.Layout i) (c : P.Catalog i) (h : P.Room i p) :
    Obligations P.config i (P.State i) p := by
  have e := ends l c
  cases h with
  | live t => exact live_rules l c t
  | @stock z s h =>
    apply h.stock_rules (C := P.State i) (fun _ t => (Room.stock s t).inc) (.inl (ticket_free s))
    intro j b
    change P.State i (.union (spell (padded j [.minus]) (ticket P.d z)) (ticket P.d z))
    rw [spell_padded]
    have f := ticket_free s
    apply Or.inl
    refine .mix (.token ?_) f
    change Token P.world P.world.k (up j (.minus (ticket P.d z)))
    rw [ticket,guard_eq]
    exact .mk (.j s) b (by change j ≤ P.g + 7; unfold d at b; omega)
  | @write z w sz mem h =>
    have ne := noStop sz
    have fit := l.writer sz mem
    apply h.writer_rules (C := P.State i) (fun _ t => (Room.write sz mem t).inc) (saved_state e sz)
      ne (fit.last ne) P.positive
    · intro j b
      change P.State i (.union (spell (padded j (.minus :: front P.k w)) z) z)
      rw [spell_padded]
      change P.State i (.union (up j (.minus (spell (front P.k w) z))) z)
      rw [spell_front]
      have body : P.world.body (spell w z) := ⟨z,w,.inl ⟨sz,mem⟩,rfl⟩
      exact (Menu.Return.short (.mk (.k body) b
        (by change j ≤ P.g + 6; unfold d at b; omega)) (unfold_saved sz).1).valid e
    · intro x r a
      exact restore l c fit sz a (.writer mem r)
  | @launch z sz h =>
    have ne := noStop sz
    have fit := l.launch sz
    apply Site.launch_rules (C := P.State i) (m := P.m) (r := P.r) h
      (fun _ t => (Room.launch sz t).inc) (saved_state e sz) ne
      (fit.last ne) P.positive l.big
    intro x r a
    exact restore l c fit sz a (.launch r)

theorem sites (e : Ends P.world (P.Room i)) : Sites P.config P.world (P.Room i) := by
  constructor
  · intro p sp
    have s := save sp
    apply stock_printed (c := P.config) (p := p) (C := P.State i) (fun _ t => (Room.stock s t).inc) (.inl (ticket_free s))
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
      exact writer_printed (c := P.config) (p := p) (C := P.State i) (fun _ t => (Room.write s hw t).inc) (saved_state e s)

theorem invariant (l : P.Layout i) (c : P.Catalog i) : Closed P.config i (P.State i) :=
  Menu.closed (ends l c) (sites (ends l c)) (fun _ h => site_rules l c h)

open STape STape.Tm
def term (P : Program) := start P.d P.config.ys P.launch P.endWord

theorem sound (l : P.Layout i) (c : P.Catalog i) {x : Tm}
    (red : IRed P.term x) : ¬ Raw i x :=
  no_hit (invariant l c) P.endWord (.inl P.seed) red

/-- The possible sources of a successful sign reading, each followed
    by ONE common list of the selected finite packet palette. -/
def Trace (P : Program) (i : Nat) :=
  (∃ v, P.Tail v ∧ SuffixAccepts i (P.launch ++ v)) ∨
  (∃ w ∈ P.ys, ∃ v, P.Tail v ∧ SuffixAccepts i (Lineage.writer P.d (front P.k w) ++ v))

theorem trace (l : P.Layout i) (src : P.GrantSources)
    (last : ∀ w, P.final w → Sign.plus (some i) ∉ w)
    (terminal : Sign.plus (some i) ∉ P.E)
    {x : Tm} (red : IRed P.term x) (hit : Raw i x) : P.Trace i := by
  apply Classical.byContradiction
  intro bad
  exact sound l (.of_sources
    (fun w hw v hv h => bad (.inr ⟨w,hw,v,hv,h⟩))
    (fun v hv h => bad (.inl ⟨v,hv,h⟩)) src last terminal) red hit

end G3.Packets.Program
