import G3.FullPayment
namespace G3.Packets.Program
open Exclude Supply Menu Lineage

inductive Room (P : Program) (i : Nat) : Data → Prop
  | live {p} : P.Live i p → Room P i p
  | stock {p z} : P.saved z → Site (stockHead P.d) (ticket P.d z) p → Room P i p
  | write {p z w} : P.saved z → w ∈ P.ys → Site (writer P.d (front P.k w)) z p → Room P i p
  | launch {p z} : P.saved z → Site P.launch z p → Room P i p

def State (P : Program) (i : Nat) := Valid P.world (P.Room i)

variable {P : Program} {i : Nat} {w v : Word} {z p q : Data} {I : Point → Prop}

theorem Room.inc (h : P.Room i p) : P.State i p := .inr (.inr h)

theorem ends (l : P.Layout i) (c : P.Catalog i) : Ends P.world (P.Room i) := by
  constructor
  · exact fun h => (unfold_saved h).1
  · rintro _ ⟨z,w,b,rfl⟩
    exact .live (Clean.one (l := ⟨z,w⟩) ⟨l.body b,c.body b⟩)
  · rintro _ ⟨z,w,b,rfl⟩
    exact .live (Clean.one (l := ⟨z,w⟩) ⟨l.grant b,c.bare b⟩)
  · rintro _ _ j ⟨z,w,b,rfl⟩ ⟨y,v,a,rfl⟩ hj
    change P.Room i (.union (up j (down P.ell (spell v y))) (spell w z))
    rw [← spell_front,← spell_padded]
    apply Room.live
    apply Clean.both (l := ⟨y,padded j (front P.ell v)⟩) (n := ⟨z,w⟩)
      ⟨l.short a j hj,c.grant a j hj⟩ ⟨l.grant b,c.bare b⟩
    have bad := b_excludes (y := v ++ P.future y) (l.shield b) hj
      (show 5 ≤ P.ell by unfold ell; omega)
    exact by simpa [Avoid,Cursor.full,padded,front] using And.intro bad.2 bad.1

theorem saved_state (e : Ends P.world (P.Room i)) (h : P.saved z) : P.State i z :=
  (Menu.Return.alone (unfold_saved h).1).valid e

/-- One common exit rule for live interiors, ordinary writers and
    launches. Maximal credit continues the paired reading into the
    unique actual packet offered at the other endpoint. -/
theorem restore (l : P.Layout i) (c : P.Catalog i) (f : P.Fit p w)
    (s : P.saved z) (a : AfterRun P.a w v)
    (source : P.ExitPair i p z v) :
    P.State i (.union (spell v p) z) := by
  obtain ⟨j,b,hj,rfl,g,_⟩ := full_run f a
  have grant : P.world.grant (spell b p) := ⟨p,b,g,rfl⟩
  rw [spell_padded,spell_front]
  by_cases eq : j = P.k
  · subst j
    apply top (ends l c) grant (unfold_saved s).1
    intro x direct body
    obtain ⟨y,u,hu,rfl,_,_,paid⟩ := source.cross s c direct body
    rw [← spell_front]
    exact .live (Clean.both (l := ⟨p,padded 0 (front P.ell b)⟩) (n := ⟨y,u⟩)
      ⟨l.short g 0 (by decide),c.grant g 0 (by decide)⟩ ⟨l.body hu,c.body hu⟩
      paid)
  · have ht : Token P.world P.world.ell (up j (down P.ell (spell b p))) :=
      .mk (.s grant) hj (by change j ≤ P.g + 6; unfold k at hj eq; omega)
    exact (Menu.Return.short ht (unfold_saved s).1).valid (ends l c)

theorem Group.active (g : P.Group i I) {n : Point}
    (h : Origin I n) (ne : n.label ≠ .stop) : P.saved n.label := by
  obtain ⟨a,t⟩ := h
  exact (g.clean _ t).1.base ne

theorem Group.boundary (l : P.Layout i) (c : P.Catalog i) (g : P.Group i I) :
    Boundary i (P.State i) id I := by
  have last : EndsNegative I := fun _ u => (g.clean _ u).1.ends
  refine ⟨last.positive,?_,?_,?_⟩
  · intro y h _ ne
    exact saved_state (ends l c) (g.active h.later ne)
  · intro x y t hy stop
    apply g.quiet
    apply t.terminal hy
    change y.label = .stop at stop
    rw [stop,future_stop]
  · intro x y j t hy ne
    have s := g.active t.swap.first.later ne
    obtain ⟨q,hq,eq,a⟩ := t.after_run (a := P.a) hy
      (fun r hr e => (g.clean _ hr).1.last (by rw [e]; exact ne))
    have fit := (g.clean _ hq).1
    rw [eq] at fit
    exact restore l c fit s a (.live g t hy)

theorem live_rules (l : P.Layout i) (c : P.Catalog i) (r : P.Live i p) :
    Obligations P.config i (P.State i) p := by
  obtain ⟨I,g,r⟩ := r
  exact r.rules (g.boundary l c) (fun _ h => (Room.live ⟨I,g,h⟩).inc)

end G3.Packets.Program
