import G3.ExactCatalog
import G3.ExactWalk

/-!
# Transfer the exact output through a full payment

The terminal cursor supplies an actual endpoint, so the other
cursor has a backed path as well. A saved menu with no successor
can never account for the output through a fictitious last packet.
-/
namespace G3.WithTail
open STape STape.Tm Supply Exclude Menu Lineage Packets
open Packets.Program (unfold_saved noStop top)

variable {P : Program} {i : Nat} {w v : Word} {z p q : Data} {I : Point → Prop}
  {hole : Tm} {target : Reading.Word}

theorem walk_backed {z : Data} {c : Config} {t : Tm} (g : backed P z) (h : Rep c t z) :
    walk t = (P.future z).map bit := by
  rw [backed] at g
  rw [Program.future]
  by_cases e : ∃ a, P.Step z a
  · rw [dite_eq_left e] at g ⊢
    obtain ⟨u,hu,eq⟩ := walk_direct h e.choose_spec.2
    obtain ⟨s,hs,eq'⟩ := walk_spell hu
    rw [eq,eq',walk_backed g hs]
    simp [front,Reading.run,bit]
  · rw [dite_eq_right e] at g ⊢
    subst z
    simpa using walk_stop h
termination_by sizeOf z
decreasing_by exact e.choose_spec.decrease

theorem Group.no_event {a b : Point} (g : Group P i (walk hole) I)
    (pair : Together I (a.pre [.plus (some i)]) (b.pre [.minus]))
    (last : b.word = []) (endB : b.label = .stop) :
    ¬ Rep P.config hole (a.data id) := by
  intro rep
  have joint := g.along pair
  unfold linked at joint
  simp only [Cursor.full,Cursor.pre,last,endB,Program.future_stop,List.append_nil] at joint
  obtain ⟨back,bad⟩ := joint.1 [] [] (a.word ++ P.future a.label)
    rfl rfl .nil (backed_stop P)
  obtain ⟨u,r,eq⟩ := walk_spell (w := a.word) (z := a.label) rep
  apply bad
  rw [eq,walk_backed back r,List.map_append]

inductive Room (P : Program) (i : Nat) (target : Reading.Word) : Data → Prop
  | live {p : Data} : Live P i target p → Room P i target p
  | stock {p z : Data} : P.saved z → Site (stockHead P.d) (ticket P.d z) p → Room P i target p
  | write {p z : Data} {w : Word} : P.saved z → w ∈ P.ys → Site (writer P.d (front P.k w)) z p → Room P i target p
  | launch {p z : Data} : P.saved z → Site P.launch z p → Room P i target p

def State (P : Program) (i : Nat) (target : Reading.Word) := Valid P.world (Room P i target)

theorem Room.inc (h : Room P i target p) : State P i target p := .inr (.inr h)

theorem ends (l : P.Layout i) (c : Catalog P i target) : Ends P.world (Room P i target) := by
  constructor
  · exact fun h => (unfold_saved h).1
  · rintro _ ⟨z,w,b,rfl⟩
    exact .live (Clean.one (l := ⟨z,w⟩) ⟨l.body b,c.body b⟩)
  · rintro _ ⟨z,w,b,rfl⟩
    exact .live (Clean.one (l := ⟨z,w⟩) ⟨l.grant b,c.bare b⟩)
  · rintro _ _ j ⟨z,w,b,rfl⟩ ⟨y,v,a,rfl⟩ hj
    change Room P i target (.union (up j (down P.ell (spell v y))) (spell w z))
    rw [← spell_front,← spell_padded]
    apply Room.live
    apply Clean.both (l := ⟨y,padded j (front P.ell v)⟩) (k := ⟨z,w⟩)
      ⟨l.short a j hj,c.grant a j hj⟩ ⟨l.grant b,c.bare b⟩
    have bad := b_excludes (y := v ++ P.future y) (l.shield b) hj
      (show 5 ≤ P.ell by unfold Program.ell; omega)
    apply Joint.avoid
    simpa [Avoid,Cursor.full,padded,front] using And.intro bad.2 bad.1

theorem saved_state (e : Ends P.world (Room P i target)) (h : P.saved z) : State P i target z :=
  (Menu.Return.alone (unfold_saved h).1).valid e

/-- One common exit rule for live interiors, ordinary writers and
    launches. Maximal credit continues the paired reading into the
    unique actual packet offered at the other endpoint. -/
theorem restore (l : P.Layout i) (c : Catalog P i target) (f : P.Fit p w)
    (s : P.saved z) (a : AfterRun P.a w v)
    (pair : Joint i target (backed P p) (backed P z) (v ++ P.future p) (P.future z)) :
    State P i target (.union (spell v p) z) := by
  obtain ⟨j,r,hj,rfl,⟨b,g,rfl⟩,_⟩ := a.grant f.long
  have grant : P.world.grant (spell b p) := ⟨p,b,g,rfl⟩
  rw [spell_padded,spell_front]
  by_cases eq : j = P.k
  · subst j
    apply top (ends l c) grant (unfold_saved s).1
    intro x direct body
    obtain ⟨y,u,hu,rfl,eq,real⟩ := follow_real direct body
    rw [eq,real] at pair
    have paid : Joint i target (backed P p) (backed P y) (padded P.k (front P.ell b ++ P.future p))
        (front P.k (u ++ P.future y)) := by
      simpa [front,padded] using pair
    rw [← spell_front]
    exact .live (Clean.both (l := ⟨p,padded 0 (front P.ell b)⟩) (k := ⟨y,u⟩)
      ⟨l.short g 0 (by decide),c.grant g 0 (by decide)⟩ ⟨l.body hu,c.body hu⟩
      (Joint.pay P.k paid))
  · have ht : Token P.world P.world.ell (up j (down P.ell (spell b p))) :=
      .mk (.s grant) hj (by change j ≤ P.g + 6; unfold Program.k at hj eq; omega)
    exact (Menu.Return.short ht (unfold_saved s).1).valid (ends l c)

theorem Group.active (g : Group P i target I) {n : Point}
    (h : Origin I n) (ne : n.label ≠ .stop) : P.saved n.label := by
  obtain ⟨a,t⟩ := h
  exact (g.clean _ t).1.base ne

theorem Group.boundary (l : P.Layout i) (c : Catalog P i (walk hole))
    (g : Group P i (walk hole) I) :
    EndsAt P.config hole i (State P i (walk hole)) id I := by
  have last : EndsNegative I := fun _ u => (g.clean _ u).1.ends
  refine ⟨last.positive,?_,?_,?_⟩
  · intro y h _ ne
    exact saved_state (ends l c) (g.active h.later ne)
  · intro x y t hy stop
    exact g.no_event t hy stop
  · intro x y j t hy ne
    have s := g.active t.swap.first.later ne
    obtain ⟨q,hq,eq,a⟩ := t.after_run (a := P.a) hy
      (fun r hr e => (g.clean _ hr).1.last (by rw [e]; exact ne))
    have fit := (g.clean _ hq).1
    rw [eq] at fit
    apply restore l c fit s a
    have pair := g.along (t.opposite)
    simpa [linked,Cursor.full,hy] using pair

end G3.WithTail
