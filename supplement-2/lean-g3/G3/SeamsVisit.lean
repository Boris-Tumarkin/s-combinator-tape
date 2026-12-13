import G3.SeamsPiece
import G3.SeamsCuts
import G3.SeamsSources
import G3.Eliminate

namespace G3.Encoding
open Supply
open Packets (front Avoid)
open Vertical (Label slotsA slotsB roleA color Place)
open Orbit (Machine Config)
open PacketRows (Token Packet palette)
open Reading (run N P preA)
variable {m n i : Nat} {M : Machine m n} {input : Config m n}
  {A B D : Label m n} {s t v w : Word} {x y : Reading.Word}

def shade (A : Label m n) : Bool :=
  if A.datum.pos = .header then false else color A.datum.kind

def Begins (w : Word) : Prop := ∃ t, w = .minus :: t ∧ t ≠ []

theorem Begins.ne (h : Begins w) : w ≠ [] := by
  obtain ⟨t,rfl,_⟩ := h
  simp

theorem Cut.neg (h : Cut i w x) (b : Begins w) : Seams.startsN x := by
  obtain ⟨_,rfl,ne⟩ := b
  exact h.startsN ne

theorem pair_append_cut (A B : Label m n) (s t : Word) :
    pair A B s ++ t = pair A B (s ++ t) := by
  simp only [pair,decorated,outA,grants,outB,List.append_assoc]

theorem Cut.pairEntry (h : Cut i (G3.Encoding.pair A B t) x) (ne : t ≠ [])
    (marker : mark A = some i → A.datum.pos = .header) :
    x = Seams.decorated (k m n) false (preA (k m n-1) false) ∧ A.datum.pos = .header ∨
    ∃ y, Cut i t y ∧ x = Seams.decorated (k m n) (shade A)
      (Seams.outA (k m n) A.datum.marked.isSome (slotsA A)
        (Seams.grants (k m n) (Seams.outB (k m n) (slotsB B) y))) := by
  rcases Cut.pair h ne with ⟨e,hx⟩ | r
  · rw [ite_eq_left (marker e)] at hx
    exact .inl ⟨hx,marker e⟩
  · exact .inr r

theorem Cut.visit (h : Cut i (G3.Encoding.pair A B t) x) (ne : t ≠ [])
    (marker : mark A = some i → A.datum.pos = .header) :
    Seams.Visit (k m n) (slotsA A) (run (k m n) N ++ x) := by
  rcases h.pairEntry ne marker with ⟨rfl,_⟩|⟨_,_,rfl⟩
  · exact .stop (.intended _)
  · exact .body (.intended _)

private theorem first_from_header {a b : Token m n} (g : PacketRows.Glued M a b)
    (e : a.A.datum.pos = .header) : (b.B M).datum.pos = .first := by
  change a.datum.pos = .header at e
  change b.datum.pos = .first
  have h : a.shape = .header := by
    cases u : a.shape <;> simp [Token.datum,u] at e ⊢
    split at e <;> contradiction
  have link := g.2
  rw [Token.dst,h] at link
  cases u : b.shape <;> simp [Token.src,u] at link
  simp [Token.datum,u,← link,Horizontal.ControlState.beginRow]

theorem pair_mark (a : Token m n) (h : mark a.A = some i) :
    a.A.datum.pos = .header := by
  cases u : a.shape <;> simp [mark,Token.A,Token.datum,u] at h ⊢

theorem pen_last {a b : Token m n} (g : PacketRows.Glued M a b)
    (e : a.A.datum.pos = .pen) : b.shape = .last := by
  have h := (Token.pos_pen a).mp e
  have link := g.2
  rw [Token.dst,h] at link
  cases u : b.shape <;> simp [Token.src,u] at link ⊢

theorem core_begins (s : Word) : Begins (core (k m n) ++ s) := by
  simp only [core,plain,Seams.uCore,List.map_append,List.append_assoc]
  exact ⟨.minus :: _,rfl,by simp⟩

private theorem tail_begins (c : Bool) (v : Word) (ne : v ≠ []) :
    Begins (tail (k m n) c [] ++ v) := by
  have h : ∀ j : Nat, 0 < j → ∀ r : Reading.Word,
      Begins (plain (run j N ++ r) ++ v) := by
    intro j hj r
    rw [Seams.ncons hj]
    exact ⟨plain _ ++ v,rfl,by simp [ne]⟩
  have := k_ge m n
  rw [tail,List.append_nil]
  cases c
  · exact h (3*k m n) (by omega) _
  · exact h (2*k m n) (by omega) []

theorem finish_begins (M : Machine m n) (p : Packet m n) (v : Word) (ne : v ≠ []) :
    Begins (finish M p ++ v) := by
  rw [finish]
  split
  · cases p.2.2 <;> simp only [dEnd,qEnd,List.append_assoc] <;> exact core_begins _
  · exact tail_begins _ _ ne

/-- The structural information about the candidate after a cut at a
grant. This is obtained from palette membership, not an assumed test. -/
structure Candidate (M : Machine m n) (input : Config m n) (i : Nat)
    (A B : Label m n) (t : Word) : Prop where
  begins : Begins t
  marker : mark A = some i → A.datum.pos = .header
  same : A.datum.kind = B.datum.kind
  first : A.datum.pos = .header → B.datum.pos = .first
  d : A.datum.pos = .pen → roleA A.datum.kind 0 = false →
      ∃ v, t = dEnd m n ++ v ∧ (program M input i).Tail v
  q : A.datum.pos = .pen → roleA A.datum.kind 0 = true →
      (t = qEnd m n ++ (grant (k m n) [] ++ [.minus])) ∨
      ∃ (H : Label m n) (v : Word), H.datum.pos = .header ∧
        t = qEnd m n ++ (header H ++ v) ∧ (program M input i).Tail v

theorem candidate {p : Packet m n}
    (hp : p ∈ palette M) (hv : (program M input i).Tail v) :
    Candidate M input i p.1.A (p.2.1.B M) (finish M p ++ v) := by
  obtain ⟨_,_,_,_,_,glue,_,cond⟩ := PacketRows.mem_palette.mp hp
  refine ⟨finish_begins _ _ _ hv.entry.ne,pair_mark _,?_,first_from_header glue,?_,?_⟩
  · exact (Token.datum_kind _).trans (glue.1.trans (Token.datum_kind _).symm)
  · intro pen role
    have last := pen_last glue pen
    change roleA p.1.datum.kind _ = _ at role
    rw [Token.datum_kind] at role
    simp only [last,role,Bool.false_eq_true,and_false,ite_false] at cond
    have eq := Option.isNone_iff_eq_none.mp cond
    exact ⟨v,by simp [finish,last,eq],hv⟩
  · intro pen role
    have last := pen_last glue pen
    change roleA p.1.datum.kind _ = _ at role
    rw [Token.datum_kind] at role
    rw [ite_eq_left (And.intro last role)] at cond
    cases e : p.2.2 with
    | none => rw [e] at cond; contradiction
    | some h =>
      rw [e] at cond
      have head := cond.2.2.1
      exact .inr ⟨h.B M,v,by simp [Token.B,Token.datum,head],
        by simp [finish,last,e],hv⟩

theorem tail_pair (h : (program M input i).Tail v) :
    ∃ (A B : Label m n) (t : Word), v = front (k m n) (pair A B t) ∧
      Candidate M input i A B t := by
  cases h with
  | last =>
    refine ⟨PacketRows.terminalA m n,PacketRows.terminalB m n,
      qEnd m n ++ (grant (k m n) [] ++ [.minus]),?_,?_⟩
    · change front (k m n) (terminal m n) ++ _ = _
      rw [terminal,front,front,List.append_assoc,pair_append_cut,List.append_assoc]
    · refine ⟨?_,by intro h; contradiction,rfl,by intro h; contradiction,?_,?_⟩
      · rw [qEnd,List.append_assoc]; exact core_begins _
      · intro _ e; contradiction
      · exact fun _ _ => .inl rfl
  | @more w u hw h =>
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw
    exact ⟨_,_,_,by simp [front,packet,pair_append_cut]; rfl,candidate hp h⟩

theorem pair_ne (h : t ≠ []) : pair A B t ≠ [] := by
  simp [pair,decorated,outA,grants,outB,h]

theorem Cut.tail_left {c : Bool} (f : Cut i (tail (k m n) c [] ++ w) x) (ne : w ≠ []) :
    ∃ y, Cut i w y ∧ x = Seams.tail (k m n) c y := by
  rw [tail,List.append_nil] at f
  obtain ⟨z,hz,rfl⟩ := f.plain_left ne
  exact ⟨_,hz,by cases c <;> simp [Seams.tail,Seams.sepA]⟩

theorem Cut.piece_left {first : Bool} (f : Cut i (piece first D ++ w) x) (ne : w ≠ []) :
    ∃ y, Cut i w y ∧
      x = Seams.suffix (k m n) first (Seams.outB (k m n) (slotsB D) y) := by
  obtain ⟨z,hz,rfl⟩ := f.plain_left ne
  exact ⟨_,hz,by cases first <;> simp [Seams.suffix,Seams.sepB,Seams.grant,Seams.outB]⟩

theorem avoid_cuts (h : ∀ x y, Cut i s x → Cut i t y → ¬Reading.Reads y x) :
    Avoid i s t := by
  constructor
  · rintro ⟨p,q,z,rfl,rfl,r⟩
    exact h _ _ (.marked ..) (.last ..) r.swap
  · rintro ⟨q,p,z,rfl,rfl,r⟩
    exact h _ _ (.last ..) (.marked ..) r

theorem different (e : A.datum.kind = B.datum.kind) :
    ¬Reading.Compatible (slotsA A) (slotsB B) := by
  intro h
  have t := ((Vertical.slots_iff A B).mp h).1
  rcases t with ⟨n,_,_⟩ | ⟨n,_,_⟩ <;> rw [e] at n <;> exact (Vertical.one_way n) n

/-- Every grant of a nonlast B, including the D header at a Q end. -/
theorem avoid_nonlast_pair (e : v = front (k m n) (pair A B t))
    (begins : Begins t) (marker : mark A = some i → A.datum.pos = .header)
    (same : A.datum.kind = B.datum.kind) (D : Label m n) (first prev : Bool) :
    Avoid i ((piece first D ++ tail (k m n) prev []) ++ v) (v.drop (k m n)) := by
  subst v
  have hv : front (k m n) (pair A B t) ≠ [] := by simp [front,pair_ne begins.ne]
  have drop : (front (k m n) (pair A B t)).drop (k m n) = pair A B t := by simp [front]
  rw [List.append_assoc,drop]
  apply avoid_cuts
  intro x y cx cy read
  obtain ⟨_,f,rfl⟩ := cx.piece_left (by simp [hv])
  obtain ⟨_,f₁,rfl⟩ := f.tail_left hv
  obtain ⟨_,g,rfl⟩ := f₁.front (pair_ne begins.ne)
  have hit := (Reading.Reads.runs (k m n)).append read
  rcases cy.pairEntry begins.ne marker with ⟨rfl,_⟩|⟨u,hu,rfl⟩
  · exact (Seams.Own.marked (.intended _)).reject (k_ge _ _) hit
  · exact (Seams.Own.nonlast (Vertical.slot_lengths A D) (Vertical.slot_lengths A B)
      (different same) (hu.neg begins) (.intended _)
      (g.visit begins.ne marker)).reject (k_ge _ _) hit

theorem avoid_nonlast (hv : (program M input i).Tail v) (D : Label m n) (first prev : Bool) :
    Avoid i ((piece first D ++ tail (k m n) prev []) ++ v) (v.drop (k m n)) := by
  obtain ⟨A,B,t,e,h⟩ := tail_pair hv
  exact avoid_nonlast_pair e h.begins h.marker h.same D first prev

end G3.Encoding

