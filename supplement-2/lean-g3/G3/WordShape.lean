import G3.Live
import G3.Catalog

/-!
# A word grammar for the layout checks

Short pieces may carry arbitrary tags, and each ends at a negative.
A grant consists of ordinary positives, a negative prelude and a
specified remainder. Taking signed suffixes preserves the grammar.
-/

namespace G3.Packets.Program
open Lineage Supply Exclude

variable {P : Program} {B : Word → Prop} {w u v : Word} {a k n i : Nat}

/-- B classifies the actual remainders permitted after a grant. -/
inductive Pattern (P : Program) (B : Word → Prop) : Word → Prop where
  | nil : Pattern P B []
  | short {x y : Word} : x.length < P.a → Pattern P B y →
      Pattern P B (x ++ .minus :: y)
  | grant {n : Nat} {y : Word} : n ≤ P.a + P.k → B y → Pattern P B y →
      Pattern P B (padded n (front P.ell y))

theorem a_pos (P : Program) : 0 < P.a := by unfold a k; omega

theorem Pattern.fronts (h : P.Pattern B w) (n : Nat) : P.Pattern B (front n w) := by
  induction n with
  | zero => exact h
  | succ n ih => exact .short (x := []) P.a_pos ih

theorem Pattern.strip {s : Sign} (h : P.Pattern B (s :: w)) : P.Pattern B w := by
  generalize e : s :: w = t at h
  cases h with
  | nil => cases e
  | @short x y size rest =>
    cases x with
    | nil => cases e; exact rest
    | cons a x =>
      cases e
      exact .short (x := x) (by simp at size; omega) rest
  | @grant n y size ok rest =>
    cases n with
    | zero => cases e; exact rest.fronts (P.g+5)
    | succ n =>
      cases e
      exact .grant (n := n) (by omega) ok rest

theorem Pattern.suffix (h : P.Pattern B (u ++ v)) : P.Pattern B v := by
  induction u with
  | nil => exact h
  | cons _ _ ih => exact ih h.strip

private theorem stops_append {x y : Word} (h : Stops (x ++ y)) : Stops x := by
  rintro j r rfl
  exact h j _ rfl

/-- Any nonempty positive block meeting a delimiter would contain a
negative. Thus a maximal run lies wholly on one side. -/
private theorem delimit (ha : 0 < a) (tail : Grants a k v B)
    (here : ∀ l t r : Word, u = l ++ (t ++ r) → Stops l.reverse →
      Stops (r ++ (.minus :: v)) → t.map bit = Reading.run t.length true →
      a ≤ t.length → t.length ≤ a+k ∧ t = List.replicate t.length (.plus none) ∧
        B (r ++ (.minus :: v))) :
    Grants a k (u ++ (.minus :: v)) B := by
  intro l t r eq left right positive size
  have avoid : Sign.minus ∉ t := by
    intro bad
    have neg : false ∈ t.map bit := List.mem_map.mpr ⟨.minus,bad,rfl⟩
    rw [positive] at neg
    simp [Reading.run] at neg
  rcases List.append_eq_append_iff.mp eq with ⟨s,hl,e⟩ | ⟨s,hu,e⟩
  · cases s with
    | nil =>
      cases t with
      | nil => simp at size; omega
      | cons b t =>
        have := (List.cons.inj e).1
        subst b
        exact (avoid (.head _)).elim
    | cons b s =>
      rw [hl,List.reverse_append,List.reverse_cons] at left
      rw [List.append_assoc] at left
      exact tail s t r (List.cons.inj e).2 (stops_append left) right positive size
  · rcases List.append_eq_append_iff.mp e with ⟨q,hs,rfl⟩ | ⟨q,ht,eq⟩
    · rw [hs] at hu
      exact here l t q hu left right positive size
    · cases q with
      | nil =>
        rw [List.append_nil] at ht
        rw [← ht] at hu
        rw [← List.nil_append r] at right
        have := here l t [] (by simpa using hu) left (by simpa [eq] using right)
          positive size
        simpa [eq] using this
      | cons b q =>
        have := (List.cons.inj eq).1
        subst b
        exact (avoid (by rw [ht]; simp)).elim

private theorem prepend_short (ha : 0 < a) (tail : Grants a k v B) (size : u.length < a) :
    Grants a k (u ++ .minus :: v) B := by
  apply delimit ha tail
  rintro l t r rfl _ _ _ len
  simp at size
  omega

private theorem prepend_neg (ha : 0 < a) (h : Grants a k w B) (n : Nat) :
    Grants a k (front n w) B := by
  induction n with
  | zero => exact h
  | succ n ih => exact prepend_short (u := []) ha ih ha

private theorem empty_pad {r : Word}
    (h : Stops (List.replicate n (Sign.plus none) ++ r)) : n = 0 := by
  cases n with
  | zero => rfl
  | succ n => exact (h none _ rfl).elim

private theorem prepend_grant (ha : 0 < a) (tail : Grants a k w B)
    (size : n ≤ a+k) (ok : B (.minus :: w)) : Grants a k (padded n (.minus :: w)) B := by
  apply delimit ha tail
  intro l t r eq left right _ _
  obtain ⟨len,hl,htr⟩ := List.replicate_eq_append_iff.mp eq
  obtain ⟨_,ht,hr⟩ := List.replicate_eq_append_iff.mp htr.symm
  have ll : l.length = 0 := by
    have e := congrArg List.reverse hl
    rw [List.reverse_replicate] at e
    rw [e] at left
    apply empty_pad (r := [])
    simpa using left
  have rr : r.length = 0 := by
    have right' : Stops (List.replicate r.length (Sign.plus none) ++ .minus :: w) := by
      exact hr ▸ right
    exact empty_pad right'
  have hr' := List.length_eq_zero_iff.mp rr
  rw [List.length_append] at len
  exact ⟨by omega, ht, by simpa [hr'] using ok⟩

theorem Pattern.long {R : Word → Prop} (h : P.Pattern B w)
    (ok : ∀ y, B y → R (front P.ell y)) : Grants P.a P.k w R := by
  induction h with
  | nil =>
    intro l t r e _ _ _ size
    have := congrArg List.length e
    have := P.a_pos
    simp_all
  | short size _ ih => exact prepend_short P.a_pos ih size
  | grant size g _ ih =>
    exact prepend_grant P.a_pos (prepend_neg P.a_pos ih (P.g+5)) size (ok _ g)

/-- Word-level hypotheses only. The two occurrence checks refer to a
source before any compiler padding or saved continuation is attached. -/
structure WordShape (P : Program) (i : Nat) : Prop where
  big : P.m < negatives (.minus :: P.r)
  launch : P.Pattern P.ordinary (.minus :: P.r) ∧ Ending P.a (.minus :: P.r)
  packet : ∀ w ∈ P.ys, P.Pattern P.ordinary w ∧ Ending P.a w
  terminal : P.Pattern P.final (P.E ++ [.minus])
  ordinary : ∀ w, P.ordinary w → BFront i w ∧ Sign.plus none ∈ w ∧
    ∃ p, (.minus :: P.r) = p ++ padded 2 (front P.ell w) ∨
      ∃ y ∈ P.ys, y = p ++ padded 2 (front P.ell w)
  final : ∀ w, P.final w → BFront i w ∧ Sign.plus none ∈ w ∧
    ∃ p, P.E ++ [.minus] = p ++ w

variable {z : Data} {j : Nat}

private theorem end_suffix (h : Ending a (u ++ w)) (has : Sign.plus none ∈ w) :
    Ending a w := by
  obtain ⟨l,e⟩ := h
  rcases List.append_eq_append_iff.mp e with ⟨r,_,eq⟩ | ⟨r,_,eq⟩
  · exact ⟨r,eq⟩
  · have bad : Sign.plus none ∈ List.replicate a Sign.minus := by
      rw [eq]
      exact List.mem_append_right _ has
    simp at bad

private theorem Pattern.short_front (h : P.Pattern B w) (hj : j ≤ 2) :
    P.Pattern B (padded j (front P.ell w)) :=
  Pattern.short (x := List.replicate j (.plus none))
    (by simp [a,k]; omega) (h.fronts (P.g+5))

private theorem live_fit (s : P.saved z) (h : P.Pattern P.ordinary w) (last : Ending P.a w) :
    P.Fit z w :=
  ⟨fun _ => s,last.last P.a_pos,fun _ => last,
    h.long fun y g => ⟨y,.inl ⟨s,g⟩,rfl⟩⟩

private theorem final_fit (h : P.Pattern P.final w) (last : Ending 1 w) :
    P.Fit .stop w :=
  ⟨fun ne => (ne rfl).elim,last.last (by decide),fun ne => (ne rfl).elim,
    h.long fun y g => ⟨y,.inr ⟨rfl,g⟩,rfl⟩⟩

private theorem short_fit (s : P.saved z) (h : P.Pattern P.ordinary w)
    (last : Ending P.a w) (hj : j ≤ 2) :
    P.Fit z (padded j (front P.ell w)) :=
  live_fit s (h.short_front hj)
    ((last.prepend (List.replicate P.ell .minus)).prepend (List.replicate j (.plus none)))

theorem WordShape.sources (h : P.WordShape i) : P.GrantSources := by
  intro w hw
  obtain ⟨_,_,p,e⟩ := h.ordinary w hw
  rcases e with eq | ⟨y,mem,eq⟩
  · refine ⟨List.replicate P.m (.plus none) ++ p,.inl ?_⟩
    rw [Program.launch,padded,eq,List.append_assoc]
  · let prelude : Word :=
      List.replicate (negatives (front P.k y) + P.d + 2) (.plus none) ++
        .minus :: List.replicate P.k .minus
    refine ⟨prelude ++ p,.inr ⟨y,mem,?_⟩⟩
    have split : Lineage.writer P.d (front P.k y) = prelude ++ y := by
      simp [prelude,Lineage.writer,padded,front]
    exact split.trans ((congrArg (prelude ++ ·) eq).trans (List.append_assoc ..).symm)

theorem WordShape.ordinary_shape (h : P.WordShape i) (g : P.ordinary w) :
    P.Pattern P.ordinary w ∧ Ending P.a w := by
  obtain ⟨_,pos,p,e⟩ := h.ordinary _ g
  have cut : ∀ y, P.Pattern P.ordinary y ∧ Ending P.a y →
      y = p ++ padded 2 (front P.ell w) → P.Pattern P.ordinary w ∧ Ending P.a w := by
    rintro _ ⟨form,last⟩ rfl
    have h' : P.Pattern P.ordinary (front P.ell w) := form.suffix.suffix
    exact ⟨h'.suffix,end_suffix
      (end_suffix (end_suffix last (by simp [pos])) (by simp [pos])) pos⟩
  rcases e with e | ⟨y,hy,e⟩
  · exact cut _ h.launch e
  · exact cut _ (h.packet y hy) e

theorem WordShape.final_shape (h : P.WordShape i) (g : P.final w) :
    P.Pattern P.final w ∧ Ending 1 w := by
  obtain ⟨_,pos,p,e⟩ := h.final _ g
  have form := h.terminal
  have last : Ending 1 (P.E ++ [.minus]) := ⟨P.E,rfl⟩
  rw [e] at form last
  exact ⟨form.suffix,end_suffix last pos⟩

theorem WordShape.layout (h : P.WordShape i) : P.Layout i := by
  constructor
  · exact h.big
  · exact fun s => live_fit s h.launch.1 h.launch.2
  · intro z w s mem
    obtain ⟨form,last⟩ := h.packet _ mem
    exact live_fit s (form.fronts P.k) (last.prepend _)
  · rintro z w (⟨s,mem⟩ | ⟨rfl,rfl⟩)
    · exact live_fit s (h.packet _ mem).1 (h.packet _ mem).2
    · exact final_fit h.terminal ⟨P.E,rfl⟩
  · rintro z w (⟨s,g⟩ | ⟨rfl,g⟩)
    · exact live_fit s (h.ordinary_shape g).1 (h.ordinary_shape g).2
    · exact final_fit (h.final_shape g).1 (h.final_shape g).2
  · rintro z w (⟨s,g⟩ | ⟨rfl,g⟩) j hj
    · exact short_fit s (h.ordinary_shape g).1 (h.ordinary_shape g).2 hj
    · obtain ⟨form,last⟩ := h.final_shape g
      exact final_fit (form.short_front hj)
        ((last.prepend (List.replicate P.ell .minus)).prepend (List.replicate j (.plus none)))
  · rintro z w (⟨s,g⟩ | ⟨rfl,g⟩)
    · rcases (h.ordinary w g).1 with rfl | ⟨a,b,rfl,small,count,miss⟩
      · obtain ⟨u,eq⟩ := (h.ordinary_shape g).2
        have l := congrArg List.length eq
        simp [a,k] at l
        omega
      · exact .inr ⟨a,b ++ P.future z,List.append_assoc ..,small,count,miss⟩
    · rw [future_stop,List.append_nil]
      exact (h.final w g).1

end G3.Packets.Program
