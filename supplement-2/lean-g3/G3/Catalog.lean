import G3.Future
import G3.ShortGrant

/-!
# Common starts belong to the original spelling

An interior suffix inherits the exclusion for its own saved continuation.
For a surviving grant we also retain up to two preceding positive signs.
Terminal cases use the absence of the distinguished mark.
-/

namespace G3.Packets.Program
open Supply Exclude Lineage

structure Catalog (P : Program) (i : Nat) : Prop where
  header : ∀ w ∈ P.ys, ∀ v, P.Tail v →
    ¬ SuffixAccepts i (Lineage.writer P.d (front P.k w) ++ v)
  launch : ∀ v, P.Tail v → ¬ SuffixAccepts i (P.launch ++ v)
  body : ∀ {z w}, P.Body P.saved z w → ¬ SuffixAccepts i (w ++ P.future z)
  grant : ∀ {z w}, P.Grant P.saved z w → ∀ j, j ≤ 2 →
    ¬ SuffixAccepts i (padded j (front P.ell w) ++ P.future z)
  bare : ∀ {z w}, P.Grant P.saved z w → ¬ SuffixAccepts i (w ++ P.future z)

/-- The suffix of a long positive run has at least two actual unmarked
positives before its negative prelude, within one ordinary source. -/
def GrantSources (P : Program) : Prop :=
  ∀ w, P.ordinary w → ∃ u : Word,
    P.launch = u ++ padded 2 (front P.ell w) ∨
    ∃ y ∈ P.ys, Lineage.writer P.d (front P.k y) = u ++ padded 2 (front P.ell w)

variable {P : Program} {i : Nat} {x y z : Word}

private theorem extend (h : SuffixAccepts i x) (u : Word) : SuffixAccepts i (u ++ x) := by
  obtain ⟨a,b,rfl,h⟩ := h
  exact ⟨u ++ a,b,(List.append_assoc ..).symm,h⟩

private theorem unmarked (h : Sign.plus (some i) ∉ x) : ¬ SuffixAccepts i x := by
  rintro ⟨u,v,rfl,p,q,t,rfl,_,_⟩
  simp at h

private theorem extend_grant {j n : Nat} (hj : j ≤ 2)
    (h : SuffixAccepts i (padded j (front n x) ++ y)) :
    SuffixAccepts i (padded 2 (front n x) ++ y) := by
  have k := extend h (List.replicate (2-j) (Sign.plus none))
  unfold padded at k ⊢
  rw [← List.append_assoc,← List.append_assoc,List.replicate_append_replicate,
    Nat.sub_add_cancel hj] at k
  exact k

/-- Catalog reduction to the two whole-word exclusions, an occurrence
condition on ordinary grant remainders, and the terminal mark checks. -/
theorem Catalog.of_sources
    (header : ∀ w ∈ P.ys, ∀ v, P.Tail v →
      ¬ SuffixAccepts i (Lineage.writer P.d (front P.k w) ++ v))
    (launch : ∀ v, P.Tail v → ¬ SuffixAccepts i (P.launch ++ v))
    (sources : P.GrantSources)
    (final : ∀ w, P.final w → Sign.plus (some i) ∉ w)
    (terminal : Sign.plus (some i) ∉ P.E) : P.Catalog i := by
  have grant : ∀ {z w}, P.Grant P.saved z w → ∀ j, j ≤ 2 →
      ¬ SuffixAccepts i (padded j (front P.ell w) ++ P.future z) := by
    intro z w g j hj h
    rcases g with ⟨s,hw⟩ | ⟨rfl,hw⟩
    · have tail := P.future_tail z (noStop s)
      obtain ⟨u,src⟩ := sources w hw
      have big := extend (extend_grant hj h) u
      rw [← List.append_assoc] at big
      rcases src with e | ⟨y,mem,e⟩
      · rw [← e] at big
        exact launch _ tail big
      · rw [← e] at big
        exact header y mem _ tail big
    · apply unmarked _ h
      simp [padded,front,future_stop,final w hw]
  refine ⟨header,launch,?_,grant,?_⟩
  · intro z w b h
    rcases b with ⟨s,mem⟩ | ⟨rfl,rfl⟩
    · apply header w mem _ (P.future_tail z (noStop s))
      unfold Lineage.writer padded front
      simp only [List.append_assoc,List.cons_append]
      exact extend (extend (extend h (List.replicate P.k Sign.minus)) [Sign.minus])
        (List.replicate (negatives (front P.k w) + P.d + 2) (Sign.plus none))
    · apply unmarked _ h
      simp [future_stop,terminal]
  · intro z w g h
    apply grant g 0 (by decide)
    simpa [padded,front] using extend h (List.replicate P.ell Sign.minus)

end G3.Packets.Program

