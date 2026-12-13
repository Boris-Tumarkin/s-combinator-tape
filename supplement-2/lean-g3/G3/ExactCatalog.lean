import G3.ExactJoint

namespace G3.WithTail
open Supply Exclude Lineage Packets
open Packets.Program (noStop)

variable {P : Program} {i j n : Nat} {x y z : Word} {target : Reading.Word}

structure Catalog (P : Program) (i : Nat) (target : Reading.Word) : Prop where
  header : ∀ w ∈ P.ys, ∀ v, P.Tail v →
    ClearSuffix i target (Lineage.writer P.d (front P.k w) ++ v)
  launch : ∀ v, P.Tail v → ClearSuffix i target (P.launch ++ v)
  body : ∀ {z w}, P.Body P.saved z w → ClearSuffix i target (w ++ P.future z)
  grant : ∀ {z w}, P.Grant P.saved z w → ∀ j, j ≤ 2 →
    ClearSuffix i target (padded j (front P.ell w) ++ P.future z)
  bare : ∀ {z w}, P.Grant P.saved z w → ClearSuffix i target (w ++ P.future z)



theorem add_pad (h : Selected i target (padded j x)) (le : j ≤ n) :
    Selected i target (padded n x) := by
  have aux : ∀ m, Selected i target (padded m x) → Selected i target (padded (m+1) x) := by
    rintro m ⟨a,b,z,u,v,r,e⟩
    exact ⟨.plus none :: a,.plus none :: b,z,congrArg (Sign.plus none :: ·) u,
      congrArg (Sign.plus none :: ·) v,.left (.right r),e⟩
  induction le with
  | refl => exact h
  | step _ ih => exact aux _ ih

theorem from_pad (miss : ¬ Selected i target (padded n x)) (h : ClearSuffix i target x) :
    ClearSuffix i target (padded n x) := by
  rintro a b e hit
  rcases List.append_eq_append_iff.mp e with ⟨t,_,f⟩ | ⟨t,et,rfl⟩
  · exact h t b f hit
  · obtain ⟨len,_,eq⟩ := List.replicate_eq_append_iff.mp et
    rw [eq] at hit
    exact miss (add_pad (j := t.length) hit (by omega))

theorem unmarked (h : Sign.plus (some i) ∉ x) : ClearSuffix i target x := by
  rintro a b rfl ⟨u,v,z,rfl,_,_,_⟩
  simp at h

theorem restrict_grant (hj : j ≤ 2)
    (h : ClearSuffix i target (padded 2 (front n x) ++ y)) :
    ClearSuffix i target (padded j (front n x) ++ y) := by
  apply ClearSuffix.drop (a := List.replicate (2-j) (Sign.plus none))
  unfold padded
  rw [← List.append_assoc,← List.append_assoc,List.replicate_append_replicate,
    Nat.sub_add_cancel hj]
  exact h

theorem sources (c : P.Checks i)
    (miss : ∀ v, P.Tail v → ¬ Selected i target (P.launch ++ v)) :
    Catalog P i target := by
  have launch : ∀ v, P.Tail v → ClearSuffix i target (P.launch ++ v) := by
    intro v t
    have eq : P.launch ++ v = padded P.m ((.minus :: P.r) ++ v) := by
      simp [Program.launch,padded]
    have h := miss v t
    rw [eq] at h ⊢
    exact from_pad h (clear_of_no (c.fixed _ t).reject)
  have header : ∀ w ∈ P.ys, ∀ v, P.Tail v →
      ClearSuffix i target (Lineage.writer P.d (front P.k w) ++ v) :=
    fun _ mem _ t => clear_of_no (c.no_writer mem t)
  have grant : ∀ {z w}, P.Grant P.saved z w → ∀ j, j ≤ 2 →
      ClearSuffix i target (padded j (front P.ell w) ++ P.future z) := by
    intro z w g j hj
    rcases g with ⟨s,hw⟩ | ⟨rfl,hw⟩
    · have tail := P.future_tail z (noStop s)
      obtain ⟨u,src⟩ := c.shape.sources w hw
      apply restrict_grant hj
      apply ClearSuffix.drop (a := u)
      rw [← List.append_assoc]
      rcases src with e | ⟨y,mem,e⟩
      · rw [← e]
        exact launch _ tail
      · rw [← e]
        exact header y mem _ tail
    · apply unmarked
      simp [padded,front,Program.future_stop,c.final w hw]
  refine ⟨header,launch,?_,grant,?_⟩
  · intro z w b
    rcases b with ⟨s,mem⟩ | ⟨rfl,rfl⟩
    · have h := header w mem _ (P.future_tail z (noStop s))
      unfold Lineage.writer padded front at h
      simp only [List.append_assoc,List.cons_append] at h
      exact ClearSuffix.drop (a := List.replicate P.k Sign.minus)
        (ClearSuffix.drop (a := [Sign.minus]) (ClearSuffix.drop h))
    · apply unmarked
      simp [Program.future_stop,c.unmarked]
  · intro z w g
    have h := grant g 0 (by decide)
    simp only [padded,List.replicate_zero,List.nil_append,front,List.append_assoc] at h
    exact h.drop

end G3.WithTail
