import G3.FirstCut
namespace G3.Packets
open Supply Lineage

variable {i n j : Nat} {x y : Word}

theorem neg_neg (nx : x ≠ []) (ny : y ≠ []) : Avoid i (.minus :: x) (.minus :: y) := by
  have single : ∀ {a b : Word}, b ≠ [] → ¬ AcceptsFrom i (.minus :: a) (.minus :: b) := by
    rintro a b ne ⟨_ | ⟨s,p⟩,_ | ⟨t,q⟩,z,e,f,h⟩
    · cases e
    · cases e
    · exact ne (List.cons.inj f).2
    · cases e; cases f; cases h
  exact ⟨single ny,single nx⟩

theorem pay_step (ny : y ≠ []) (alone : Avoid i x (.minus :: y)) (both : Avoid i x y) :
    Avoid i (.plus none :: x) (.minus :: y) := by
  constructor
  · rintro ⟨_ | ⟨s,p⟩,_ | ⟨t,q⟩,z,e,f,h⟩
    · cases e
    · cases e
    · exact ny (List.cons.inj f).2
    · cases e; cases f
      cases h with
      | left r => exact alone.1 ⟨p,.minus :: q,z,rfl,rfl,r⟩
      | pair _ r => exact both.1 ⟨p,q,z,rfl,rfl,r⟩
  · rintro ⟨_ | ⟨s,p⟩,_ | ⟨t,q⟩,z,e,f,h⟩
    · cases e
    · cases e
    · cases f
    · cases e; cases f
      cases h with
      | right r => exact alone.2 ⟨.minus :: p,q,z,rfl,rfl,r⟩
      | pair _ r => exact both.2 ⟨p,q,z,rfl,rfl,r⟩

theorem pay_le (nx : x ≠ []) (ny : y ≠ []) (b : j ≤ n)
    (full : j = n → Avoid i (.minus :: x) y) :
    Avoid i (padded j (.minus :: x)) (front n y) := by
  induction j generalizing n with
  | zero =>
    cases n with
    | zero => exact full rfl
    | succ n => exact neg_neg nx (by simp [ny])
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      exact pay_step (y := front n y) (by simp [front,ny])
        (ih (n := n+1) (by omega) (by intro e; omega))
        (ih (n := n) (by omega) (fun h => full (by omega)))

theorem add_pad (h : Accepts i (padded j x)) (le : j ≤ n) : Accepts i (padded n x) := by
  have aux : ∀ m, Accepts i (padded m x) → Accepts i (padded (m+1) x) := by
    rintro m ⟨a,b,z,u,v,r⟩
    exact ⟨.plus none :: a,.plus none :: b,z,congrArg (Sign.plus none :: ·) u,
      congrArg (Sign.plus none :: ·) v,.left (.right r)⟩
  induction le with
  | refl => exact h
  | step _ ih => exact aux _ ih

theorem from_pad (h : SuffixAccepts i (padded n x)) :
    Accepts i (padded n x) ∨ SuffixAccepts i x := by
  obtain ⟨a,b,e,h⟩ := h
  rcases List.append_eq_append_iff.mp e with ⟨t,_,f⟩ | ⟨t,et,rfl⟩
  · exact .inr ⟨t,b,f,h⟩
  · obtain ⟨len,_,eq⟩ := List.replicate_eq_append_iff.mp et
    rw [eq] at h
    exact .inl (add_pad (j := t.length) h (by omega))

end G3.Packets
