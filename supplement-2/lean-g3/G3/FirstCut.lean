import G3.Live
namespace G3.Packets
open Supply Lineage

variable {i n j : Nat} {w x y u v : Word}

/-- Whichever reader reaches the next packet first, the opposite
    reader has consumed a prefix of the same original word. -/
def Cut (i : Nat) (w v : Word) :=
  ∃ p r, w = p ++ r ∧ Reading.Reads (p.map bit) (w.map bit) ∧ ¬ Avoid i (r ++ v) v

theorem first_cut (h : Accepts i (w ++ v)) (ne : v ≠ []) : Cut i w v := by
  obtain ⟨a,b,z,ea,eb,h⟩ := h
  have tail : ∃ t, b = w ++ t ∧ v = t ++ [.minus] := by
    rcases List.append_eq_append_iff.mp eb with ⟨t,e,f⟩ | ⟨t,e,f⟩
    · exact ⟨t,e,f⟩
    · have len := congrArg List.length f
      simp at len
      have := List.length_pos_iff.mpr ne
      have : t = [] := List.length_eq_zero_iff.mp (by omega)
      subst t
      exact ⟨[],by simpa using e.symm,by simpa using f.symm⟩
  obtain ⟨t,rfl,et⟩ := tail
  rw [List.map_append] at h
  rcases List.append_eq_append_iff.mp ea with ⟨m,rfl,em⟩ | ⟨m,ew,em⟩
  · rw [List.map_append] at h
    rcases h.cut with ⟨p,r,f,l,d⟩ | ⟨p,r,f,l,d⟩
    · obtain ⟨p',r',ew,rfl,rfl⟩ := List.map_eq_append_iff.mp f
      refine ⟨p',r',ew,l.swap,fun bad => bad.2 ?_⟩
      exact ⟨m,r' ++ t,z,em,by rw [et,List.append_assoc],by rwa [List.map_append]⟩
    · obtain ⟨p',r',ew,rfl,rfl⟩ := List.map_eq_append_iff.mp f
      refine ⟨p',r',ew,l,fun bad => bad.1 ?_⟩
      exact ⟨r' ++ m,t,z,by rw [em,List.append_assoc],et,by rwa [List.map_append]⟩
  · obtain ⟨p,r,f,l,d⟩ := h.swap.cut_left
    obtain ⟨p',r',ep,rfl,rfl⟩ := List.map_eq_append_iff.mp f
    refine ⟨p',r' ++ m,by rw [ew,ep,List.append_assoc],l.swap,fun bad => bad.1 ?_⟩
    exact ⟨r',t,z,by rw [List.append_assoc,← em],et,d.swap⟩

private theorem last_pos {a b : Reading.Word} (h : Reading.Reads a b)
    (e : ∃ t, b = t ++ [false]) : ∃ u, a = u ++ [true] := by
  induction h with
  | nil => simp at e
  | @left a b h ih =>
    obtain ⟨u,rfl⟩ := ih e
    exact ⟨true :: u,rfl⟩
  | @right a b h ih =>
    obtain ⟨_ | ⟨s,t⟩,e⟩ := e
    · cases e
    · exact ih ⟨t,(List.cons.inj e).2⟩
  | @pair s a b h ih =>
    obtain ⟨_ | ⟨u,t⟩,e⟩ := e
    · have sb := (List.cons.inj e).1
      have eb := (List.cons.inj e).2
      cases s with
      | false => contradiction
      | true =>
        have all : ∀ x : Reading.Word, Reading.Reads x [] →
            true :: x = x ++ [true] := by
          intro x r
          induction x with
          | nil => rfl
          | cons t x ih =>
            cases r with
            | left r => exact congrArg (true :: ·) (ih r)
        subst b
        exact ⟨a,all a h⟩
    · obtain ⟨v,rfl⟩ := ih ⟨t,(List.cons.inj e).2⟩
      exact ⟨s :: v,rfl⟩

theorem Cut.paid (h : Cut i w v) (last : ∃ t, w = t ++ [.minus]) :
    ∃ r, Lineage.Return w r ∧ ¬ Avoid i (r ++ v) v := by
  obtain ⟨p,r,ew,b,bad⟩ := h
  obtain ⟨t,et⟩ := last
  obtain ⟨u,eu⟩ := last_pos b ⟨t.map bit,by rw [et,List.map_append]; rfl⟩
  obtain ⟨l,f,e,_,ef⟩ := List.map_eq_append_iff.mp eu
  have eq : ∃ j, f = [.plus j] := by
    cases f with
    | nil => cases ef
    | cons s f =>
      have n := congrArg List.length ef
      simp at n
      subst f
      cases s with
      | minus => cases ef
      | plus j => exact ⟨j,rfl⟩
  obtain ⟨j,rfl⟩ := eq
  subst p
  exact ⟨r,⟨[],l,j,ew,by rwa [ew] at b⟩,bad⟩

theorem suffix_step (h : SuffixAccepts i (w ++ v)) (ne : v ≠ [])
    (last : ∃ t, w = t ++ [.minus]) :
    SuffixAccepts i v ∨ ∃ r, Lineage.Return w r ∧ ¬ Avoid i (r ++ v) v := by
  obtain ⟨a,b,e,h⟩ := h
  rcases List.append_eq_append_iff.mp e with ⟨t,_,f⟩ | ⟨t,et,rfl⟩
  · exact .inl ⟨t,b,f,h⟩
  · cases t with
    | nil => exact .inl ⟨[],_,rfl,h⟩
    | cons u t =>
      have tail : ∃ q, u :: t = q ++ [.minus] := by
        obtain ⟨m,em⟩ := last
        rcases List.append_eq_append_iff.mp (et.symm.trans em) with
          ⟨q,_,f⟩ | ⟨q,_,f⟩
        · exact ⟨q,f⟩
        · have n := congrArg List.length f
          simp at n
          have : q = [] := List.length_eq_zero_iff.mp (by omega)
          subst q
          exact ⟨[],by simpa using f.symm⟩
      obtain ⟨r,⟨before,p,j,eq,read⟩,bad⟩ := (first_cut h ne).paid tail
      exact .inr ⟨r,⟨a ++ before,p,j,by simp only [et,eq,List.append_assoc],read⟩,bad⟩

end G3.Packets
