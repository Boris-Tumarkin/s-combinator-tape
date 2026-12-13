import G3.Certificate
import G3.Reading

/-! Link the exact generator and the finite check to the sign-reading theorems. -/

namespace G3.Certificate

open Reading

theorem build_paired (k seed : Nat) : Paired (build k seed) := by
  induction k generalizing seed with
  | zero => exact Paired.cons false .nil
  | succ k ih =>
    rw [build]
    exact Paired.cons _ (ih _)

theorem lock_spec (seed : Nat) : Lock (lock seed) :=
  ⟨Paired.cons true (build_paired 2998 seed),length_lock seed⟩

private theorem window_unique {l : List Address}
    (h : l.Pairwise (fun a b => window a ≠ window b))
    {a b : Address} (ha : a ∈ l) (hb : b ∈ l) (e : window a = window b) :
    a = b := by
  induction l with
  | nil => simp at ha
  | cons c l ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exact (first _ hb' e).elim
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact (first _ ha' e.symm).elim
      · exact ih rest ha' hb'

private theorem factor {w a u c : Word} (m : w ∈ locks)
    (e : w = a ++ u ++ c) (l : u.length = 128) :
    (w,a.length) ∈ addresses ∧ window (w,a.length) = u := by
  constructor
  · refine List.mem_flatMap.mpr ⟨w,m,List.mem_map.mpr ⟨a.length,?_,rfl⟩⟩
    rw [List.mem_range,e,List.length_append,List.length_append,l]
    omega
  · change ((w.drop a.length).take 128) = u
    rw [e,List.append_assoc,List.drop_left,← l,List.take_left]

/-- Successful execution of the Boolean checker suffices for every instance
of the factor hypothesis used by the reading proof. -/
theorem checked_separated (ok : checked) {x y : Word}
    (hx : x ∈ locks) (hy : bar y ∈ locks) : Separated x y := by
  intro a b u c d ex ey l
  obtain ⟨addrX,winX⟩ := factor hx ex l
  have eb : bar y = bar b ++ u ++ bar d := by simp [ey]
  obtain ⟨addrY,winY⟩ := factor hy eb l
  have eq := window_unique (separation ok) addrX addrY (winX.trans winY.symm)
  obtain ⟨words,offset⟩ := Prod.mk.inj eq
  exact ⟨by rw [words,bar_bar],by simpa using offset⟩

theorem plain_separated (ok : checked) {x y : Word}
    (hx : x ∈ plain) (hy : y ∈ plain) : Separated x (bar y) := by
  apply checked_separated ok
  · exact List.mem_append_left _ hx
  · rw [bar_bar]
    exact List.mem_append_left _ hy

theorem first_lock_distinct : lock 1 ≠ lock 3 := by
  intro h
  have diff : (lock 1).take 5 ≠ (lock 3).take 5 := by decide
  exact diff (congrArg (List.take 5) h)

private theorem first_mem {j : Nat} (h : j = 1 ∨ j = 3) : lock j ∈ plain := by
  rcases h with rfl | rfl
  · exact .head _
  · exact .tail _ (.tail _ (.head _))

private theorem first_eq {j k : Nat} (hj : j = 1 ∨ j = 3) (hk : k = 1 ∨ k = 3) :
    bar (lock k) = bar (lock j) ↔ k = j := by
  constructor
  · intro h
    have e : lock k = lock j := by simpa using congrArg bar h
    rcases hj with rfl | rfl <;> rcases hk with rfl | rfl
    · rfl
    · exact (first_lock_distinct e.symm).elim
    · exact (first_lock_distinct e).elim
    · rfl
  · rintro rfl
    rfl

/-- Exact token theorem for the three generated locks. The outgoing runs
can occur in either orientation by choosing the corresponding protection. -/
theorem checked_token_iff (ok : checked) (L : Nat) (mark : Bool) {j k : Nat}
    (hj : j = 1 ∨ j = 3) (hk : k = 1 ∨ k = 3)
    {ss ts c d : Word} (len : ss.length = ts.length) (stop : Protected c d) :
    Reads (preA L mark ++ (lock j ++ (slots (lock 2) ss ++ c)))
          (preB L ++ (bar (lock k) ++ (slots (bar (lock 2)) ts ++ d))) ↔
      k = j ∧ Compatible ss ts ∧ Reads c d := by
  have h : lock 2 ∈ plain := .tail _ (.head _)
  rw [Reads.token_iff L mark (lock_spec j) (lock_spec k).complement
      (plain_separated ok (first_mem hj) (first_mem hk))
      (lock_spec 2) (plain_separated ok h h) len stop,first_eq hj hk]

/-- A complete real-body comparison using J, H and the finite table of
allowed label pairs. The conclusion resumes immediately after the outgoing
runs. Neither tail has a length or shape restriction beyond the next N. -/
theorem checked_vertical_iff (ok : checked) {α β : Type} [DecidableEq α]
    {labels : List α} {x : α} (hx : x ∈ labels) (allowed : α → β → Bool) (y : β)
    (L : Nat) (mark flag : Bool) (pad : Word) (r : Nat) (hr : 0 < r) (c d : Word) :
    Reads (preA L mark ++ (lock 1 ++ (slots (lock 2)
            (Coding.rowA labels x flag pad.length) ++ (run r N ++ c))))
          (preB L ++ (bar (lock 1) ++ (slots (bar (lock 2))
            (Coding.rowB labels allowed y pad) ++ (run r P ++ N :: d)))) ↔
      allowed x y = true ∧ Reads c (N :: d) := by
  rw [checked_token_iff ok L mark (j := 1) (k := 1) (.inl rfl) (.inl rfl)
      (Coding.same_length labels allowed x y flag pad) (protected_runs r hr c d),
      Coding.compatible_iff hx, Reads.runs_iff]
  simp

end G3.Certificate
