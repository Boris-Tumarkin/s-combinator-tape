import G3.LockCheck

/-!
# Unconditional lock comparisons

The numbers read back from the keys, in the exact order used in the
original certificate, are 0, …, 35237. Thus the keys are distinct.
The proof also checks the separate exclusion of period two.
-/
namespace G3.Certificate
open Reading

namespace Finite

private theorem pack_acc (w : Word) (n : Nat) :
    w.foldl addBit n = 2^w.length*n + pack w := by
  induction w generalizing n with
  | nil => simp [pack]
  | cons b w ih =>
    change w.foldl addBit (addBit n b) =
      2^(w.length+1)*n + w.foldl addBit (addBit 0 b)
    rw [ih, ih, Nat.pow_succ]
    simp only [addBit, Nat.mul_add, Nat.mul_assoc, Nat.mul_zero, Nat.zero_add, Nat.add_assoc]

private theorem pack_append (x y : Word) :
    pack (x ++ y) = 2^y.length * pack x + pack y := by
  unfold pack
  rw [List.foldl_append]
  exact pack_acc y _

private theorem pack_bound (w : Word) : pack w < 2^w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    change w.foldl addBit (addBit 0 b) < 2^(w.length+1)
    rw [pack_acc, Nat.pow_succ]
    cases b <;> simp [addBit] <;> omega

private theorem pack_take (w : Word) (i : Nat) :
    pack (w.take i) = pack w >>> (w.length - i) := by
  have eq := congrArg pack (List.take_append_drop i w)
  rw [pack_append, Nat.add_comm] at eq
  rw [Nat.shiftRight_eq_div_pow, ← eq, ← List.length_drop,
      Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
      Nat.div_eq_of_lt (pack_bound _), Nat.zero_add]

private theorem pack_drop (w : Word) (i : Nat) :
    pack (w.drop i) = pack w % 2^(w.length - i) := by
  have eq := congrArg pack (List.take_append_drop i w)
  rw [pack_append] at eq
  rw [← eq, ← List.length_drop, Nat.mul_add_mod, Nat.mod_eq_of_lt (pack_bound _)]

private theorem key_bits {w : Word} (len : w.length = 6000) {i : Nat} (lt : i < 5873) :
    key (w,i) = (pack w >>> (5872-i)) % 2^128 := by
  let x := w.take i
  let y := (w.drop i).take 128
  let z := (w.drop i).drop 128
  have eq : (x ++ y) ++ z = w := by
    rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
  have hy : y.length = 128 := by simp [y, len]; omega
  have hz : z.length = 5872 - i := by simp [z, len]
  have e := congrArg pack eq
  rw [pack_append, pack_append, Nat.add_comm] at e
  change pack y = _
  rw [Nat.shiftRight_eq_div_pow, ← e, ← hz, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
      Nat.div_eq_of_lt (pack_bound _), Nat.zero_add, ← hy, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (pack_bound _)]

private theorem verify_at {base bits n i : Nat}
    (h : verify base bits n) (lt : i < n) :
    let k := (bits >>> (5872-i)) % 2^128
    decodeKey k = base+i ∧ (k >>> 2) ≠ k % 2^126 := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [verify, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
    by_cases e : i = n
    · subst i
      exact h.1
    · exact ih h.2 (by omega)

private theorem letter {w : Word} {base i : Nat} (len : w.length = 6000)
    (ok : verify base (pack w) 5873) (lt : i < 5873) :
    decodeKey (key (w,i)) = base+i ∧ notPeriodic (w,i) := by
  have h : decodeKey (key (w,i)) = base+i ∧
      (key (w,i) >>> 2) ≠ key (w,i) % 2^126 := by
    rw [key_bits len lt]
    exact verify_at ok lt
  refine ⟨h.1, ?_⟩
  have size : (window (w,i)).length = 128 := by simp [window, len]; omega
  apply bne_iff_ne.mpr
  intro same
  have p := congrArg pack same
  rw [pack_take, pack_drop, size] at p
  exact h.2 p

/-- Contiguous address numbers, starting at a specified base. -/
structure Batch (ws : List Word) (base count : Nat) : Prop where
  decoded : (ws.flatMap positions).map (decodeKey ∘ key) = List.range' base count
  aperiodic : ∀ p ∈ ws.flatMap positions, notPeriodic p

theorem Batch.nil (base : Nat) : Batch [] base 0 := by
  constructor <;> simp

theorem Batch.cons {base n : Nat} {w : Word} {ws : List Word}
    (len : w.length = 6000) (ok : verify base (pack w) 5873)
    (rest : Batch ws (base+5873) n) : Batch (w::ws) base (5873+n) := by
  constructor
  · have one : (positions w).map (decodeKey ∘ key) = List.range' base 5873 := by
      unfold positions
      rw [len, List.map_map, List.range'_eq_map_range]
      exact List.map_congr_left fun i hi => (letter len ok (List.mem_range.mp hi)).1
    rw [List.flatMap_cons, List.map_append, one, rest.decoded, List.range'_append_1]
  · intro p hp
    rw [List.flatMap_cons] at hp
    rcases List.mem_append.mp hp with hp | hp
    · unfold positions at hp
      rw [len] at hp
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      exact (letter len ok (List.mem_range.mp hi)).2
    · exact rest.aperiodic p hp

theorem all_locks : Batch locks 0 35238 :=
  Batch.cons (length_lock 1) verify0 <|
  Batch.cons (length_lock 2) verify1 <|
  Batch.cons (length_lock 3) verify2 <|
  Batch.cons (lock_spec 1).complement.size verify3 <|
  Batch.cons (lock_spec 2).complement.size verify4 <|
  Batch.cons (lock_spec 3).complement.size verify5 <|
  Batch.nil 35238

private theorem unique_complete (xs : List Nat) (seen : Std.HashSet Nat)
    (d : xs.Nodup) (fresh : ∀ n ∈ xs, n ∉ seen) : unique xs seen := by
  induction xs generalizing seen with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨miss, d⟩ := List.nodup_cons.mp d
    have h := fresh a (.head _)
    rw [unique, ite_eq_right (fun f => h (Std.HashSet.contains_iff_mem.mp f))]
    apply ih _ d
    intro n hn hmem
    rcases Std.HashSet.mem_insert.mp hmem with he | he
    · rw [← beq_iff_eq.mp he] at hn
      exact miss hn
    · exact fresh n (.tail _ hn) he

theorem success : checked := by
  apply unique_complete
  · apply List.Pairwise.of_map decodeKey (S := (· ≠ ·)) (fun _ _ ne eq => ne (congrArg _ eq))
    rw [List.map_map, addresses, all_locks.decoded]
    exact List.nodup_range' _
  · exact fun _ _ => Std.HashSet.not_mem_empty

end Finite

/-- The original hash-set check succeeds for the six exact generated words. -/
theorem checked_true : checked := Finite.success

theorem no_period_two : ∀ p ∈ addresses, notPeriodic p := Finite.all_locks.aperiodic

theorem windows_distinct : addresses.Pairwise (fun a b => window a ≠ window b) :=
  separation checked_true

/-- Exact lock comparison, with no finite check as a hypothesis. -/
theorem token_iff (L : Nat) (mark : Bool) {j k : Nat}
    (hj : j = 1 ∨ j = 3) (hk : k = 1 ∨ k = 3)
    {ss ts c d : Word} (len : ss.length = ts.length) (stop : Protected c d) :
    Reads (preA L mark ++ (lock j ++ (slots (lock 2) ss ++ c)))
          (preB L ++ (bar (lock k) ++ (slots (bar (lock 2)) ts ++ d))) ↔
      k = j ∧ Compatible ss ts ∧ Reads c d :=
  checked_token_iff checked_true L mark hj hk len stop

/-- Vertical table lookup for the actual generated locks. -/
theorem vertical_iff {α β : Type} [DecidableEq α]
    {labels : List α} {x : α} (hx : x ∈ labels) (allowed : α → β → Bool) (y : β)
    (L : Nat) (mark flag : Bool) (pad : Word) (r : Nat) (hr : 0 < r) (c d : Word) :
    Reads (preA L mark ++ (lock 1 ++ (slots (lock 2)
            (Coding.rowA labels x flag pad.length) ++ (run r N ++ c))))
          (preB L ++ (bar (lock 1) ++ (slots (bar (lock 2))
            (Coding.rowB labels allowed y pad) ++ (run r P ++ N :: d)))) ↔
      allowed x y = true ∧ Reads c (N :: d) :=
  checked_vertical_iff checked_true hx allowed y L mark flag pad r hr c d

end G3.Certificate

