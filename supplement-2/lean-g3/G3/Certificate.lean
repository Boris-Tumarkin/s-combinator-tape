import Std

/- Exact finite check of the six locks. The code works on lists of bits,
   not strings exported by the Python implementation. The kernel checks
   the implication from success to separation. The closed Boolean is
   executed separately in RunLocks.lean. -/
namespace G3.Certificate

abbrev Word := List Bool
abbrev Address := Word × Nat

def build : Nat → Nat → Word
  | 0, _ => [false,true]
  | k+1, seed =>
    let next := (1664525*seed + 1013904223) % (2^32)
    let p := decide (next ≥ 2^31)
    p :: (!p) :: build k next

def lock (seed : Nat) := true :: false :: build 2998 seed
def plain := [lock 1, lock 2, lock 3]
def locks := plain ++ plain.map (List.map Bool.not)

def positions (w : Word) : List Address :=
  (List.range (w.length - 127)).map (fun n => (w,n))

def addresses : List Address := locks.flatMap positions
def window (p : Address) : Word := (p.1.drop p.2).take 128
def key (p : Address) : Nat :=
  (window p).foldl (fun n b => 2*n + if b then 1 else 0) 0

def unique : List Nat → Std.HashSet Nat → Bool
  | [], _ => true
  | n::xs, seen =>
    if seen.contains n then false else unique xs (seen.insert n)

theorem unique_sound (xs : List Nat) (seen : Std.HashSet Nat) (h : unique xs seen) :
    xs.Nodup ∧ ∀ n ∈ xs, n ∉ seen := by
  induction xs generalizing seen with
  | nil => simp
  | cons a l ih =>
    simp only [unique] at h
    split at h
    · contradiction
    next miss =>
      obtain ⟨d,fresh⟩ := ih (seen.insert a) h
      refine ⟨List.nodup_cons.mpr ⟨?_,d⟩,?_⟩
      · exact fun ha => fresh a ha (Std.HashSet.mem_insert.mpr (.inl (by simp)))
      · intro n hn hmem
        rcases List.mem_cons.mp hn with rfl | hn
        · exact miss (Std.HashSet.contains_iff_mem.mpr hmem)
        · exact fresh n hn (Std.HashSet.mem_insert.mpr (.inr hmem))

def checked := unique (addresses.map key) ∅

theorem separation (h : checked) :
    addresses.Pairwise (fun a b => window a ≠ window b) := by
  have d := (unique_sound (addresses.map key) ∅ h).1
  apply List.Pairwise.of_map key (S := (· ≠ ·)) _ d
  intro a b ne same
  apply ne
  unfold key
  rw [same]

theorem length_build (n seed : Nat) : (build n seed).length = 2*n + 2 := by
  induction n generalizing seed with
  | zero => rfl
  | succ n ih => simp only [build,List.length_cons,ih]; omega

theorem length_lock (seed : Nat) : (lock seed).length = 6000 := by
  unfold lock
  simp only [List.length_cons,length_build]

def notPeriodic (p : Address) : Bool :=
  let u := window p
  u.take 126 != u.drop 2

end G3.Certificate
