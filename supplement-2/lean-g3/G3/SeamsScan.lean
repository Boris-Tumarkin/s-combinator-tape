import G3.Seams

/-! A cut calculus for the first long negative run in a row crossing.
It allows an arbitrary interleaving of the two prefixes. -/
namespace G3.Seams
open Reading
variable {k n i j : Nat} {a b c d p q w x y z : Word}

structure Demand (k : Nat) (w : Word) : Prop where
  negative : ∃ n t, 2*k ≤ n ∧ w = run n N ++ t
  full : ∀ {i y}, i ≤ 3*k → Payload y →
    Reads w (run i P ++ (preB (k-1) ++ y)) → i = 3*k

theorem Choice.demand (hk : 10 ≤ k) (ch : Choice k a x) :
    Demand k (run (2*k) N ++ x) :=
  ⟨⟨_,_,Nat.le_refl _,rfl⟩,fun hi py h => (ch.pay hk py hi h).1⟩

theorem long_demand (hk : 10 ≤ k) (a : Word) : Demand k (run (3*k) N ++ a) := by
  refine ⟨⟨3*k,a,by omega,rfl⟩,?_⟩
  intro i y hi _ h
  rw [preB_eq] at h
  obtain ⟨l,hl,_⟩ := negative_head (by omega) h
  omega

theorem tail_demand (hk : 10 ≤ k) (ch : Choice k a x) (first : Bool) :
    Demand k (tail k first x) := by
  cases first
  · exact long_demand hk _
  · exact ch.demand hk

theorem Demand.begins (hk : 0 < k) (h : Demand k w) :
    ∃ z, w = N :: z := by
  obtain ⟨n,z,hn,rfl⟩ := h.negative
  exact ⟨_,ncons (by omega) z⟩

/-- No reader can start paying a demand strictly inside this segment. -/
def Barrier (k : Nat) (w : Word) : Prop :=
  ∀ ⦃p q a b⦄, w = p ++ q → Demand k a → Reads a (q ++ b) → q = []

theorem Barrier.empty : Barrier k [] := by
  intro p q a b e _ _
  simpa using (List.append_eq_nil_iff.mp e.symm).2

theorem Barrier.append (x₀ : Barrier k x) (y₀ : Barrier k y) : Barrier k (x ++ y) := by
  intro p q a b e hn h
  rcases List.append_eq_append_iff.mp e with ⟨t,rfl,rfl⟩ | ⟨t,rfl,rfl⟩
  · exact y₀ rfl hn h
  · rw [List.append_assoc] at h
    have f := x₀ rfl hn h
    subst t
    exact y₀ (p := []) rfl hn h

theorem Barrier.short (small : x.length < 2*k) : Barrier k (x ++ [N]) := by
  intro p q a b e hn h
  rcases List.append_eq_append_iff.mp e with ⟨t,_,f⟩ | ⟨t,rfl,rfl⟩
  · cases t with
    | nil =>
      simp only [List.nil_append] at f
      subst q
      obtain ⟨z,rfl⟩ := hn.begins (by omega)
      change Reads (false :: _) (false :: _) at h
      cases h
    | cons s t => exact (List.append_eq_nil_iff.mp (List.cons.inj f).2.symm).2
  · obtain ⟨n,z,hn,rfl⟩ := hn.negative
    rw [List.length_append] at small
    rw [List.append_assoc] at h
    rcases h.cut with ⟨u,v,rfl,r,_⟩ | ⟨u,v,f,r,g⟩
    · have used := enough r
      rw [List.length_append] at small
      have := List.count_le_length (a := P) (l := u)
      rw [List.count_replicate_self] at used
      omega
    · obtain ⟨len,_,ev⟩ := List.replicate_eq_append_iff.mp f
      have used := enough r
      have := List.count_le_length (a := P) (l := t)
      have eu := (List.replicate_eq_append_iff.mp f).2.1
      rw [eu,List.count_replicate_self] at used
      have hv : 0 < v.length := by omega
      rw [ev,ncons hv] at g
      change Reads (false :: _) (false :: _) at g
      cases g

theorem Barrier.neg (hk : 0 < k) (n : Nat) : Barrier k (run n N) := by
  induction n with
  | zero => exact empty
  | succ n ih =>
    rw [show run (n+1) N = run n N ++ [N] from (Reads.run_add n 1 N).symm]
    exact ih.append (short (x := []) (by simp; omega))

theorem Barrier.before_neg (small : x.length < 2*k) (hn : 0 < n) :
    Barrier k (x ++ run n N) := by
  cases n with
  | zero => omega
  | succ n =>
    have h := append (short small) (neg (by omega) n)
    simpa [run,List.replicate_succ] using h

/-- A successful comparison whose partner is at a cut in x certifies
C for its consumed prefix and its exact remaining word, including b. -/
def Scan (k : Nat) (x b : Word) (C : Word → Word → Prop) : Prop :=
  ∀ ⦃p q a⦄, x = p ++ q → Demand k a → Reads a (q ++ b) → C p (q ++ b)

namespace Scan
variable {C : Word → Word → Prop}

theorem free (bx : Barrier k x)
    (s : Scan k y b (fun p q => C (x ++ p) q)) : Scan k (x ++ y) b C := by
  intro p q a e hn h
  rcases List.append_eq_append_iff.mp e with ⟨t,rfl,rfl⟩ | ⟨t,rfl,rfl⟩
  · exact s rfl hn h
  · rw [List.append_assoc] at h
    have f := bx rfl hn h
    subst t
    simpa using s (p := []) rfl hn h

theorem grant (e : x ++ b = preB (k-1) ++ y) (py : Payload y)
    (hit : C [] (G3.Seams.grant k y))
    (s : Scan k x b (fun p q => C (run (3*k) P ++ p) q)) :
    Scan k (run (3*k) P ++ x) b C := by
  intro p q a eq hn h
  rcases List.append_eq_append_iff.mp eq with ⟨t,rfl,rfl⟩ | ⟨t,f,rfl⟩
  · exact s rfl hn h
  · obtain ⟨len,_,et⟩ := List.replicate_eq_append_iff.mp f
    rw [List.append_assoc,e] at h ⊢
    rw [et] at h
    have full := hn.full (by omega) py h
    have ep : p = [] := List.length_eq_zero_iff.mp (by omega)
    rw [ep,et,full]
    exact hit

theorem last (hk : 0 < k) (bx : Barrier k x) (hb : b = [] ∨ ∃ z, b = N :: z) :
    Scan k x b C := by
  intro p q a e hn h
  have eq := bx e hn h
  subst q
  obtain ⟨z,rfl⟩ := hn.begins hk
  rcases hb with rfl | ⟨w,rfl⟩
  · change Reads (false :: _) [] at h
    cases h
  · change Reads (false :: _) (false :: _) at h
    cases h

theorem fence (hk : 0 < k) (small : x.length < 2*k) (hb : Demand k b) :
    Scan k x b C := by
  obtain ⟨z,rfl⟩ := hb.begins hk
  intro p q a e hn h
  have f : x ++ [N] = p ++ (q ++ [N]) := by simp [e]
  have g : Reads a ((q ++ [N]) ++ z) := by simpa using h
  have impossible := Barrier.short small f hn g
  simp at impossible

end Scan

theorem reverse (h : Reads x y) : Reads x.reverse y.reverse := by
  induction h with
  | nil => exact .nil
  | left _ ih => simpa using ih.append (.left .nil)
  | right _ ih => simpa using ih.append (.right .nil)
  | pair s _ ih => simpa using ih.append (.pair s .nil)

/-- The cut just before the second extra grant is impossible. Its last
r+1 negatives would face r positives and a negative, in reverse. -/
theorem overdrawn (a b : Word) (r : Nat) :
    ¬Reads ((a ++ [N]) ++ run r P) (b ++ run (r+1) N) := by
  intro h
  have h' := reverse h.swap
  simp only [List.reverse_append,List.reverse_replicate,List.reverse_singleton,
    List.cons_append,List.nil_append,run] at h'
  obtain ⟨l,hl,_⟩ := Reads.grant h'
  omega

end G3.Seams

