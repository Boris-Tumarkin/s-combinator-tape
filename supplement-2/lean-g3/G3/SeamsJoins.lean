import G3.SeamsGlobal

/-! Combine the two successive vertical tests at each packet join.
A reading certifies the shared link even when no phase agreement across
the seam was assumed. -/
namespace G3.Seams
open Reading
open Vertical (Label Test slotsA slotsB color)
open Certificate (checked_true)
variable {k m n : Nat} {a b x : Word}

def nextA (k : Nat) (C : Label m n) (a : Word) : Word :=
  decorated k (color C.datum.kind) (outA k C.datum.marked.isSome (slotsA C) a)

/-- The two complete body comparisons on opposite sides of a seam. -/
theorem join_iff (hk : 6010 ≤ k) (A B C D : Label m n) (hb : startsN b)
    (ch : Choice k (nextA k C a) x) :
    Reads (outA k A.datum.marked.isSome (slotsA A) (grants k (outB k (slotsB B) b)))
      (preB (k-1) ++ outB k (slotsB D) (tail k (color D.datum.kind) x)) ↔
    Test A D ∧ x = run k N ++ nextA k C a ∧
    color C.datum.kind = color D.datum.kind ∧ Test C B ∧ Reads a b := by
  have hs : 10 ≤ k := by omega
  rw [token_iff hk A D (tail_starts hs _ _)]
  have seam := ordinary (y := outB k (slotsB B) b)
    checked_true hs outA_real outB_real ch (color D.datum.kind)
  apply and_congr_right
  intro _
  have flip : ∀ {u v : Word}, Reads u v ↔ Reads v u := ⟨Reads.swap,Reads.swap⟩
  rw [flip,seam,token_iff hk C B hb]
  rfl

theorem join_sound (hk : 6010 ≤ k) (A B C D : Label m n) (hb : startsN b)
    (ch : Choice k (nextA k C a) x) (packet : A.guess = B.guess) (cell : C.port ≠ none)
    (h : Reads (outA k A.datum.marked.isSome (slotsA A) (grants k (outB k (slotsB B) b)))
      (preB (k-1) ++ outB k (slotsB D) (tail k (color D.datum.kind) x))) :
    D.datum.kind = C.datum.kind ∧ D.port = C.port ∧
      x = run k N ++ nextA k C a ∧ Reads a b := by
  obtain ⟨t,eq,c,u,r⟩ := (join_iff hk A B C D hb ch).mp h
  obtain ⟨same,ports⟩ := Vertical.join_kind t u packet c.symm cell
  exact ⟨same,ports,eq,r⟩

/-- The terminal crossing leaves exactly the two observed signs outside
the reading, as required by the raw S detector. -/
theorem terminal_crossing {r : Nat} {z : Word} (hk : 6010 ≤ k)
    (hr : r < k) (hz : Body k z) (budget : z.count N + 3043 ≤ r)
    (ch : Choice k (decorated k false (preA (k-1) false)) x) (left : Bool) :
    Reads ((stem k z left ++ dFront k r) ++ (run (2*k) N ++ x))
      (stem k z (!left) ++ (qFront k r ++ grant k [])) ↔
    x = run k N ++ preA (k-1) false := by
  rw [extension_iff hk hr hz budget ch .stop left,List.append_nil]
  exact ⟨fun h => h.1,fun e => ⟨e,(Reads.runs _).swap.append (Reads.leading false)⟩⟩

end G3.Seams

