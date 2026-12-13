import G3.RunOutput

/-!
# The complete input-output graph for deterministic two-stack programs

Neither the input nor its length is needed by the final-state function.
The launch width is used only to recover the numerical step label.
-/
namespace G3.Encoding
open STape STape.Tm PacketRows Orbit

variable {m n : Nat} {M : Machine m n} {x y : Config m n} {t : Tm}

private theorem forget_clock (a b : Nat) (p : Payload.Payload) :
    ((Payload.report m n a p).map (·.2.2.1)) =
    ((Payload.report m n b p).map (·.2.2.1)) := by
  unfold Payload.report
  split <;> rfl

theorem width_irrelevant (m n a b : Nat) (t : Tm) :
    output m n a t = output m n b t := by
  unfold output observe decodeHole
  cases findEvent 10 t with
  | none => rfl
  | some u =>
    simp only [Option.bind_some]
    exact forget_clock a b _

def answer (m n : Nat) (t : Tm) : Option (Config m n) := output m n 0 t

theorem answer_at (r : IRed (seed M x) t) :
    answer m n t = some y ↔ pattern t ∧ Result M x y := by
  rw [answer,width_irrelevant m n 0 (Vertical.width x),output_iff r,
    ← detects_spec,pattern_exact]

theorem answer_on_hit (r : IRed (seed M x) t) (hit : pattern t) :
    ∃ y, answer m n t = some y ∧ Result M x y := by
  have stop := (fixed_pattern M x).2.1.mpr ⟨t,r,hit⟩
  obtain ⟨s,h⟩ := stop
  have res : Result M x (Orbit.run M.step x s) := ⟨s,rfl,h⟩
  exact ⟨_,(answer_at r).mpr ⟨hit,res⟩,res⟩

theorem answer_ticks (M : Machine m n) (x y : Config m n) :
    Result M x y ↔ ∃ k, answer m n (ticks k (seed M x)) = some y := by
  rw [computes]
  exact exists_congr fun k => by rw [answer,width_irrelevant m n 0 (Vertical.width x)]

theorem answer_fair (M : Machine m n) (x y : Config m n)
    (r : IRun) (h : r.tree 0 = seed M x) (f : r.Fair) :
    Result M x y ↔ ∃ k, answer m n (r.tree k) = some y := by
  rw [computes_fair M x y r h f]
  exact exists_congr fun k => by rw [answer,width_irrelevant m n 0 (Vertical.width x)]

theorem answer_individual (M : Machine m n) (x y : Config m n) :
    Result M x y ↔ ∃ t, IRed (seed M x) t ∧ answer m n t = some y := by
  constructor
  · intro ok
    obtain ⟨k,q⟩ := (answer_ticks M x y).mp ok
    exact ⟨_,ired_ticks _ _,q⟩
  · rintro ⟨t,h,q⟩
    exact ((answer_at h).mp q).2

/-- The same fixed answer map works for every transition table and input
    of these finite dimensions. On any finite innermost history it returns
    precisely the halting configuration at a hit, and no other result. -/
theorem computes_exactly (M : Machine m n) (x : Config m n) :
    (∀ t, IRed (seed M x) t → ∀ y, answer m n t = some y ↔ pattern t ∧ Result M x y) ∧
    (∀ y, Result M x y ↔ ∃ k, answer m n (ticks k (seed M x)) = some y) ∧
    (∀ r : IRun, r.tree 0 = seed M x → r.Fair →
      ∀ y, Result M x y ↔ ∃ k, answer m n (r.tree k) = some y) := by
  exact ⟨fun _ r _ => answer_at r,answer_ticks M x,fun r h f y => answer_fair M x y r h f⟩

end G3.Encoding
