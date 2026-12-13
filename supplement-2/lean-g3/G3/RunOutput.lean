import G3.Collect
import G3.TrackDecode
import G3.TimeWitness
import G3.ExactPositive

/-!
# A decoder for every occurrence and exact-time completeness

All three functions below have only size parameters and a finite S
tree as inputs. In particular the transition table is unavailable.
-/
namespace G3.Encoding
open STape STape.Tm Supply WithTail PacketRows
open Orbit (Machine Config)
open Vertical (width)

abbrev Report (m n : Nat) := Nat × Nat × Config m n × Config m n

/-- The argument is the actual left hole of the matched event. -/
def decodeHole (m n d : Nat) (u : Tm) : Option (Report m n) :=
  Payload.report m n d (extract m n (walk u))

/-- The detector inspects the whole raw tree. The first occurrence suffices. -/
def observe (m n d i : Nat) (t : Tm) : Option (Report m n) :=
  (findEvent i t).bind (decodeHole m n d)

/-- Read the final control and both stacks, forgetting the observation time. -/
def output (m n d : Nat) (t : Tm) : Option (Config m n) :=
  (observe m n d 10 t).map (·.2.2.1)

variable {m n i : Nat} {M : Machine m n} {x : Config m n} {t u w : Tm}

theorem recover {z : Strip m n} (h : Last M x z) (mark : (z.atPos 0).head.mark = some i)
    (bits : walk u = (postMark M z).map bit) :
    let s := (z.width - width x - 4)/4
    let old := Orbit.run M.step x s
    decodeHole m n (width x) u = some (s,i,old,M.step old) ∧
      i = Machine.tag old.control (M.top old) := by
  rw [decodeHole,bits,extract_correct h]
  exact Payload.correct h mark

/-- All histories, all addresses, all event indices, both particular holes. -/
theorem decode_each (r : IRed (seed M x) t) (hit : Inside (event i u w) t) :
    ∃ s, let old := Orbit.run M.step x s
         decodeHole m n (width x) u = some (s,i,old,M.step old) ∧
           i = Machine.tag old.control (M.top old) := by
  obtain ⟨z,h,tag,bits⟩ := raw_payload r hit
  exact ⟨_,recover h tag bits⟩

/-- For every requested time, the SAME concrete event (including both
    hole contents) appears under parallel and all fair schedules. -/
theorem decode_every_time (M : Machine m n) (x : Config m n) (s : Nat) :
    let old := Orbit.run M.step x s
    let i := Machine.tag old.control (M.top old)
    ∃ u w, decodeHole m n (width x) u = some (s,i,old,M.step old) ∧
      (∃ t, IRed (seed M x) t ∧ Inside (event i u w) t) ∧
      (∃ k, Inside (event i u w) (ticks k (seed M x))) ∧
      (∀ r : IRun, r.tree 0 = seed M x → r.Fair →
         ∃ k, Inside (event i u w) (r.tree k)) := by
  intro old i
  obtain ⟨v,a,b,z,hv,ha,hb,read,h,mark,time⟩ := time_witness M x s
  obtain ⟨ys,mem,rfl⟩ := hv.words
  obtain ⟨u,w,bits,found⟩ := positive_schedules (P := program M x i) mem ha hb read
  have eq := (recover h mark bits).1
  rw [time] at eq
  exact ⟨u,w,eq,found⟩

theorem observe_hit (r : IRed (seed M x) t) (hit : Raw i t) :
    ∃ s, let old := Orbit.run M.step x s
         observe m n (width x) i t = some (s,i,old,M.step old) ∧
           i = Machine.tag old.control (M.top old) := by
  obtain ⟨u,e⟩ := (findEvent_iff i t).mpr hit
  obtain ⟨w,h⟩ := findEvent_sound e
  obtain ⟨s,k,j⟩ := decode_each r h
  refine ⟨s,?_,j⟩
  simp only [observe,e,Option.bind_some]
  exact k

/-- The halting configuration is absorbing. -/
theorem stable {a b : Nat} (le : a ≤ b)
    (h : (Orbit.run M.step x a).control.val = m) :
    Orbit.run M.step x b = Orbit.run M.step x a := by
  induction le with
  | refl => rfl
  | step _ ih => rw [Orbit.run,ih,Machine.step,ite_eq_left h]

def Result (M : Machine m n) (x y : Config m n) : Prop :=
  ∃ s, Orbit.run M.step x s = y ∧ y.control.val = m

theorem Result.unique {y z : Config m n} (a : Result M x y) (b : Result M x z) : y = z := by
  obtain ⟨u,rfl,h⟩ := a
  obtain ⟨v,rfl,k⟩ := b
  rcases Nat.le_total u v with l | l
  · exact (stable l h).symm
  · exact stable l k

/-- On every reachable term the output is exact whenever the detector fires. -/
theorem output_iff (r : IRed (seed M x) t) (y : Config m n) :
    output m n (width x) t = some y ↔ Raw 10 t ∧ Result M x y := by
  by_cases hit : Raw 10 t
  · obtain ⟨s,e,tag⟩ := observe_hit r hit
    have good : Result M x (Orbit.run M.step x s) :=
      ⟨s,rfl,(Machine.tag_ten ..).mp tag.symm⟩
    simp only [output,e,Option.map_some,Option.some.injEq]
    exact ⟨fun h => ⟨hit,h ▸ good⟩, fun h => good.unique h.2⟩
  · have empty : findEvent 10 t = none := by
      cases h : findEvent 10 t with
      | none => rfl
      | some u => exact (hit ((findEvent_iff 10 t).mp ⟨u,h⟩)).elim
    simp [output,observe,empty,hit]

theorem computes (M : Machine m n) (x y : Config m n) :
    Result M x y ↔ ∃ k, output m n (width x) (ticks k (seed M x)) = some y := by
  constructor
  · intro h
    have halt : Halts M x := by
      obtain ⟨s,e,h⟩ := h
      exact ⟨s,by rw [e,h]⟩
    obtain ⟨k,hk⟩ := (parallel M x).mp halt
    exact ⟨k,(output_iff (ired_ticks k _) y).mpr ⟨detects_spec.mp hk,h⟩⟩
  · rintro ⟨k,e⟩
    exact ((output_iff (ired_ticks k _) y).mp e).2

theorem computes_fair (M : Machine m n) (x y : Config m n)
    (r : IRun) (h : r.tree 0 = seed M x) (f : r.Fair) :
    Result M x y ↔ ∃ k, output m n (width x) (r.tree k) = some y := by
  have path : ∀ k, IRed (seed M x) (r.tree k) := by
    intro k
    rw [← h]
    exact r.ired_le (Nat.zero_le _)
  constructor
  · intro ok
    have halt : Halts M x := by
      obtain ⟨s,e,last⟩ := ok
      exact ⟨s,by rw [e,last]⟩
    obtain ⟨k,v⟩ := (every_fair M x).mp halt r h f
    exact ⟨k,(output_iff (path k) y).mpr ⟨detects_spec.mp v,ok⟩⟩
  · rintro ⟨k,e⟩
    exact ((output_iff (path k) y).mp e).2

end G3.Encoding
