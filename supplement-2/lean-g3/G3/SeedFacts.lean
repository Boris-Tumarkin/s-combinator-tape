import G3.InitialStrip

/- The distinguished terminal tag is reserved by the concrete
encoder. The first contraction of the actual S seed is unique. -/
namespace G3.Encoding
open Supply Lineage Packets
open Orbit (Machine Config)
open STape STape.Tm
variable {m n i : Nat} {M : Machine m n} {x : Config m n}

private theorem stamp_safe (a : Vertical.Label m n) :
    Sign.plus (some 9) ∉ stamp a := by
  unfold stamp mark
  cases a.datum.marked with
  | none => simp
  | some sym =>
    cases a.datum.old with
    | inr => simp
    | inl q =>
      have h : Machine.tag q sym ≠ 9 := by unfold Machine.tag; split <;> omega
      simp [Ne.symm h]

private theorem pair_safe (a b : Vertical.Label m n) {w : Word}
    (h : Sign.plus (some 9) ∉ w) : Sign.plus (some 9) ∉ pair a b w := by
  simp [pair,decorated,outA,grants,outB,stamp_safe,plain_miss,h]

private theorem head_safe (a : Vertical.Label m n) :
    Sign.plus (some 9) ∉ header a := by
  simp [header,grant,outB,tail,plain_miss]

theorem packet_safe (M : Machine m n) (p : PacketRows.Packet m n) :
    Sign.plus (some 9) ∉ packet M p := by
  apply pair_safe
  unfold finish
  split
  · cases p.2.2 <;>
      simp [dEnd,core,dFront,front,qEnd,qFront,plain_miss,head_safe]
  · simp [tail,plain_miss]

theorem ys_no_nine (M : Machine m n) (x : Config m n) (i : Nat) :
    ∀ y ∈ (program M x i).ys, Sign.plus (some 9) ∉ y := by
  intro _ h
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
  exact packet_safe _ p

theorem launch_no_nine (M : Machine m n) (x : Config m n) (i : Nat) :
    Sign.plus (some 9) ∉ (program M x i).launch := by
  have o : Sign.plus (some 9) ∉ opening M x := by
    intro e
    obtain ⟨p,_,h⟩ := List.mem_flatMap.mp e
    simp [front,packet_safe] at h
  have e : Sign.plus (some 9) ∉ firstEnd M x := by
    apply pair_safe
    simp [qEnd,core,qFront,plain_miss]
  simp only [Program.launch,program]
  rw [rest_eq]
  simp [padded,firstPart,secondPart,head_safe,front,e,o]

theorem end_no_nine (M : Machine m n) (x : Config m n) (i : Nat) :
    Sign.plus (some 9) ∉ (program M x i).endWord := by
  simp only [Program.endWord,front,program,List.mem_append]
  simp [terminal_miss]

def firstTick (M : Machine m n) (x : Config m n) : Tm :=
  let p := program M x 10
  let t := base p.d (menu p.d p.config.ys p.launch) (p.endWord ++ [.minus])
  G3.pair S t ⬝ G3.pair S t

theorem seed_root (M : Machine m n) (x : Config m n) :
    IStepAt [] (seed M x) (firstTick M x) :=
  Supply.seed_root _ (nMenu _ _ _) _

theorem seed_unique {p : List Bool} {u : Tm} (h : IStepAt p (seed M x) u) :
    p = [] ∧ u = firstTick M x :=
  Supply.seed_unique (nMenu _ _ _) h

end G3.Encoding

