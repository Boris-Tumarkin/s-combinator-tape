import G3.ParseWords
import G3.Closing

namespace G3.Encoding.Parse
open Supply PacketRows
open Packets (Program front)
open Orbit (Machine Config)

variable {m n i : Nat} {M : Machine m n} {x : Config m n} {v : Word}

theorem next_ok (M : Machine m n) (x : Config m n) : HeaderOK M (some (nextHead M x)) := by
  have h := Vertical.SlotHistory.fits_later (Vertical.initial_fit M x) .launch
  have r : Vertical.roleA (Vertical.SlotHistory.second M x).head.kind 0 = false := by
    change Vertical.roleA .S 0 = false
    decide
  exact ⟨token_legal h.valid _ (i := 0) (Nat.succ_pos _),
    (token_role h.valid _ (i := 0) (Nat.succ_pos _)).trans r,rfl⟩

theorem next_advance (M : Machine m n) (x : Config m n) (c : Chunk m n) :
    Advances (launch M x) (c.strip (some (nextHead M x))) := .launch

private theorem build_stream {ps : List (Packet m n)} (p : Packet m n) :
    stream M (p :: ps) = front (k m n) (packet M p) ++ stream M ps := by
  rw [stream,stream,blocks,List.flatMap_cons,List.append_assoc]
  rfl

set_option maxRecDepth 4000 in
theorem tail_stream (h : (program M x i).Tail v) : ∃ xs, ValidList M xs ∧ v = stream M xs := by
  induction h with
  | last => exact ⟨[],fun _ t => by contradiction,rfl⟩
  | @more w v t _ ih =>
    obtain ⟨xs,ok,rfl⟩ := ih
    obtain ⟨p,mem,rfl⟩ := List.mem_map.mp (show w ∈ (palette M).map (packet M) from t)
    refine ⟨p::xs,?_,(build_stream p).symm⟩
    intro q g
    rcases List.mem_cons.mp g with rfl|m
    · exact mem_palette.mp mem
    · exact ok _ m

private theorem proposal_tail {p : Program} {ys : List Word}
    (h : ∀ w ∈ ys, w ∈ p.config.ys) : p.Tail (ys.flatten ++ (p.endWord ++ [.minus])) := by
  induction ys with
  | nil => exact .last
  | cons w ys ih =>
    obtain ⟨y,t,rfl⟩ := List.mem_map.mp (h w (.head _))
    rw [List.flatten_cons,List.append_assoc]
    exact .more t (ih (fun _ z => h _ (.tail _ z)))

theorem proposal_stream (p : Proposal i (program M x i).config.ys (program M x i).launch
    (program M x i).endWord) :
    ∃ xs, ValidList M xs ∧ Accepts i ((program M x i).launch ++ stream M xs) := by
  obtain ⟨ys,mem,h⟩ := p
  obtain ⟨xs,a,b⟩ := tail_stream (proposal_tail mem)
  exact ⟨xs,a,by rw [← b]; exact h⟩

end G3.Encoding.Parse
