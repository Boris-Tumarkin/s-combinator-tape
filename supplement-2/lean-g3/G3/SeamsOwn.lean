import G3.SeamsEnds
import G3.InsideGrant

/-! Every internal grant of a palette packet satisfies both compiler
exclusions against any of its own possible continuations. -/
namespace G3.Encoding
open Supply
open Packets (front Avoid)
open Vertical (roleA color)
open Orbit (Machine Config)
open PacketRows (Packet palette)
variable {m n i : Nat} {M : Machine m n} {input : Config m n} {v w : Word}
  {p : Packet m n}

theorem avoid_inside (hp : p ∈ palette M) (hv : (program M input i).Tail v)
    (inside : InsideGrant M p w) : Avoid i (w ++ v) (v.drop (k m n)) := by
  obtain ⟨_,_,_,_,_,glue,_,policy⟩ := PacketRows.mem_palette.mp hp
  rcases inside with ⟨first,rfl⟩ | ⟨h,_,rfl⟩
  · rw [finish]
    split
    next last =>
      have isLast : (p.2.1.B M).datum.pos = .last := (PacketRows.Token.pos_last _).mpr last
      have role : roleA (p.2.1.B M).datum.kind 0 = roleA p.1.kind 0 := by
        change roleA p.2.1.datum.kind 0 = _
        rw [PacketRows.Token.datum_kind,glue.1]
      cases d : roleA p.1.kind 0
      · simp only [d,Bool.false_eq_true,and_false,ite_false] at policy
        have none := Option.isNone_iff_eq_none.mp policy
        rw [none]
        exact avoid_d_last hv _ _ isLast (role.trans d)
      · rw [ite_eq_left (And.intro last d)] at policy
        cases e : p.2.2 with
        | none => rw [e] at policy; exact False.elim policy
        | some h =>
          rw [e] at policy
          exact avoid_q_last hv _ _ _ isLast (role.trans d)
            (by simp [PacketRows.Token.B,PacketRows.Token.datum,policy.2.2.1])
    · exact avoid_nonlast hv _ _ _
  · exact avoid_nonlast hv _ _ _

theorem packet_own (hp : p ∈ palette M) (hv : (program M input i).Tail v) :
    (program M input i).Own i (front (k m n) (packet M p)) v := by
  intro u b eq
  change front (k m n) (packet M p) =
    u ++ Lineage.padded (2*k m n+k m n) (front (k m n-1) b) at eq
  rw [show 2*k m n+k m n=3*k m n by omega] at eq
  exact avoid_inside hp hv (grant_inside eq)

theorem variable_own (hw : w ∈ (program M input i).ys)
    (hv : (program M input i).Tail v) :
    (program M input i).Own i (front (program M input i).k w) v := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw
  exact packet_own hp hv

theorem variable_own_bare (hw : w ∈ (program M input i).ys)
    (hv : (program M input i).Tail v) : (program M input i).Own i w v := by
  intro u b eq
  apply variable_own hw hv (front (k m n) u) b
  change front (k m n) w = _
  rw [eq]
  simp only [front,List.append_assoc]

end G3.Encoding

