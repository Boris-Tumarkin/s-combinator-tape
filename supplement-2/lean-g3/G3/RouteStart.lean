import G3.RouteRows
import G3.ParseLaunch
import G3.SeedReading

namespace G3.Encoding.Parse
open Supply PacketRows RowWord
open Orbit (Machine Config)
open Reading (preB)
open Vertical (color)
variable {m n i : Nat} {M : Machine m n} {x : Config m n}
  {xs : List (Packet m n)} {s : Bool} {v : Word}

theorem start_rows (list : ValidList M xs)
    (read : ReadingAt i s (dView M (nextHead M x) xs)
      (remA M (launch M x) (qx m n (body M (nextHead M x) xs)) 0)) :
    RowsToMark M x i := by
  have ok := next_ok M x
  obtain ⟨p,_,cmp,next⟩ := ahead list ok (.of_packed (launch_packed M x)) (qlaunch M x) read
  have init : Through M x (Drow M (nextHead M x) xs) :=
    .start p (next_label M x) cmp (next_advance M x _)
  exact continue_rows list ok init next

theorem initial_body (M : Machine m n) (x : Config m n) (xs : List (Packet m n)) :
    body M (nextHead M x) xs =
    outB (k m n) (firstD M x) (tail (k m n) (color (firstD M x).datum.kind) (stream M xs)) := by
  rw [← next_label,body]
  simp only [Token.B,Token.datum_kind]

theorem RowsToMark.event (h : RowsToMark M x i) :
    ∃ t old new, Event M x t i old new := by
  obtain ⟨z,l,tag⟩ := h
  exact ⟨_,_,_,z,l,rfl,tag,rfl,rfl⟩

theorem RowsToMark.halts (h : RowsToMark M x 10) :
    ∃ s, (Orbit.run M.step x s).control.val = m := (PacketRows.halt_iff M x).mp h.event

theorem RowsToMark.observed (h : RowsToMark M x i) :
    ∃ s, i = Machine.tag (Orbit.run M.step x s).control (M.top (Orbit.run M.step x s)) := by
  obtain ⟨s,old,new,h⟩ := h.event
  obtain ⟨rfl,_,eq⟩ := PacketRows.event_iff.mp h
  exact ⟨s,eq⟩

end G3.Encoding.Parse
