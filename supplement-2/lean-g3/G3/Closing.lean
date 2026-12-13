import G3.InitialStrip
namespace G3.Encoding
open Supply Lineage
open Packets (Program front Avoid)
open Vertical (Label color roleA)
open Orbit (Machine Config)
open PacketRows (Token Packet launch firstD palette token)

variable {m n i : Nat} {M : Machine m n} {x : Config m n} {v : Word}

def nextHead (M : Machine m n) (x : Config m n) :=
  token M (Vertical.SlotHistory.second M x) (fun _ _ => none) 0

theorem next_label (M : Machine m n) (x : Config m n) :
    (nextHead M x).B M = firstD M x := by
  have a := Vertical.SlotHistory.fits_later (Vertical.initial_fit M x) .launch
  exact PacketRows.token_B a.valid _ (i := 0) (Nat.succ_pos _) (by change roleA .S 0 = false; decide)

def closingPacket (M : Machine m n) (x : Config m n) : Packet m n :=
  (RowWord.pen (launch M x),RowWord.last (launch M x),some (nextHead M x))

theorem last_shape (M : Machine m n) (x : Config m n) :
    (RowWord.last (launch M x)).shape = .last := by
  have t := PacketRows.launch_packed M x
  exact (t.last _ (by have := t.pos; omega)).mpr (by have := t.pos; omega)

theorem closing_eq (M : Machine m n) (x : Config m n) :
    closing M x = packet M (closingPacket M x) := by
  change pair (RowWord.pen (launch M x)).A ((RowWord.last (launch M x)).B M) (qEnd m n)
    ++ header (firstD M x) = _
  rw [pair_append_cut,packet,finish]
  simp only [closingPacket,last_shape,ite_true,next_label]

theorem last_header (M : Machine m n) (x : Config m n) :
    (firstD M x).datum.pos = .header := by
  rw [← next_label]
  rfl

theorem fixed_last {M : Machine m n} {x : Config m n} {i : Nat}
    (t : (program M x i).Tail v) (g : GrantsLocal M (closingPacket M x))
    (q : ∀ b : Bool, Avoid i
      ((piece b ((RowWord.last (launch M x)).B M) ++ (qEnd m n ++ header (firstD M x))) ++ v)
      (v.drop (k m n))) :
    (program M x i).Own i (closing M x) v := by
  intro u b e
  rw [closing_eq] at e
  change packet M (closingPacket M x) =
    u ++ padded (2*k m n+k m n) (front (k m n-1) b) at e
  rw [show 2*k m n+k m n=3*k m n by omega] at e
  change Avoid i (front (k m n-1) b ++ v) (v.drop (k m n))
  rcases g _ _ e with ⟨s,h⟩ | ⟨z,h,f⟩
  · rw [h]
    simp only [finish,closingPacket,last_shape,ite_true,next_label]
    exact q s
  · change some (nextHead M x) = some z at h
    cases h
    rw [f]
    exact avoid_nonlast t _ _ _

open STape STape.Tm

theorem seed_trace {t : Tm} (r : IRed (seed M x) t) (hit : Raw i t) :
    (program M x i).Trace i := by
  have a := wordShape M x i
  have absent := terminal_miss m n i
  apply Program.trace a.layout a.sources _ absent r hit
  intro w h tag
  obtain ⟨p,e⟩ := h.2.2
  have mem : Sign.plus (some i) ∈ terminal m n ++ [.minus] := by
    rw [e]; exact List.mem_append_right _ tag
  simp [absent] at mem

end G3.Encoding
