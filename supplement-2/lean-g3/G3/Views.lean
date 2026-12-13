import G3.ParseWords
import G3.SeamsCross
import G3.ReadEnd
namespace G3.Encoding.Parse
open Supply PacketRows RowWord
open Packets (front)
open Orbit (Machine Config)
open Reading (preB)
open Vertical (color)
variable {m n i : Nat} {s : Bool} {M : Machine m n} {xs : List (Packet m n)}
  {c : Chunk m n} {t : Token m n} {a : Strip m n} {v w : Word}

def qView (M : Machine m n) (xs : List (Packet m n)) : Word :=
  (stream M xs).drop (k m n)
def body (M : Machine m n) (t : Token m n) (xs : List (Packet m n)) : Word :=
  outB (k m n) (t.B M) (tail (k m n) (color t.kind) (stream M xs))
def dView (M : Machine m n) (t : Token m n) (xs : List (Packet m n)) : Word :=
  plain (preB (k m n-1)) ++ body M t xs

theorem stream_eq (M : Machine m n) (xs : List (Packet m n)) :
    stream M xs = front (k m n) (qView M xs) := by
  suffices ∃ y, stream M xs = front (k m n) y by
    obtain ⟨y,h⟩ := this
    unfold qView
    rw [h]
    simp [front]
  cases xs with
  | nil => exact ⟨terminal m n ++ [.minus],by simp [stream,blocks,front]⟩
  | cons p ps => exact ⟨packet M p ++ stream M ps,by simp [stream,blocks,front]⟩

theorem q_ne (M : Machine m n) (xs : List (Packet m n)) : qView M xs ≠ [] := by
  have h := congrArg List.length (stream_eq M xs)
  simp only [stream,List.length_append,front,List.length_replicate,
    List.length_cons,List.length_nil] at h
  intro eq
  rw [eq,List.length_nil] at h
  omega

theorem stream_ne (M : Machine m n) (xs : List (Packet m n)) : stream M xs ≠ [] :=
  by simp [stream]

theorem starts (M : Machine m n) (c : Chunk m n) : Begins (c.ending M) := by
  rw [Chunk.ending]
  split
  · rw [qEnd,List.append_assoc]; exact core_begins _
  · exact finish_begins _ _ _ (stream_ne _ _)

theorem d_word (h : ValidList M xs) (ok : HeaderOK M (some t)) :
    dView M t xs = plain (preB (k m n-1)) ++
      enter M ((split M xs).strip (some t)) ((split M xs).ending M) := by
  rw [dView,body,split_spell h _ ok]
  rfl

theorem q_word (h : ValidList M xs) :
    let c := split M xs
    qView M xs = decorated (k m n) (shade ((c.strip none).atPos 0).A)
      (remA M (c.strip none) (c.ending M) 0) := by
  obtain ⟨p,q⟩ := Chunk.base_frame (split_valid h)
  have e := split_spell h none trivial
  rw [Chunk.strip,p.startQ q] at e
  unfold qView
  rw [e]
  simp [front,Chunk.strip]

theorem q_plain (h : ValidList M xs) {ys : List (Packet m n)}
    (r : ReadingAt i s (dView M t ys) (qView M xs)) :
    ReadingAt i s (dView M t ys)
      (remA M ((split M xs).strip none) ((split M xs).ending M) 0) := by
  rw [q_word h] at r
  have p := r.swap.strip (rem_ne _ _ _)
    (.inr ⟨t.B M,tail (k m n) (color t.kind) (stream M ys),rfl,by simp [tail,stream_ne]⟩)
  simpa only [dView,Bool.not_not] using p.swap

theorem d_end_eq (h : c.Valid M) (ok : HeaderOK M (some t))
    (solid : Solid M (c.strip (some t))) :
    c.ending M = dx m n (qView M c.rest) ∧ ∃ p, c.endPair = some p := by
  obtain ⟨p,hp,hc⟩ := Chunk.d_end h ok solid
  have last := (h.last p hp).2
  exact ⟨by simp [Chunk.ending,hp,finish,last,hc,dx,← stream_eq],p,hp⟩

theorem q_end_eq (h : c.Valid M) (solid : Solid M (c.strip none)) :
    (c.ending M = qx m n [.minus] ∧ Terminal M (c.strip none)) ∨
    ∃ t, c.ending M = qx m n (body M t c.rest) ∧ HeaderOK M (some t) ∧
      ∀ d : Chunk m n, Advances (c.strip none) (d.strip (some t)) := by
  rcases Chunk.q_end h solid with ⟨e,f,_⟩ | ⟨p,t,hp,ht,ok,adv⟩
  · exact .inl ⟨by rw [Chunk.ending,e]; rfl,f⟩
  have last := (h.last p hp).2
  refine .inr ⟨t,?_,ok,adv⟩
  simp only [Chunk.ending,hp,finish,last,ite_true,ht,header,qx,body,
    Token.B,Token.datum_kind,grant,outB,tail,List.append_nil,List.append_assoc]

theorem d_role (c : Chunk m n) (ok : HeaderOK M (some t)) :
    D (c.strip (some t)) := ok.2.1

end G3.Encoding.Parse
