import G3.Strips
import G3.MachineShape
import G3.SeamsVisit
import G3.RowWords

namespace G3.Encoding
open Supply Lineage
open Packets (Program front Avoid)
open Vertical (Label color)
open Orbit (Machine Config)
open PacketRows (Token Packet items launch palette Glued)
variable {m n i : Nat} {M : Machine m n} {x : Config m n} {p : Packet m n}
  {v w : Word}

def Next (i : Nat) (v : Word) (m n : Nat) :=
  ∃ (A B : Label m n) (t : Word), v = front (k m n) (pair A B t) ∧
    Begins t ∧ (mark A = some i → A.datum.pos = .header) ∧ A.datum.kind = B.datum.kind

theorem Next.ne (h : Next i v m n) : v ≠ [] := by
  obtain ⟨A,B,t,rfl,_⟩ := h
  have := k_ge m n
  simp [front]; omega

theorem Next.from_pair {a b : Token m n} (g : Glued M a b) (f : Begins w) :
    Next i (front (k m n) (pair a.A (b.B M) w)) m n :=
  ⟨_,_,_,rfl,f,pair_mark _,(Token.datum_kind _).trans (g.1.trans (Token.datum_kind _).symm)⟩

def regular (M : Machine m n) (p : Packet m n) :=
  Glued M p.1 p.2.1 ∧ p.2.1.shape ≠ .last ∧ p.2.2 = none

theorem Next.before (h : Next i v m n) (r : regular M p) :
    Next i (front (k m n) (packet M p) ++ v) m n := by
  rw [front_append,packet,pair_append_cut]
  exact .from_pair r.1 (finish_begins M p _ h.ne)

def GrantsLocal (M : Machine m n) (p : Packet m n) :=
  ∀ u b, packet M p = u ++ padded (3*k m n) (front (k m n-1) b) →
    InsideGrant M p (front (k m n-1) b)

theorem Next.previous (h : Next i v m n) (x : Config m n) (r : regular M p)
    (whereGrant : GrantsLocal M p) : (program M x i).Own i (packet M p) v := by
  intro u b eq
  change packet M p = u ++ padded (2*k m n+k m n) (front (k m n-1) b) at eq
  rw [show 2*k m n+k m n=3*k m n by omega] at eq
  obtain ⟨A,B,t,e,beg,marker,same⟩ := h
  rcases whereGrant u b eq with ⟨f,j⟩ | ⟨a,j,_⟩
  · change Avoid i (front (k m n-1) b ++ v) (v.drop (k m n))
    rw [j,finish,ite_eq_right r.2.1]
    exact avoid_nonlast_pair e beg marker same _ _ _
  · rw [r.2.2] at j
    contradiction

def fixedItems (M : Machine m n) (x : Config m n) := items (launch M x) none true

def closing (M : Machine m n) (x : Config m n) := firstEnd M x ++ secondPart M x

def fixedWords (M : Machine m n) (x : Config m n) :=
  (fixedItems M x).map (packet M) ++ [closing M x]

theorem fixed_regular (h : p ∈ fixedItems M x) : regular M p := by
  have pk := PacketRows.launch_packed M x
  obtain ⟨j,_,e⟩ := List.mem_filterMap.mp h
  split at e
  next cond =>
    cases e
    refine ⟨(pk.packet j cond.1 cond.2.1).1,?_,?_⟩
    · exact fun h => cond.2.2 rfl ((pk.last (j+1) cond.1).mp h)
    · exact ite_eq_right (cond.2.2 rfl)
  · contradiction

theorem closing_next (_hv : (program M x i).Tail v) :
    Next i (front (k m n) (closing M x) ++ v) m n := by
  have pk := PacketRows.launch_packed M x
  have a := RowWord.roles pk
  have g := (pk.packet ((launch M x).width-2) (by omega) a.2.1).1
  rw [show (launch M x).width-2+1 = (launch M x).width-1 by omega] at g
  rw [front_append,closing,firstEnd,List.append_assoc,pair_append_cut]
  apply Next.from_pair g
  rw [qEnd,List.append_assoc]
  exact core_begins _

theorem fixed_eq (M : Machine m n) (x : Config m n) (i : Nat) :
    let P := program M x i
    Sign.minus :: P.r = front P.a (P.join (fixedWords M x) []) := by
  change Sign.minus :: rest M x = front (2*k m n)
    ((fixedWords M x).flatMap (front (k m n)) ++ [])
  rw [rest_eq]
  simp [firstPart,opening,fixedWords,fixedItems,closing,List.flatMap_map,
    front,List.append_assoc]

theorem fixed_pieces (h : w ∈ fixedWords M x) :
    Tidy (k m n) i w ∧ Ending (2*k m n) w := by
  rcases List.mem_append.mp h with a|a
  · obtain ⟨p,_,rfl⟩ := List.mem_map.mp a
    exact ⟨by simpa only [List.append_nil] using ready_packet M p (Tidy.nil (i := i)),
      packet_ending _ _⟩
  · obtain rfl := List.mem_singleton.mp a
    exact ⟨ready_first _ _,first_ending _ _⟩

theorem fixed_inside (localize : ∀ p, regular M p → GrantsLocal M p)
    (hv : (program M x i).Tail v)
    (last : (program M x i).Own i (closing M x) v) :
    (program M x i).Within i (fixedWords M x) v := by
  let P := program M x i
  suffices ∀ ps : List (Packet m n), (∀ p ∈ ps, regular M p) →
      let ws := ps.map (packet M) ++ [closing M x]
      Next i (P.join ws v) m n ∧ P.Within i ws v from
    (this (fixedItems M x) (fun _ t => fixed_regular t)).2
  intro ps
  induction ps with
  | nil =>
    intro _
    constructor
    · simp only [List.map_nil,List.nil_append,Program.join_cons]
      exact closing_next hv
    · rintro (_|⟨a,u⟩) w t eq
      · cases eq; exact last
      · simp at eq
  | cons a ps ih =>
    intro r
    obtain ⟨nxt,earlier⟩ := ih (fun p hp => r p (.tail _ hp))
    have ra := r a (.head _)
    constructor
    · simp only [List.map_cons,List.cons_append,Program.join_cons]
      exact nxt.before ra
    · rintro (_|⟨b,u⟩) w t eq
      · cases eq; exact nxt.previous x ra (localize _ ra)
      · exact earlier u w t (List.cons.inj eq).2

theorem terminal_miss (m n i : Nat) : Sign.plus (some i) ∉ terminal m n := by
  simp only [terminal,pair,decorated,outA,grants,outB,qEnd,core,qFront,grant,
    List.mem_append,plain_miss]
  simp [stamp,mark,PacketRows.terminalA]

end G3.Encoding
