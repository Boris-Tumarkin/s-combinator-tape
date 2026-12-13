import G3.ExactStep

/-!
# An actual endpoint and a specified word after a hit

The earlier tag proof could supply a dummy terminal at a missing
continuation. Here we remember whether the continuation is backed by
real data. An accepting pair transfers evidence of a real endpoint
from the terminal side to the side containing the observed mark.
-/
namespace G3.WithTail
open STape STape.Tm Supply Exclude Lineage Menu Packets
open Packets.Program (noStop)

variable {P : Program} {p q z x y : Data} {i j n : Nat}
  {a b t u v w : Word} {target : Reading.Word} {A B : Prop}

open Classical in
noncomputable def backed (P : Program) (z : Data) : Prop :=
  if h : ∃ t, P.Step z t then backed P h.choose.2 else z = .stop
termination_by sizeOf z
decreasing_by exact h.choose_spec.decrease

theorem backed_stop (P : Program) : backed P .stop := by
  rw [backed]
  split
  · rename_i h
    obtain ⟨t,_,v⟩ := h
    rcases v with e | ⟨_,e⟩ <;> cases e
  · rfl

theorem follow_real (d : P.Direct z x) (body : P.world.body x) :
    ∃ y u, P.Body P.saved y u ∧ x = spell u y ∧
      P.future z = front P.k u ++ P.future y ∧ (backed P z ↔ backed P y) := by
  obtain ⟨y,w,h,rfl⟩ := body
  have e : ∃ t, P.Step z t := ⟨(w,y),h,d⟩
  rw [Program.future,dite_eq_left e,backed,dite_eq_left e]
  exact ⟨_,_,e.choose_spec.1,d.unique e.choose_spec.2,rfl,Iff.rfl⟩

def Selected (i : Nat) (target : Reading.Word) (w : Word) : Prop :=
  ∃ a b z : Word, w = a ++ .plus (some i) :: z ∧ w = b ++ [.minus] ∧
    Reading.Reads (a.map bit) (b.map bit) ∧ z.map bit = target

def ClearSuffix (i : Nat) (target : Reading.Word) (w : Word) : Prop :=
  ∀ a b : Word, w = a ++ b → ¬ Selected i target b

theorem ClearSuffix.drop (h : ClearSuffix i target (a ++ b)) : ClearSuffix i target b := by
  rintro p q rfl
  exact h (a ++ p) q (List.append_assoc ..).symm

theorem clear_of_no (h : ¬ SuffixAccepts i w) : ClearSuffix i target w := by
  rintro a b e ⟨l,r,t,hl,hr,k,_⟩
  exact h ⟨a,b,e,l,r,t,hl,hr,k⟩

def Way (i : Nat) (target : Reading.Word) (A B : Prop) (w v : Word) :=
  ∀ a b t : Word, w = a ++ .plus (some i) :: t → v = b ++ [.minus] →
    Reading.Reads (a.map bit) (b.map bit) → B → A ∧ t.map bit ≠ target

def Joint (i : Nat) (target : Reading.Word) (A B : Prop) (w v : Word) :=
  Way i target A B w v ∧ Way i target B A v w

theorem Joint.self (h : ClearSuffix i target w) : Joint i target A A w w := by
  have f : Way i target A A w w := fun a b t ha hb r k =>
    ⟨k,fun e => h [] w rfl ⟨a,b,t,ha,hb,r,e⟩⟩
  exact ⟨f,f⟩

theorem Joint.swap (h : Joint i target A B w v) : Joint i target B A v w := ⟨h.2,h.1⟩

theorem Joint.avoid (h : Avoid i w v) : Joint i target A B w v := by
  exact ⟨fun a b t ea eb r _ => (h.1 ⟨a,b,t,ea,eb,r⟩).elim,
    fun a b t ea eb r _ => (h.2 ⟨a,b,t,ea,eb,r⟩).elim⟩

theorem Way.advance (h : Way i target A B (a ++ w) (b ++ v))
    (r : Reading.Reads (a.map bit) (b.map bit)) : Way i target A B w v := by
  rintro l m z rfl rfl read
  exact h (a ++ l) (b ++ m) z (List.append_assoc ..).symm
    (List.append_assoc ..).symm (by simpa only [List.map_append] using r.append read)

theorem Joint.advance (h : Joint i target A B (a ++ w) (b ++ v))
    (r : Reading.Reads (a.map bit) (b.map bit)) : Joint i target A B w v :=
  ⟨h.1.advance r,h.2.advance r.swap⟩

theorem Joint.pay (n : Nat) (h : Joint i target A B (padded n w) (front n v)) :
    Joint i target A B w v := by
  apply Joint.advance h
  rw [List.map_replicate,List.map_replicate]
  exact (Reading.Reads.runs n).swap

theorem same_site (r : Lineage.Return w t) (u : Word)
    (q : ClearSuffix i target (w ++ u)) : Joint i target A A (t ++ u) u := by
  obtain ⟨before,p,j,rfl,read⟩ := r
  apply Joint.advance (a := p ++ [.plus j]) (b := (p ++ [.plus j]) ++ t) _ read
  simp only [List.append_assoc] at *
  exact Joint.self q.drop

def Clean (P : Program) (i : Nat) (target : Reading.Word) (l : Point) :=
  P.Fit l.label l.word ∧ ClearSuffix i target (l.full P.future)

def linked (P : Program) (i : Nat) (target : Reading.Word) (l n : Point) :=
  Joint i target (backed P l.label) (backed P n.label) (l.full P.future) (n.full P.future)

structure Group (P : Program) (i : Nat) (target : Reading.Word) (I : Point → Prop) : Prop where
  clean : ∀ l, I l → Clean P i target l
  pair : ∀ l n, I l → I n → linked P i target l n

def Live (P : Program) (i : Nat) (target : Reading.Word) (p : Data) :=
  ∃ I, Group P i target I ∧ Interior id I p

variable {l k r s : Point} {I : Point → Prop}

theorem Clean.one (h : Clean P i target l) : Live P i target (l.data id) :=
  ⟨fun x => x = l, ⟨by rintro _ rfl; exact h,by rintro _ _ rfl rfl; exact Joint.self h.2⟩,
    Interior.input (x := l) rfl h.1.ne⟩

theorem Clean.both (a : Clean P i target l) (b : Clean P i target k)
    (h : linked P i target l k) : Live P i target (.union (l.data id) (k.data id)) := by
  let X := fun x => x = l ∨ x = k
  have g : Group P i target X := by
    constructor
    · rintro _ (rfl|rfl)
      · exact a
      · exact b
    · rintro _ _ (rfl|rfl) (rfl|rfl)
      · exact Joint.self a.2
      · exact h
      · exact Joint.swap h
      · exact Joint.self b.2
  exact ⟨X,g,Interior.both (Together.input (.inl rfl) (.inr rfl)) a.1.ne b.1.ne⟩

theorem linked.advance (h : linked P i target l k) (r' : Paid l k r s) :
    linked P i target r s := by
  obtain ⟨a,b,rfl,rfl,paid⟩ := r'
  simp only [linked,Cursor.full,Cursor.pre,List.append_assoc] at h
  exact h.advance paid

theorem Group.along (g : Group P i target I) (h : Together I l k) :
    linked P i target l k := by
  rcases h with ⟨u,v,hu,hv,r⟩ | ⟨z,⟨a,ha⟩,r⟩
  · exact (g.pair _ _ hu hv).advance r
  · apply linked.advance _ r
    have c := (g.clean _ ha).2
    simp only [Cursor.full,Cursor.pre,List.append_assoc] at c
    exact Joint.self c.drop

end G3.WithTail
