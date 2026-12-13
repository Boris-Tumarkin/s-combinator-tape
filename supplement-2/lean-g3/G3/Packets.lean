import G3.MenuSteps
import G3.Private

namespace G3.Packets
open Exclude Supply Menu Lineage

def front (n : Nat) (w : Word) : Word := List.replicate n .minus ++ w
def spell (w : Word) (z : Data) := run (emit w) z

theorem spell_front (n : Nat) (w : Word) (z : Data) :
    spell (front n w) z = down n (spell w z) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Data.minus ih

theorem spell_padded (n : Nat) (w : Word) (z : Data) :
    spell (padded n w) z = up n (spell w z) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (Data.plus none) ih

theorem guard_eq (n : Nat) (z : Data) : Lineage.guard n z = down n z := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Data.minus ih

structure Program where
  g : Nat
  ys : List Word
  E : Word
  m : Nat
  r : Word
  ordinary : Word → Prop
  final : Word → Prop

namespace Program
variable (P : Program)

def d := P.g + 2
def k := P.g + 7
def ell := P.g + 6
def a := 2 * P.k
def endWord := front P.k P.E
def launch := padded P.m (.minus :: P.r)
def config : Config := ⟨P.d,P.ys.map (front P.k),P.launch,by simp [launch,padded]⟩

def Body (S : Data → Prop) (z : Data) (w : Word) :=
  (S z ∧ w ∈ P.ys) ∨ (z = .stop ∧ w = P.E ++ [.minus])

def Grant (S : Data → Prop) (z : Data) (w : Word) :=
  (S z ∧ P.ordinary w) ∨ (z = .stop ∧ P.final w)

def make (S : Data → Prop) : World :=
  ⟨P.g,S,fun p => ∃ z w, P.Body S z w ∧ p = spell w z,
     fun p => ∃ z w, P.Grant S z w ∧ p = spell w z⟩

variable {P} {S T : Data → Prop} {p q x z : Data} {b h n : Nat}

theorem mapCoin (sub : ∀ x, S x → T x) (c : Coin (P.make S) b x) :
    Coin (P.make T) b x := by
  cases c with
  | j s => exact .j (sub _ s)
  | k s =>
    obtain ⟨z,w,hw,rfl⟩ := s
    refine .k ⟨z,w,?_,rfl⟩
    exact hw.imp (fun a => ⟨sub _ a.1,a.2⟩) id
  | s a =>
    obtain ⟨z,w,hw,rfl⟩ := a
    refine .s ⟨z,w,?_,rfl⟩
    exact hw.imp (fun a => ⟨sub _ a.1,a.2⟩) id

theorem mapBuffer (sub : ∀ x, S x → T x) (a : Buffer (P.make S) p) :
    Buffer (P.make T) p := by
  cases a with
  | stop => exact .stop
  | pass => exact .pass
  | passive => exact .passive
  | guard r => exact .guard (sub _ r)

theorem mapFree (sub : ∀ x, S x → T x) (a : Free (P.make S) p) :
    Free (P.make T) p := by
  induction a with
  | buffer r => exact .buffer (mapBuffer sub r)
  | h => exact .h
  | wr r => exact .wr (sub _ r)
  | token r => cases r with | mk c l m => exact .token (.mk (mapCoin sub c) l m)
  | mix _ _ l r => exact .mix l r

theorem mapLock (sub : ∀ x, S x → T x) (a : Lock (P.make S) h p) :
    Lock (P.make T) h p := by
  cases a with
  | restore r => exact .restore (sub _ r)
  | readBody r =>
    obtain ⟨z,w,hw,rfl⟩ := r
    exact .readBody ⟨z,w,hw.imp (fun a => ⟨sub _ a.1,a.2⟩) id,rfl⟩
  | readGrant r =>
    obtain ⟨z,w,hw,rfl⟩ := r
    exact .readGrant ⟨z,w,hw.imp (fun a => ⟨sub _ a.1,a.2⟩) id,rfl⟩

theorem monotone (sub : ∀ x, S x → T x) (a : Snapshot (P.make S) p) :
    Snapshot (P.make T) p := by
  refine ⟨?_,a.2⟩
  cases a.1 with
  | free r => exact .free (mapFree sub r)
  | bare l => exact .bare (mapLock sub l)
  | wrapped r l => exact .wrapped (mapBuffer sub r) (mapLock sub l)

/-- Saved inputs are closed under arbitrary finite nesting of earlier
    inputs. The fixed point only describes the menu syntax. -/
def saved (P : Program) (p : Data) :=
  ∃ S : Data → Prop, (∀ x, S x → Snapshot (P.make S) x) ∧ S p

def world (P : Program) := P.make P.saved

theorem unfold_saved (a : P.saved p) : Snapshot P.world p := by
  obtain ⟨S,f,s⟩ := a
  exact monotone (fun _ x => ⟨S,f,x⟩) (f _ s)

theorem save (a : Snapshot P.world p) : P.saved p :=
  ⟨Snapshot P.world,fun _ b => monotone (fun _ t => unfold_saved t) b,a⟩

theorem noStop (a : P.saved p) : p ≠ .stop := (unfold_saved a).2

theorem seed (P : Program) : Free P.world (initial P.endWord) := by
  have body : P.world.body (spell (P.E ++ [.minus]) .stop) :=
    ⟨.stop,P.E ++ [.minus],.inr ⟨rfl,rfl⟩,rfl⟩
  have eq : P.endWord ++ [.minus] = front P.k (P.E ++ [.minus]) := by
    simp [endWord,front]
  unfold initial
  rw [eq]
  change Free P.world (.union .h (.union .pass (.plus none (.minus
    (spell (front P.k (P.E ++ [.minus])) .stop)))))
  rw [spell_front]
  exact .mix .h (.mix (.buffer .pass) (.token (.mk (n := 1) (.k body)
    (by unfold World.d; omega) (by unfold World.k; omega))))

end Program
end G3.Packets
