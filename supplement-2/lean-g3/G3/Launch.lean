import G3.Tracks

/- Compose the constructive supply with the exact sign-reading relation.
   All hypotheses are on words and numbers. No hypothesis postulates
   reachability, normality of a generated choice, or existence of a route. -/
namespace G3.Supply
open STape STape.Tm

variable {d i : Nat} {A E : Word} {ys Ys : List Word} {x : Tm}

theorem Chain.spells (c : Chain d (E ++ [Sign.minus]) Ys x) :
    Spells x (Ys.flatten ++ (E ++ [Sign.minus])) := by
  induction c with
  | nil => exact (terminal_spells E).up (.right _ (.left _ .self))
  | @cons Y Ys x z w _ ih =>
    rw [List.flatten_cons, List.append_assoc]
    exact (ih.prepend Y).up (.right _ (.left _ .self))

def Proposal (i : Nat) (ys : List Word) (A E : Word) : Prop :=
  ∃ Ys : List Word, (∀ Y ∈ Ys, Y ∈ ys) ∧
    Accepts i (A ++ (Ys.flatten ++ (E ++ [Sign.minus])))

def start (d : Nat) (ys : List Word) (A E : Word) : Tm :=
  seed d (menu d ys A) (E ++ [Sign.minus])

theorem proposal_witness (hd : 0 < d) (ha : A ≠ []) (p : Proposal i ys A E) :
    Witness i (start d ys A E) := by
  obtain ⟨words,mem,ok⟩ := p
  obtain ⟨x,chain,nx,r⟩ := supply hd ha (E ++ [Sign.minus]) words mem
  exact Witness.back r ((chain.spells.prepend A).witness (nWrite A nx) ok)

theorem proposal_occurs (hd : 0 < d) (ha : A ≠ []) (p : Proposal i ys A E) :
    ∃ t, IRed (start d ys A E) t ∧ Raw i t :=
  witness_reached (proposal_witness hd ha p)

theorem proposal_ticks (hd : 0 < d) (ha : A ≠ []) (p : Proposal i ys A E) :
    ∃ n, Raw i (ticks n (start d ys A E)) :=
  (iff_tick nG (nBase d (nMenu d ys A) (E ++ [Sign.minus])) i).mp
    (proposal_occurs hd ha p)

theorem proposal_fair (hd : 0 < d) (ha : A ≠ []) (p : Proposal i ys A E)
    (r : IRun) (st : r.tree 0 = start d ys A E) (fair : r.Fair) :
    ∃ n, Raw i (r.tree n) := by
  obtain ⟨_,h,e⟩ := proposal_occurs hd ha p
  exact raw_fair nG (nBase d (nMenu d ys A) (E ++ [Sign.minus])) h e r st fair

/-- For every concrete seed produced by this generic generator, a raw
    observation on an arbitrary history is equivalent to a tick observation.
    In particular there is no hidden normality test on the two holes. -/
theorem raw_iff_ticks (d : Nat) (ys : List Word) (A E : Word) (i : Nat) :
    (∃ t, IRed (start d ys A E) t ∧ Raw i t) ↔
    (∃ n, Raw i (ticks n (start d ys A E))) :=
  iff_tick nG (nBase d (nMenu d ys A) (E ++ [Sign.minus])) i

/-- Check a nonempty one-packet proposal with a real debit across a seam.
    The overall signs are + - +₁₀ - . The right reading skips the first +.
    The next two pairs are + against - and - against +₁₀. -/
def toyA : Word := [.plus none]
def toyY : Word := [Sign.minus, .plus (some 10)]

theorem toy_proposal : Proposal 10 [toyY] toyA [] := by
  refine ⟨[toyY], fun _ h => h, [.plus none,Sign.minus],
    [.plus none,Sign.minus,.plus (some 10)], [Sign.minus], rfl, rfl, ?_⟩
  exact .right (.pair true (.pair false .nil))

theorem toy_tick : ∃ n, Raw 10 (ticks n (start 3 [toyY] toyA [])) :=
  proposal_ticks (by decide) (by decide) toy_proposal

end G3.Supply
