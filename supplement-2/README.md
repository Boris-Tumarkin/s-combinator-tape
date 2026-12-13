# Supplement 2: a fixed two-hole pattern for halting

This folder holds one research note with its programs and a Lean 4 proof of its main theorem.
The paper [`../Proof.md`](../Proof.md) (version 1.3) and the first supplement
[`../supplement`](../supplement/README.md) do not depend on it and are unchanged.

**Status, second edition (13 December 2026): the main theorem is checked in Lean 4.** The Lean
project in [`lean-g3`](lean-g3/README.md) proves the theorem below for every deterministic
two-stack machine and every input. It was built from source and audited on a second computer;
the result of that audit is in this README. Three things are outside the Lean proof. They are
listed under "What the Lean proof does not cover". No human expert has reviewed the work.

The first edition of this folder (commit 792ae9d, 13 December 2026) held the note without a
Lean proof, as a proposed proof. The tests of that edition are kept below.

## The statement

Notation: `[x] = S x`, `P(x,y) = S x y`, `Tᵢ` is S under i brackets, and a dot is one more
application. Fix

    G = P([S],[S])        O = P([P([G],[G])],S)
    B = P(O,T₉)           A = P(O,T₁₀)
    D = P([A],[*]) · P(B,[*])

The two stars are independent holes that match any subtree. There is a computable encoding E of
deterministic two-stack machines with their inputs as closed S trees such that these four
statements are equivalent:

1. The machine halts on the input.
2. Some finite sequence of single innermost contractions from E reaches a tree that contains D.
3. Every fair innermost schedule from E reaches a tree that contains D.
4. Some iterate of the parallel innermost tick from E contains D.

The tree E has exactly one redex, at the root, also when redexes that are not innermost are
counted. The test is a literal search for D as a subtree. It uses no path to the match, no
machine table, and no comparison between the two holes.

### The statement in Lean

[`lean-g3/G3/Halting.lean`](lean-g3/G3/Halting.lean):

    def Halts (M : Machine m n) (x : Config m n) : Prop :=
      ∃ s, (Orbit.run M.step x s).control.val = m

    def pattern (t : Tm) : Prop := ∃ u w : Tm,
      Inside ((S ⬝ (S ⬝ tag 10) ⬝ (S ⬝ u)) ⬝ (S ⬝ B ⬝ (S ⬝ w))) t

    theorem fixed_pattern (M : Machine m n) (x : Config m n) :
        (∀ p u, StepAt p (seed M x) u ↔ p = [] ∧ u = firstTick M x) ∧
        (Halts M x ↔ ∃ t, IRed (seed M x) t ∧ pattern t) ∧
        (Halts M x ↔ ∀ r : IRun, r.tree 0 = seed M x → r.Fair →
          ∃ s, pattern (r.tree s)) ∧
        (Halts M x ↔ ∃ s, pattern (ticks s (seed M x)))

A machine has the states 0 to m, where m is the halt state, and n stack symbols. A state
selects one of the two stacks. A rule reads the top of that stack, or finds it empty, gives the
next state and replaces the top by at most two symbols (at most one on an empty stack). The
numbers m and n, the machine and the input are arbitrary. `seed M x` is the encoding E.

## What the Lean proof does not cover

1. **Reading the output from a match.** The note also claims that a fixed walk from every
   single match reads the row of the machine that the match reports. That walk is a written
   argument ([`crossing/Theorem.md`](crossing/Theorem.md), Section 5). Lean proves less here:
   `tag_iff` gives the exact set of event tags that can occur, and `Payload.correct` decodes
   the time and the old and new configurations from a successful final row. The halting
   equivalence does not use the walk.
2. **Undecidability of the machine model.** That halting of two-stack machines is undecidable
   is the textbook fact; `crossing/Theorem.md`, Section 1, gives the simulation of a one-tape
   machine. It is not formalized.
3. **The Python programs.** The Lean encoding and the Python compiler enumerate their packets
   differently. Lean proves nothing about the Python programs, about running times or about the
   small examples.

Further limits of the result itself:

* All four statements are for innermost reduction. Nothing is asserted for other orders.
* The match is an event. The matching application is an enabled redex and the next contraction
  can remove it. An observer must test every tree of the history.
* The trees are very large. In the Lean encoding the central parameter is
  k = 37,285,423,100 for the smallest machine (m = 0, n = 0) and 152,696,655,100 for m = n = 1.
  No tree of the general encoding can be built or reduced. The two replays below use special
  small parameters.

## Audit of the Lean project

Done on 13 December 2026 on a second computer (Windows, Lean 4.36.0, commit 611c117b), from the
files of this folder, with no build products.

| Check | Result |
|---|---|
| Source scan of all 111 Lean files (17,725 lines, 1,324 theorems) | No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `opaque`, `extern`, `implemented_by`. No macros and no elaborators. The only imports are `Std` and the project's own modules. One notation, `⬝` for application. |
| `lake build` | Exit 0 in 175 s. 109 modules, no error, no warning. |
| `#print axioms G3.Encoding.fixed_pattern` | `propext`, `Classical.choice`, `Quot.sound`: the three standard axioms, nothing else |
| `lake env lean Audit.lean` (155 named results) | Output equal to [`lean-g3/audit.txt`](lean-g3/audit.txt) line by line. No result uses another axiom. |
| The statement as the kernel stores it (`#check`, full names) | Quantified over m, n, the machine and the input. No further hypothesis. |
| Every definition that the statement uses, printed and read: terms, innermost step, run, fairness, parallel tick, subtree, the constants of D, machine, step, `Halts` | They say what the statement above says. The constants equal G, O, A, B and D as written. |
| The encoding `G3.Encoding.seed` | An ordinary compiled definition. Its axioms are `propext` and `Quot.sound`, without `Classical.choice`. So the encoding is a computable function. |
| The five files in `lean-g3/STape` | Byte-identical to [`../lean/STape`](../lean/STape) of the paper. Terms, steps, runs, fairness and the parallel tick are the definitions of the paper's Lean package. |
| Two concrete machines, in a separate file written for the audit: one that is in the halt state from the start, one that never leaves state 0 | From `fixed_pattern`, Lean derives that the pattern appears on the first seed (on some tick and on every fair run) and never appears on the second. So the statement is not empty in either direction. |
| `lake env leanchecker --fresh --verbose G3` (replays the project and all that it imports in a new kernel environment, one thread) | Exit 0 in 271 s |
| `lake env lean RunLocks.lean` | 35,238 distinct factors of length 128, none of period two |

The audit read the statement, the definitions and the axioms. It did not read the 17,725 lines
of proof; the Lean kernel checks those. The audit file with the two machines is not in this
folder.

To repeat it, with [elan](https://github.com/leanprover/elan) installed:

    cd lean-g3
    lake build
    lake env lean Audit.lean
    lake env lean RunLocks.lean
    lake env leanchecker --fresh --verbose G3

[`lean-g3/README.md`](lean-g3/README.md) says which file proves which part.

## What is here

| Path | Content |
|---|---|
| [`lean-g3/`](lean-g3/README.md) | The Lean 4 project. The main theorem is in `G3/Halting.lean`. |
| [`CHANGES.md`](CHANGES.md), `review.diff` | What changed in the notes from the first edition to the second, by remark |
| [`crossing/README.md`](crossing/README.md) | The note's own overview |
| [`crossing/Theorem.md`](crossing/Theorem.md) | The statement, the machine model, the row format, soundness and completeness, reading the output |
| [`paired/Local.md`](paired/Local.md) | The reduction rules that are used: returns, the nonreturn lemma, the table of calls |
| [`paired/Supply.md`](paired/Supply.md) | The seed, the intended route, what the other branches can deliver, the menu theorem, the origin of a paid pair |
| [`crossing/Marker.md`](crossing/Marker.md) | D can arise only when the last negative sign is opened with the marked positive sign as partner |
| [`crossing/Locks.md`](crossing/Locks.md) | Three lock words of 6,000 signs and their certificate |
| [`arithmetic/Rails.md`](arithmetic/Rails.md) | The sign words, the two readings, the entry lemma and the colour lemma |
| [`crossing/Trace.md`](crossing/Trace.md) | Every S history with a match gives one synchronized reading of one list |
| [`crossing/Guide.md`](crossing/Guide.md) | The compiler and how to run the programs |
| [`small-run/`](small-run/README.md), [`one-step/`](one-step/README.md) | Two small complete reductions from a seed to the pattern, with recorded schedules |
| `origin_test.py`, `raw_walk.py` | The test of pairs of unrelated origin, and the walk from a match to the reported row |

The notes are the second edition of the text. The note's overview mentions an HTML edition. It
is not included here.

### How the construction works, in short

The construction is guess and verify. One seed can write every finite list of packets. A list
is a candidate history of the machine: rows of two kinds alternate, and each row describes one
configuration. Two readings of the same list, one row apart, compare each row with the next.
Every token of a row is a word of positive and negative signs. A step of the two readings
consumes one positive and one negative sign together, or deletes one positive sign. The pattern
D appears when the marked positive sign of the last row header meets the last negative sign of
the list. This can happen only for a true halting history.

### Relation to the paper and to the first supplement

| Result | Test for halting | Where the machine table is | Checked in Lean |
|---|---|---|---|
| Theorems 1 and 2 (paper) | A regular tree test that follows a path | In the test | Yes, with the limits stated in the paper |
| Theorem 3 (first supplement) | A fixed first-order test that follows a path of unbounded length | In the term | No |
| This note | One fixed pattern with two holes, anywhere in the tree | In the term | Yes, the halting equivalence |

* Theorem 4 of the first supplement shows, given the decidability of normalization, that no
  finite list of exact trees can signal halting under innermost reduction. It does not cover
  patterns with holes of unbounded size. The pattern D has two such holes. The two results do
  not contradict each other.
* The first supplement leaves a goal open: to select the true cell without a path (G3). This
  note does not reach that goal in that form. It uses a different construction.

## The small replays and the programs

All of the following were run again on 13 December 2026 with Python 3.12.9. Every output was
equal to the recorded one.

| Program | Result |
|---|---|
| `small-run/verify.py` | A seed of 1,036,265 leaves for a machine that starts in its halt state reaches D after 3,256,650 innermost contractions. A second seed, for a machine that loops, reaches after the same number of contractions the pattern with tower index 11 in place of 10, and that tree does not match D. Each contraction is checked to be innermost. |
| `small-run/loop.py`, `example.py`, `guide.py` | The premises of the argument that the looping seed never shows D; the word conditions and sizes; the two readings on one word |
| `one-step/verify.py` | A seed of 2,595,832 leaves for a machine that makes one real step and then halts reaches D after 10,444,652 innermost contractions |
| `raw_walk.py small-run`, `raw_walk.py one-step` | From each of the three matches the fixed walk reaches the expected final row |
| `origin_test.py` | Among 45, 8,096 and 16,896 pairs of fields put together without regard to origin, only the marked block beside an intact Sₖ gives a successful reading |
| `crossing/reproduce.py` | The six programs of the first edition, unchanged, give the output in `crossing/results.txt` |

These replays use short lock words and a palette restricted to the packets of the example. They
are special cases of the construction, not instances of the Lean encoding. The programs
`small-run/run.py` and `one-step/run.py`, which search for the schedules, were not run again.

    python -B origin_test.py
    python -B raw_walk.py small-run
    python -B raw_walk.py one-step
    cd crossing
    python -B reproduce.py

Python 3.10 or newer, standard library only, assertions enabled.

## Who wrote what

* **ChatGPT** (OpenAI) wrote the note, all programs and the Lean project in this folder.
* **Claude** (Anthropic, model Claude Fable 5.2) wrote this README, ran the adversarial tests of
  the first edition, and did the audit of the Lean project reported above.
* **Boris Tumarkin** directed both systems and passed the output of each one to the other.

## Tests of the first edition

Before the Lean proof existed, the first edition of the note was tested in three separate
sessions and one follow-up, each with the instruction to break one part of it. The tests used
programs written for each test, with reducers and models independent of the note's programs.
Those programs are not in the repository. The counts are given as they were logged.

A test can find an error. It cannot prove a statement about all inputs. Read every count as
"no counterexample was found". The halting equivalence now rests on the Lean proof, not on
these tests.

The tests found no counterexample. They found one false sentence and several steps that the
first edition asserted without an argument: 13 remarks, listed in the README of commit 792ae9d.
The second edition answers each remark; [`CHANGES.md`](CHANGES.md) says where. The revised text
was not tested again. The section numbers below are those of the first edition, which the
second edition keeps.

### The reduction rules and the pattern (`paired/Local.md`, `crossing/Marker.md`, `paired/Supply.md` Sections 1 to 3 and 5.6)

| Test | Result |
|---|---|
| All 1,033,412 terms up to 14 leaves: normal forms, and that two enabled innermost redexes are disjoint, persist and commute | No exception |
| 310,571 calls: every return contains its argument as a proper subterm. 25,040 calls of a sealed function on a large argument | No exception. None of the 25,040 calls returns. |
| Every displayed identity and table row of `Local.md` and of `Theorem.md`, Sections 5 and 6, with opaque normal parameters: 103 checks | No failure |
| All branches of the call diagram of 19 small seeds, 600,000 distinct calls each | No update other than those the note lists |
| Search for a false match: 129 histories (parallel ticks, random and biased schedules), 3,455,788 contractions, every subtree of every tree tested, 146,309,350 tests | D occurs only in seeds where a marked sign can meet the last negative sign. No match in seeds without a mark, with tower index 11 in place of 10, with a wrong base, or with a second tag that resembles B. |
| The criterion "D exists exactly when the last negative sign is called on a bracket and a marked positive is reachable in it": 1.72 million calls | 15,847 predicted openings, 3,412 match arguments, no difference in either direction |
| The intended route: 15 routes, 241,674 contractions, each one validated as an enabled innermost redex | The contraction counts of the note are reproduced. On the 8 routes that end in a match, D appears on the last contraction and not earlier. The 7 other routes have no D. |
| The address claim of `Supply.md` 5.6 on 132 deliveries and on all branches near five routes, about 11.8 million calls | No violation |

### Every branch, not only the intended route (`paired/Supply.md` Sections 4 and 5, `crossing/Trace.md`)

Cost means the number of compiler invocations. On the test words the intended route to a match
needs cost 4.

| Test | Result |
|---|---|
| A field-level model of the construction, written by the tester, against literal reduction: up to cost 1 with k = 7 and up to cost 2 with k = 2 (343,041 literal calls in the largest complete run) | Every acting state covered, no anomaly |
| That model, all branches up to cost 3, on four small sets of words: 8,366, 802,224, 1,244,024 and 811,557 states | No violation of the menu theorem, of 5.5 or of 5.6 |
| The same checker on a set of words that violates the hypotheses | It reports 19 violations. So the checker can fail. |
| Literal saved inputs: 51, 915, 1,712 and 2,171 inputs, the last from 2.5 million calls with k = 7 | No violation of the menu theorem |
| Trap: a set of words with no successful reading of any single list, where a reading of two different lists would give a match | No match: all branches up to cost 3, the intended route with all other branches up to cost 5, and random runs up to cost 6 |
| Control: a set of words where a match is expected | 8 literal calls of the shape D in 969,509 literal calls |
| The numerical facts that `Trace.md`, Section 1, uses, on a word of the note with k = 107 | They hold |

### The sign readings and the machine layer (`crossing/Locks.md`, `arithmetic/Rails.md`, `crossing/Theorem.md` Sections 1 to 4)

| Test | Result |
|---|---|
| The three lock words recomputed with independent code | The hashes agree. Length 6,000, weight 0, every fragment weight at most 2 in absolute value, all 35,238 factors of length 128 distinct. Off the intended alignment the longest opposite stretch is 52. |
| A reading engine written by the tester, against explicit search on 60 random instances | Equal |
| All lists of palette packets up to 17 packets, on a row format without machine content and without guesses (28,486 games) | Accepted: the true history and 16 lists with a passage in the reverse direction. The real row automaton rejects these 16 by its guesses. |
| Every alternative that `Rails.md`, Section 1, permits at an entry, at every entry: 547 changed lists, 307 viable prefixes and 150 of their extensions | Only the true list is accepted |
| The real row automaton for two small machines: true histories, and 344 wrong lists (wrong top symbol, state, row kind, data, guesses or header; skipped, repeated or exchanged rows; early end; wrong width) | The true histories are accepted. 18 wrong lists are accepted; all 18 differ from a true history only in a guess about a row that does not exist. They report no false halt and no wrong step. |
| Full size: locks of 6,000 signs, k = 15,612,500, the true history and all 243 lists that deviate in one packet | Equal to the packet-level prediction in every case |
| 13,312 common starting points of the two readings outside the launch padding | None succeeds |
| Common starts inside the private word of a writer, at every run of the word: on the format without machine content (10,229 starts on true histories; all 21 packets with every palette list; 880,572 starts with the alternatives present), on two real machines (206,195 starts), and at full size (1,090,894 starts) | None succeeds |
| The pairs that a writer can leave at its first return (its base beside K, or beside a suffix of the same packet), and every start in the launch word other than the padding | None succeeds. The start in the padding succeeds every time. |
| Pairs of fields of unrelated origin, at the sign level only: a true block beside a suffix Sᵢ, two suffixes, K beside a suffix | A true block beside Sₖ can succeed: 123 of 2,686 pairs, of which 21 are the states of the true reading. No other pair succeeds. So the sign readings alone do not give soundness; the proof needs the origin of the pair (`Supply.md` 5.5, `Trace.md` Section 3; in Lean `FullPayment.lean`, `MenuSteps.lean`, `Boundary.lean`, `Sound.lean`). |
| The row automaton against an independent simulator of two-stack machines: 111,800 rows, 8 machines, pops on an empty stack, replacements of length 0, 1 and 2 | Equal |
| The sign slots against a direct statement of the vertical test: 245,000 pairs | Equal |
| All accepted lists of real packets up to 13 rows, 8 machines with 3 inputs each: 218,452 nodes, 414 accepted lists | Every row D and the final row lie on the true orbit of the machine. The halt tag appears only after a halt. Rows Q off the orbit occur, up to 7 in a case, before a passage in the reverse direction; they report nothing. |
| Parameters across `Rails.md`, `Supply.md` and `Trace.md`, on the words of one real machine | Consistent. The word hypotheses of `Supply.md`, Section 5, hold. |

### Limits of these tests

* All branches were explored completely only up to cost 3, and only for words with k ≤ 7. The
  trap above is complete only to cost 3; beyond that the runs were restricted or random.
* The real compiler tables (452 slots and more) were not used in the full-size reading.
* That the reading rules of `Rails.md`, Section 1, describe S reduction was compared with
  literal reduction only up to cost 2.
