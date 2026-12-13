# Supplement 2: a fixed two-hole pattern for halting

Added on 13 December 2026. This folder holds one research note with its programs. The paper
[`../Proof.md`](../Proof.md) (version 1.3) and the first supplement
[`../supplement`](../supplement/README.md) do not depend on it and are unchanged.

**Status: a proposed proof. It is not machine-checked and no human expert has reviewed it.**
Three adversarial test sessions found no counterexample. They also found one false sentence and
several steps that the note asserts without an argument. All of these are listed below.

A test can find an error. It cannot prove a statement about all inputs. Read every count below
as "no counterexample was found", never as a proof.

## The statement

Notation: `[x] = S x`, `P(x,y) = S x y`, `Tᵢ` is S under i brackets, and a dot is one more
application. Fix

    G = P([S],[S])        O = P([P([G],[G])],S)
    B = P(O,T₉)           A = P(O,T₁₀)
    D = P([A],[*]) · P(B,[*])

The two stars are independent holes that match any subtree. The note claims an effective
encoding E of deterministic two-stack machines with their inputs as closed S trees such that
these four statements are equivalent:

1. The machine halts on the input.
2. Some finite sequence of single innermost contractions from E reaches a tree that contains D.
3. Every fair innermost schedule from E reaches a tree that contains D.
4. Some iterate of the parallel innermost tick from E contains D.

The test is a literal search for D as a subtree. It uses no path to the match, no machine
table, and no comparison between the two holes. A fixed walk from the match reads the final
stacks. A second version of the statement reports every machine step by a tagged call of the
same shape.

## What is here

Read the files in this order. The links inside the notes use these three folders.

| File | Content |
|---|---|
| [`crossing/README.md`](crossing/README.md) | The note's own overview |
| [`crossing/Theorem.md`](crossing/Theorem.md) | The statement, the machine model, the row format, soundness and completeness, reading the output |
| [`paired/Local.md`](paired/Local.md) | The reduction rules that are used: returns, the nonreturn lemma, the table of calls |
| [`paired/Supply.md`](paired/Supply.md) | The seed, the intended route (reserve, delivery, write, launch), what the other branches can deliver, the menu theorem |
| [`crossing/Marker.md`](crossing/Marker.md) | D can arise only when the last negative sign is opened with the marked positive sign as partner |
| [`crossing/Locks.md`](crossing/Locks.md) | Three lock words of 6,000 signs and their certificate |
| [`arithmetic/Rails.md`](arithmetic/Rails.md) | The sign words, the two readings, the entry lemma and the colour lemma |
| [`crossing/Trace.md`](crossing/Trace.md) | Every S history with a match gives one synchronized reading of one list |
| [`crossing/Guide.md`](crossing/Guide.md) | The compiler and how to run the programs |

The files are unchanged copies of the text that was tested. Known errors are listed below and
are not corrected in the files. The note's overview mentions an HTML edition. It is not
included here.

### How the construction works, in short

The construction is guess and verify. One seed can write every finite list of packets. A list
is a candidate history of the machine: rows of two kinds alternate, and each row describes one
configuration. Two readings of the same list, one row apart, compare each row with the next.
Every token of a row is a word of positive and negative signs. A step of the two readings
consumes one positive and one negative sign together, or deletes one positive sign. The pattern
D appears when the marked positive sign of the last row header meets the last negative sign of
the list. The note claims that this can happen only for a true halting history.

### Relation to the paper and to the first supplement

| Result | Test for halting | Where the machine table is |
|---|---|---|
| Theorems 1 and 2 (paper, Lean-checked) | A regular tree test that follows a path | In the test |
| Theorem 3 (first supplement) | A fixed first-order test that follows a path of unbounded length | In the term |
| This note | One fixed pattern with two holes, anywhere in the tree | In the term |

* Theorem 4 of the first supplement shows, given the decidability of normalization, that no
  finite list of exact trees can signal halting under innermost reduction. It does not cover
  patterns with holes of unbounded size. The pattern D has two such holes. The two results do
  not contradict each other.
* The first supplement leaves a goal open: to select the true cell without a path (G3). This
  note does not reach that goal in that form. It uses a different construction, and it says
  itself that it does not change the earlier linked-stack program.
* The machine model is a finite control with two stacks. `crossing/Theorem.md`, Section 1,
  gives the simulation of a one-tape machine.

### Limits that the note states itself

* All four statements are for innermost reduction. The note makes no assertion for outermost
  contractions.
* The match is an event. The matching application is an enabled redex and the next contraction
  can remove it. An observer must test every tree of the history.
* Wrong candidate histories exist inside the term and are reduced as well. Only the pattern D
  is claimed to be reliable.
* The constants are very large. For the four example machines of the tests the words of one
  seed have between 2·10¹⁵ and 10¹⁷ signs. No program reduces a whole machine to its halt, and
  none can at this size.

## Who wrote what

* **ChatGPT** (OpenAI) wrote the note and all programs in this folder.
* **Claude** (Anthropic, model Claude Fable 5.2) wrote this README. It ran the tests reported
  below in three separate sessions and one follow-up, each with the instruction to break one
  part of the note.
* **Boris Tumarkin** directed both systems and passed the output of each one to the other.

The adversarial tests used programs written for each test, with reducers and models that are
independent of the note's programs. Those test programs are not in the repository. The counts
below are given as they were logged.

## What was tested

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
| All lists of palette packets up to 17 packets, on a row format without machine content and without guesses (28,486 games) | Accepted: the true history and 16 lists with a passage in the reverse direction. The real row automaton rejects these 16 by its guesses (see remark 3). |
| Every alternative that `Rails.md`, Section 1, permits at an entry, at every entry: 547 changed lists, 307 viable prefixes and 150 of their extensions | Only the true list is accepted |
| The real row automaton for two small machines: true histories, and 344 wrong lists (wrong top symbol, state, row kind, data, guesses or header; skipped, repeated or exchanged rows; early end; wrong width) | The true histories are accepted. 18 wrong lists are accepted; all 18 differ from a true history only in a guess about a row that does not exist. |
| Full size: locks of 6,000 signs, k = 15,612,500, the true history and all 243 lists that deviate in one packet | Equal to the packet-level prediction in every case |
| 13,312 common starting points of the two readings outside the launch padding | None succeeds |
| Common starts inside the private word of a writer, at every run of the word: on the format without machine content (10,229 starts on true histories; all 21 packets with every palette list; 880,572 starts with the alternatives present), on two real machines (206,195 starts), and at full size (1,090,894 starts) | None succeeds |
| The pairs that a writer can leave at its first return (its base beside K, or beside a suffix of the same packet), and every start in the launch word other than the padding | None succeeds. The start in the padding succeeds every time. |
| Pairs of fields of unrelated origin, at the sign level only: a true block beside a suffix Sᵢ, two suffixes, K beside a suffix | A true block beside Sₖ can succeed: 123 of 2,686 pairs, of which 21 are the states of the true reading (see remark 13). No other pair succeeds. |
| The row automaton against an independent simulator of two-stack machines: 111,800 rows, 8 machines, pops on an empty stack, replacements of length 0, 1 and 2 | Equal |
| The sign slots against a direct statement of the vertical test: 245,000 pairs | Equal |
| All accepted lists of real packets up to 13 rows, 8 machines with 3 inputs each: 218,452 nodes, 414 accepted lists | Every row D and the final row lie on the true orbit of the machine. The halt tag appears only after a halt. Rows Q off the orbit occur, up to 7 in a case, before a passage in the reverse direction; they report nothing. |
| Parameters across `Rails.md`, `Supply.md` and `Trace.md`, on the words of one real machine | Consistent. The word hypotheses of `Supply.md`, Section 5, hold. |

### The note's own programs

`python -B reproduce.py` in the folder `crossing` runs six programs. On 13 December 2026 with
Python 3.12.9 each of the six gave output identical to `crossing/results.txt`. These programs
test parts of the construction at reduced size and on the intended route.

### Not tested

* No whole machine was reduced to its halt, at any size.
* All branches were explored completely only up to cost 3, and only for words with k ≤ 7. The
  trap above is complete only to cost 3; beyond that the runs were restricted or random.
* The real compiler tables (452 slots and more) were not used in the full-size reading.
* That the reading rules of `Rails.md`, Section 1, describe S reduction was compared with
  literal reduction only up to cost 2.
* The converse direction of `Trace.md`, Section 5, was replayed on one instance only.
* The size of the S tree and the time to build it were not measured, only the numbers of signs.
* Nothing is formalized in a proof assistant.

## Known errors and remarks

1. `paired/Supply.md`, Section 6, says that the words of `double.py` satisfy the hypotheses of
   Section 5. They do not: two of the words contain a positive run of length c + 1 (22, 25, 49
   and 97 signs for k = 7, 8, 16 and 32). No effect was found. Among the 811,557 states of the
   complete exploration of these words, none violates the menu theorem.
2. The word "fair" is not defined. The proofs hold with this meaning: every enabled redex is
   contracted after finitely many steps.
3. `crossing/Theorem.md`, Section 4, allows a passage from a row D to the next row Q in the
   reverse direction. There the next row is shorter, so "each row has one more token" is not
   true of the physical rows. The last cell of that row D is then never compared (655 cases in
   the search above), and the argument needs that its content is forced. A change of row kind
   across such a passage is excluded by the guesses, which the text does not say. In the search
   above, no accepted list has a row D or a final row off the true orbit.
4. `arithmetic/Rails.md`, Section 7, holds for the launch word only if "packet" is read as the
   last packet of the launch.
5. `crossing/Trace.md`, Section 3, uses "fewer than L positives in a row" for the b entrance.
   The step needs more: fewer than L positives before the third negative of b. This stronger
   fact holds for the layout; the number is at most 4.
6. `crossing/Trace.md`, Section 4, and `crossing/Theorem.md`, Section 4, exclude every common
   start of the two readings outside the launch padding in one sentence that cites
   `Rails.md`, Sections 7 and 8. One of the cases is a start inside the private word of a
   writer, which `Rails.md` does not treat. A test of these starts found none that succeeds
   (see the table). The written argument is still missing.
7. `arithmetic/Rails.md`, Section 5, entry lemma: its hypothesis on the other reading is
   asserted at every arrival. It is not derived as an invariant of the readings.
8. `paired/Supply.md`, Section 5: the terms "compiler interval" and "sterile work" and the end
   of a private interval are not delimited. The paragraph on a change of strand in 5.2 and
   Section 5.3 are stated with little argument. Fields are identified "by origin"; the note
   does not argue that two equal trees of different origin cannot exchange roles. All of this
   was tested as described above, not proved.
9. `paired/Local.md`, Section 2, last paragraph, and `crossing/Marker.md`, Sections 2 and 3,
   argue completeness by a list of cases without a stated invariant. For the main claim of
   `Marker.md` a tester gave a shorter argument: every node outside the two starting operands
   has a right child with at least as many leaves as the starting argument, so the small trees
   [B] and [[A]] are never built again; a node [B] · q then arises only as a child call of the
   last negative sign on a bracket, and a node [[A]] · q only from a marked positive sign on a
   bracket; so every occurrence of D is an enabled redex of a marked positive sign on the
   opened last negative sign.
10. `paired/Supply.md`, Section 4, "Final run", is short. It is the source of the bound
    c − a = k, which has a margin of exactly one sign.
11. Packets that are not in the palette can pass: a mark on another header, or the other form
    of a tail, on an otherwise true history. The compiler cannot write such packets. Soundness
    therefore needs the palette exactly as `Rails.md`, Section 3, and `Theorem.md`, Section 3,
    define it.
12. The 18 accepted wrong lists of the test with the real row automaton carry a wrong guess in
    the final row about a following row. No such row exists, and `Rails.md`, Section 3, leaves
    that guess free. They do not report a false halt or a wrong step.
13. The sign readings alone do not exclude a true block beside a suffix Sₖ of unrelated origin.
    In the test, 102 such pairs give a successful reading. The smallest one reads no list at
    all: a packet with the marked header as the block, beside the suffix Sₖ of the last grant of
    the terminal packet. The note says this itself (`Trace.md`, end of Section 4, and
    `Rails.md`, end of Section 7). Soundness therefore rests on the origin claim of
    `Supply.md` 5.5 and on the backward tracing of `Trace.md`, Section 3: such a pair can arise
    only at the end of a packet, beside that packet's own continuation, from the other reading.
    The claim 5.5 was tested on all branches up to cost 3 with no violation. It is the step of
    the proof that carries the most weight.

## How to run

Python 3.10 or newer, standard library only, assertions enabled.

    cd crossing
    python -B reproduce.py

The six programs take less than a minute together. `crossing/results.txt` holds the expected
output. `crossing/Guide.md` explains the compiler and what each program checks.
