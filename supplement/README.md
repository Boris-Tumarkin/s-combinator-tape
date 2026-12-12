# Supplement: further results

This folder holds results that go beyond the paper [`../Proof.md`](../Proof.md). The paper does
not depend on them: Theorems 1 and 2 and their machine check stand without this folder.

| | Paper (Theorems 1 and 2) | This supplement |
|---|---|---|
| Proofs | In the paper | In the notes of this folder |
| Lean 4 check | Yes, with the limits stated in Section 8 of the paper | No |
| Other checks | Python and Wolfram Language programs | The Python programs of the notes, and adversarial tests by a second AI system |

A test can find an error. It cannot prove a statement about all inputs. Read every count below
as "no counterexample was found", never as a proof.

## What is here

| File | Result |
|---|---|
| [`sections-9-11/Section9.md`](sections-9-11/Section9.md) | **Theorem 3, the program in the term.** A compiler maps a deterministic one-tape machine M and an input w to one closed S term. Two fixed first-order tests on raw trees, Φ and Φ⁺, contain no machine table. M halts on w if and only if some parallel innermost iterate passes Φ, if and only if some innermost reduct passes Φ, if and only if some unrestricted reduct passes Φ⁺. A fixed decoder, also without the table, reads the final tape from an accepting snapshot. |
| [`sections-9-11/Section10.md`](sections-9-11/Section10.md) | **Theorem 4, no finite marker.** Given the decidability of normalization for S terms (Waldmann), it is decidable whether a tree from a finite list of exact finite trees ever occurs as a subtree under innermost reduction. So under innermost reduction no finite list of exact marker trees can signal halting, even a list computed from the machine and the input. |
| [`sections-9-11/Section11.md`](sections-9-11/Section11.md) | **Two control systems.** For leaf splitting, and for a rule with the left-hand side of S that copies and rotates its operands, reachability of a regular tree language is decidable. |
| [`sections-9-11/Gates.md`](sections-9-11/Gates.md) | **Return gates and the leftmost strategy.** A gate that answers by whether an expression returns cannot compare a proposed code with two or more stored codes held in single carriers. The guarded detectors Φ⁺ and H⁺ do not accept along leftmost-outermost reduction. The one exception, for H⁺, is a machine that starts in a halting control. |
| [`equality-gate/Gates.md`](equality-gate/Gates.md) | **A two-way gate in pure S.** A closed S construction compares a stored bit with an offered bit under innermost reduction. On a mismatch the protected packet is never applied. On a match it is released. With three such gates at each tape crossing, the path test of Theorem 3 compares nothing with stored data. |
| [`checks/gate_check.py`](checks/gate_check.py) | An independent program for the four cases of that gate, written from Section 2 of the gate note alone. |

### Relation to the paper

In Theorems 1 and 2 a finite transition table is compiled into the detector: the table of the
given machine, or the table of one fixed universal machine. The S term supplies the tape
(Section 6 of the paper, "Where the program and the memory reside"). Theorem 3 moves the table
into the term. Its tests and its decoder contain no table and are the same for every machine.

### Limits that the notes state themselves

* The tests of Theorem 3 verify a path of unbounded length. Branches for wrong proposals still
  develop in the term. The test selects the consistent path.
* Theorem 4 concerns exact trees. Patterns with holes that can absorb subtrees of unbounded size
  are not covered. The note states that the theorem gives no negative conclusion about
  universality under the detection-and-output criterion of the challenge.
* The gate result starts at the selected call. Section 8 of the gate note gives a wrong proposal
  that reaches the next action through another site. The detector must therefore still check
  the route. Selecting the site without a path is open (goal G3 below).
* Theorem 3 and the gate result are for innermost reduction, and Φ⁺ is for existence of a
  witness among unrestricted reducts. No result here is for leftmost-outermost reduction.
  `sections-9-11/Gates.md` proves that the guarded detectors fail along that strategy. This
  agrees with the scope table of the paper, which makes no assertion for that order.

## How to read the notes

The notes were written after Sections 1 to 7 of the paper were frozen, in answer to review
notes. They are unchanged copies of the text that was tested. Known errors are listed below and
are not corrected in the files.

| Words in the notes | Meaning |
|---|---|
| "the frozen paper", Sections 1 to 7, Lemmas 0 to 6 | The paper `../Proof.md` |
| "the brief" | The review notes that the author passed to the system that wrote the notes |
| "D", "E" | Labels of two questions of the brief: "D" asks whether S itself can discard wrong branches, "E" lists optional questions |
| G1, bit gate | A crossing whose expected bit differs from the stored bit never exposes its continuation |
| G2, pointer gate | The same for a wrong guess of the pointer |
| G3, cell selection | Only the true top cell of the requested stack launches the continuation, so that halting is "a stop is exposed somewhere" |
| "the supplied control_experiment.py" | `sections-9-11/control_experiment.py` |

The two files named `Gates.md` are different notes. The one in `sections-9-11` is earlier and
reports G1 to G3 as open. The one in `equality-gate` reaches G1 and G2 at the selected call.

## Who wrote what

* **ChatGPT** (OpenAI), the system that wrote the text of the paper, wrote the notes and the
  programs in `sections-9-11` and `equality-gate`, except `control_experiment.py`.
* **Claude** (Anthropic, model Claude Fable 5.2) wrote `control_experiment.py`,
  `checks/gate_check.py` and this README. It ran the tests reported below in separate sessions,
  each with the instruction to break the result.
* **Boris Tumarkin** directed both systems and passed the output of each one to the other.

The adversarial tests used programs written for each test. Those programs are not in the
repository. The counts below are given as they were logged. No human expert has reviewed these
notes.

## What was tested

| Part | Test | Result |
|---|---|---|
| Theorem 3, construction (9.1 to 9.6), first version without the width header | 615 machines, 11,350 machine and input pairs, parallel ticks | All 6,757 halting pairs accepted. None of the 4,593 pairs that do not halt within 30 steps accepted. |
| | Exhaustive innermost adversary, 163 pairs, about 4.0 million strategies | One surviving outcome in every case |
| | Literal single-step schedules chosen to be unfair, 204,988 reducts | No false accept. Five pairs reached the time limit. |
| Decoder (9.7), width header (9.4) | 3,123 halting pairs, machines with 2 to 5 states and 2, 3, 4, 5 or 8 symbols | Decoded tape equal to the simulated tape in every case, without the table |
| Automaton (9.9) | Rebuilt with independent code, and built again from the text of 9.5 | 309 reachable states, 231 minimal, transition monoid of 55,699 elements, aperiodic. Equal to the automaton of the note. |
| Unrestricted reduction (9.8) | 1,051,176 changed trees, test Φ⁺ at every address | No false accept |
| | About 9.7 million local unrestricted reducts | Every reading that Φ⁺ accepts is genuine |
| Theorem 4 (Section 10): lemma, birth of an occurrence, stopping test | All 82,500 closed terms up to 12 leaves under parallel ticks, tree sizes m = 2 to 10, and 450 random terms with 14 to 22 leaves | The stopping test always stops, at tick 59 at the latest. In at least 44 further ticks no tree of a listed size appears that was not there before. |
| | `markers.py` against a long independent run: 686 terms, 6,894 target trees, 1,734 of them with redexes | No difference |
| Normalization table used by Theorem 4 | 1,033,412 terms up to 14 leaves, 80,000 random and 110,000 guided larger terms, against real evaluation | No disagreement. All 397,664 terms that the table calls normalizing reach a normal form. None of the 635,748 others does. |
| Single-step procedure (10.3) | Implemented from the text. 6,918 terms for each of four tree sizes, against a search over all interleavings | It never missed a subtree. 4,886 exact matches where the search was complete. |
| Remark on sealed tags (10.4) | 294,294 pairs of a function and a sealed input | No function's return depends on the tag |
| Leaf splitting (11.1) | `control_experiment.py`: 428 automata, 5,564 comparisons with exhaustive search. A second independent test: 5,744 closure comparisons and 39,744 parallel comparisons | No difference. The bound j = m − 1 is attained. |
| Rotation rule (11.2) | Fixed point of the note against exhaustive search, 19,584 instances | No difference |
| Return gates (`sections-9-11/Gates.md`) | The finite facts of the proof recomputed with independent code. The premise that state 38 of the table means "no normal form", on 23,714 trees | No difference |
| Local gate (Section 2 of the gate note) | `checks/gate_check.py`: all innermost schedules to 60 steps, four cases, one packet with marked and with plain leaves | Mismatch: 61 and 1,831 trees, packet never applied, no exit. Match: packet released, exit at parallel tick 6 and 11, and it stays. |
| | 59 copies of that program with one planted error each | All 59 detected |
| Gate identities (Sections 3 to 5 of the gate note) | 158 identities by literal contraction with an independent evaluator | No failure |
| Machine with gates, soundness | Exhaustive innermost adversary, 81 pairs. Parallel ticks, 512 pairs that do not halt | One outcome each, equal to the simulation. None accepted. |
| Machine with gates, completeness | Parallel ticks, 748 halting pairs. 384 decoded tapes | All accepted. All tapes equal to the simulation. |
| Path language of the gate detector (Section 6 of the gate note) | Made deterministic, 13,411 states. 8,403 searches on real trees. 7,326 gates. | No second route exists. Every search has exactly one result. A gate passes only on a match. |
| Reader of the gate note (`equality-gate/readout.py`) | Read line by line | It never extracts the stored bit, the pointer or the written bit, and it compares nothing. Stored data steer only the navigation. The route is chosen from tree labels, which carry the proposed bit. |

Not tested: reduction orders other than innermost for the gate note, the leftmost-outermost
calculation of `sections-9-11/Gates.md`, machines above 5 states or 5 symbols, inputs longer
than 4 symbols, the first-order formulas as formal sentences, and the time bounds. The fast tests of the gate machine rely on the divergence test of Lemma 1 of the
paper. The slower literal tests do not.

## Known errors and remarks

1. `equality-gate/Gates.md`, Section 9, says 336 bit crossings for the input 1111. The number
   of crossings is 318. The value 336 counts events: 318 crossings, 17 restarts and the halt.
2. `Section9.md`, 9.4, does not discuss the header width h = 1. In that case the header of the
   first cell is the stop action. On innermost reducts this is harmless. After one contraction
   that is not innermost, a constructed configuration lets Φ read it as a stop. Φ⁺ rejects it.
3. On a reduct of a halting start term that is not innermost, Φ can accept and `decode.py`
   raises a TypeError. This is outside the innermost part of Theorem 3. Φ⁺ rejects that tree.
4. The local test J★ of 9.8 is necessary. With the weaker guard in its place, a constructed
   configuration accepts a wrong bit.
5. The monoid certificate of 9.9 is for the plain path language. A tester built the guarded
   version separately: 231 states, monoid of 53,845 elements, aperiodic.
6. The first test of the construction left four remarks on the reader and on the audit program.
   None is against the theorem. They were not checked again against the final text.
7. `Section10.md`, 10.4, says that a version of Theorem 3 with a finite list of exact marker
   trees is impossible. Read this as a statement for innermost reduction, given the decidability
   of normalization. The argument does not cover a criterion over every fair schedule, and it
   does not cover the unrestricted test Φ⁺.
8. `Section10.md`, 10.3, does not name the steps of its finite graph search. They are single
   innermost steps over all interleavings. The case of a leaf is not stated.
9. `Section10.md`, 10.2, Termination, leaves one step unwritten: after the last contraction with
   a small argument, a marked application fires with a large argument, so its contractum carries
   no marks.
10. `markers.py` uses that state 38 of the table means "no normal form". This follows from the
    table alone and was checked. That every other state means "has a normal form" rests on the
    cited theorem and on the tests above. The table was not compared with the figure of the
    cited paper.

## How to run

Python 3.10 or newer, standard library only, assertions enabled. Run each program from its own
folder.

    cd sections-9-11
    python dfa.py
    python local_checks.py
    python verify.py
    python gates.py
    python test_inline.py
    python markers.py
    python rotation.py
    python control_experiment.py

    cd ../equality-gate
    python truth.py
    python bypass.py
    python quick.py
    python indexed_run.py
    python test_run.py

    cd ../checks
    python gate_check.py 60 6 300000

`indexed_run.py` and `test_run.py` take about four minutes each, `verify.py` and `test_inline.py`
two to three minutes, the other programs a few seconds. Each folder has a `results.txt` with the
output recorded from this folder on 12 December 2026 with Python 3.12.9. For every program that
the notes' own records cover, the output is identical to that record.

| Program | What it does |
|---|---|
| `sections-9-11/inline.py`, `machines.py` | The compiler of Theorem 3 and three example machines. Only the compiler receives the transition table. |
| `star.py` | S trees, the parallel innermost tick, and a lazy evaluation for large snapshots |
| `readout.py` | The fixed path test. It receives no machine description. |
| `paths.py`, `intervals.py` | All accepting paths on explicit snapshots, with the guarded variant, and the interval check of a proposed halt path |
| `decode.py` | The decoder of 9.7 |
| `dfa.py` | The automaton and the transition monoid of 9.9 |
| `local_checks.py` | Literal local reductions and short complete parallel runs |
| `verify.py` | Compares the addresses accepted by the automaton with the reader's result, and decodes the tapes |
| `test_inline.py` | Replay of three machines on 31 inputs each against a reference simulation |
| `markers.py` | The stopping test of Theorem 4 and the normalization table |
| `gates.py` | The finite facts of `sections-9-11/Gates.md` |
| `rotation.py`, `control_experiment.py` | The two control systems |
| `equality-gate/inline.py`, `machines.py`, `star.py` | The compiler with gates, the same example machines and the same evaluator |
| `equality-gate/readout.py`, `indexed.py` | The reader of the gate note and its earlier form |
| `equality-gate/decode.py`, `marker.py` | The decoder, and a check of the slot markers on an accepted path |
| `equality-gate/truth.py` | The four cases of the gate on raw trees, independent of the compiler |
| `equality-gate/bypass.py` | Literal witnesses, with the bypass of Section 8 of the gate note |
| `equality-gate/quick.py` | Check of the reader and the decoder |
| `equality-gate/indexed_run.py`, `test_run.py` | The 93-input suites with the earlier and the simplified reader |
