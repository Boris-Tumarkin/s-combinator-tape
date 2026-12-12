# A tape in pure S reduction

Proposed solution to the [Wolfram S Combinator Challenge](https://www.combinatorprize.org/).
Author: Boris Tumarkin. 12 December 2026.

Read [Proof.pdf](Proof.pdf) (or Proof.html, Proof.md: the same paper). Section 8 of the paper states
who did what.

**Claim in one paragraph.** The single rule `S x y z -> x z (y z)` is enough for universal
computation in this sense: there is one fixed finite-state tree test H and a linear-size encoding E
of words into closed S terms such that a fixed universal Turing machine halts on w exactly when
some iterate of E(w) under plain parallel innermost reduction lies in H (Theorem 1; the same holds
for every fair innermost order). No controller chooses the reduction steps. A guarded test H+ gives
the same equivalence over all reducts in any order (Theorem 2).

**Status.** Not peer reviewed. Machine-checked in Lean 4 (folder lean): Theorem 2 as stated, and
the halting part of Theorem 1 (no false positive on any finite innermost reduct; on every fair
innermost schedule and on the parallel ticks a halting run is detected and stays detected), with
all the lemmas, the soundness of both detectors and their regularity. Not formalized: the output
reading of Theorem 1 (the decoded trace and the output word), the bound on parallel time, the
existence of a universal Turing machine, and Sections 6, 7.6 and 8. Section 8 of the paper and
lean/README.md state the exact limits. Every check reported in the paper can be run again with the
programs here. Releases are frozen versions; later fixes get a new version number and a list of
changes.

**Versions.** v1.0 (12 December 2026): first version. v1.1 (12 December 2026): adds the Lean 4
check listed under Status; the mathematical text is unchanged.

**Licence.** Programs: MIT (see LICENSE). Paper (Proof.md, Proof.html, Proof.pdf): CC BY 4.0,
<https://creativecommons.org/licenses/by/4.0/>.

## Contents

| Path | What it is |
|---|---|
| Proof.pdf, Proof.html, Proof.md | The paper |
| wolfram/STape.wl | Wolfram Language package for the whole pipeline |
| wolfram/run_selftest.wls | Runs the 68 checks of the package |
| wolfram/selftest-output.txt | Output of that run in Wolfram Language 15.0.0 |
| wolfram/stape_ref.py | Python twin of the package; source of its expected numbers |
| star.py, tape.py, automaton.py | S trees, the encoding, the two detectors (Python) |
| local.py, stages.py, certificates.py, histories.py, audit.py, demo.py, check.py | Tests of the paper |
| results.txt, review-checks.txt | Recorded outputs |
| review/ | Independent review tools (see below) |
| lean/ | Lean 4 formalization (see the next section) |

## Lean 4

Needs [elan](https://github.com/leanprover/elan); the file lean/lean-toolchain selects Lean 4.36.0.
No other library is used.

    cd lean
    lake build
    lake env lean STape/Audit.lean

`lake build` ends with `Build completed successfully (50 jobs)`, in under two minutes. The second
command prints the axioms behind each main theorem: only propext, Classical.choice and Quot.sound
appear. The two final statements, in lean/STape/Theorems.lean:

    theorem TM.theorem2_statement (hall : ∀ q, q ∈ states) (q0 : Q) :
        ∃ Hp : Tm → Prop, Regular Hp ∧
          ∀ w : List (Fin k), T.HaltsOn q0 w ↔ ∃ t, Red (encode w) t ∧ Hp t

    theorem TM.theorem1_ticks (q0 : Q) (w : List (Fin k)) :
        T.HaltsOn q0 w ↔ ∃ n, T.H q0 (ticks n (encode w))

| File | Paper | Main theorems |
|---|---|---|
| lean/STape/Basic.lean | Sections 1 and 2: terms, the rule at any address, normal values, innermost steps | Step, IStep, Normal |
| lean/STape/Lemma0.lean | Lemma 0; the parallel tick | lemma0_persist, lemma0_return, lemma0_maximal, lemma0_no_infinite, ired_ticks |
| lean/STape/Eval.lean | Returns and fails; consequence for calls; Lemmas 4 and 5 | eval_iff, lemma4_step, lemma4, lemma4_subterm, lemma5_rf, lemma5_root |
| lean/STape/Lemma1.lean | Q, sealed, good; Lemma 1 | lemma1_sealed, lemma1_bad |
| lean/STape/Library.lean | Section 3 values G, B, Iᵢ, Mᵢ, Jᵢ, Kᵢ, menu, P; environments, their two stacks and the input encoding of Section 4 | Env.tm_sealed, encodeEnv_stack_R, encodeEnv_stack_L |
| lean/STape/Check.lean | Sizes of P and of two start terms, compared with wolfram/selftest-output.txt | (three `#eval` checks) |
| lean/STape/Status.lean | The four labels of Section 2; the tests IR and IR+ of Section 7.1 | IR_iff |
| lean/STape/Reduct.lean | Reducts of an application, for innermost reduction and for reduction in any order | ired_app_cases, red_app_cases, pos_fork |
| lean/STape/Rows.lean | The stage patterns used by the table of Lemma 2a | row_fork, row_D, row_G, row_J, row_L, row_cell |
| lean/STape/Lemma2.lean | Path instructions; Lemma 2, parts 1 to 4, for innermost reduction | lemma2_1, lemma2_1_menu, lemma2_2_D, lemma2_2_G, lemma2_3, lemma2_4, lemma2_4_wrapped, Perm.persist |
| lean/STape/Rows19.lean | The 19 rows of the table of Lemma 2a, each for both kinds of reduction | row01_boundary to row19_restartP |
| lean/STape/Lemma3.lean | Lemma 3: the search result and the two stacks after one crossing | Env.stack_find, lemma3 |
| lean/STape/Detector.lean | Section 5 and 7.1: the clauses of the detectors H and H+ (executable) | Machine.clauses, Machine.accepts |
| lean/STape/Machine.lean | The crossing machine on two stacks; Lemma 3 for configurations | cross_cfg |
| lean/STape/Lemma6.lean | Lemma 6, the two-branch check | lemma6, lemma6_test, fork2 |
| lean/STape/Sound.lean | Soundness of H on innermost reducts and of H+ on reducts in any order | sound_plain, sound_guarded |
| lean/STape/Complete.lean | Section 7.5: an accepted innermost reduct exists and stays accepted | complete, complete_permanent |
| lean/STape/Lemma3a.lean | Lemma 3a, head factorization (not used by the other files) | head_factor, lemma3a |
| lean/STape/Count.lean | Flag and clause counts of both detectors for the increment machine; two runs of the detectors | (`#eval` checks) |
| lean/STape/TM.lean | A one-tape Turing machine and the tape convention | TM.halts_iff |
| lean/STape/Fair.lean | Fair innermost schedules; a fair schedule and the parallel ticks overtake every innermost reduct | IRun.cofinal, ticks_cofinal |
| lean/STape/Regular.lean | Bottom-up tree automata with Boolean flags; both detectors are regular | Machine.accepts_regular |
| lean/STape/Theorems.lean | Theorem 1 (halting part) and Theorem 2 | TM.theorem1_halting, TM.theorem1_ticks, TM.theorem2, TM.theorem2_statement |
| lean/STape/Audit.lean | Prints the axioms of 81 main theorems | |

lean/README.md has the full table of statements, every difference between a Lean statement and the
wording of the paper, and the recorded outputs (build-output.txt, audit-output.txt).

Limits of the Lean check. The output reading of Theorem 1 is not formalized: the paper describes
the output reader in one paragraph, without the definitions a formal statement needs. Also not
formalized: the bound on parallel time, the existence of a universal Turing machine (the Lean
theorems hold for every machine), the equivalence of the two-stack tape with a tape indexed by
integers, and Sections 6, 7.6 and 8. That the Lean detectors agree with the Python and Wolfram
Language detectors on every tree is not proved; the build compares their flag and clause counts.

## Wolfram Language

Tested in Wolfram Language 15.0.0 (Wolfram Engine). The package uses only long-standing built-in functions.

    wolframscript -file wolfram/run_selftest.wls

Expected last line: `checks: 68, failed: 0`. It takes about one minute.

A short session:

    Get["wolfram/STape.wl"]
    lib   = SLibrary[{"0", "1", "_"}];
    table = SIncrementMachine[];
    comp  = STuringCompile[table];
    guard = SDetector[{"0", "1", "_"}, "_", comp["controls"], comp["move"], {"scan", 0}, True];
    start = SEncode[lib, Characters["1011"]];
    wit   = SWitnessRun[start, {"scan", 0}, comp["move"], lib, "_", 10^6];
    SDecodeOutput[table, "scan", wit["trace"]]     (* "1100" *)
    SDetect[guard, wit["tree"]]                    (* True: the reduct is in H+ *)
    SDetect[guard, start]                          (* False *)

The symbol s is the S combinator. The rule is `s[x_][y_][z_] :> x[z][y[z]]` (SRule).

## Python tests of the paper

Python 3.10 or later, standard library only, run in this folder with assertions on.

    python local.py
    python stages.py
    python certificates.py
    python histories.py
    python audit.py
    python demo.py
    python check.py

results.txt holds the expected output. `python check.py --large` is a bigger run that needs
several gigabytes of memory.

| Program | What it checks |
|---|---|
| local.py | Literal contractions behind Lemma 2, for 36 tags |
| stages.py | The 19 rows of Lemma 2a on concrete instances; that both tables in the paper list the same positions |
| certificates.py | The false halt of Section 7; 192 three-crossing witnesses; altered reads; outer steps with follow-up steps |
| histories.py | The relation of Section 7.6 against explicit stacks; the size table of Section 8 |
| audit.py | Bottom-up detector against the path reader on full and sparse trees |
| demo.py | A two-way Turing machine (binary increment) read from one snapshot at tick 10,000 |
| check.py | Full parallel trees against lazy views and reference stacks |

## Review tools

These were written separately from the programs above. Three of them take this folder as their
first argument (the dot).

    python review/paper_detector.py .
    python wolfram/stape_ref.py .
    python review/tape_nodes.py 01 24 32 64
    python review/tape_unrestricted.py . 01 1 40 1 - 0 1 10 01

| Program | What it checks |
|---|---|
| review/paper_detector.py | H and H+ evaluated from the equations of Section 5 against automaton.py: 11,212 comparisons, no mismatch |
| review/tape_nodes.py | The label stages of every reader position on its own rebuild of the construction. Arguments: alphabet, crossings per script, scripts, depth |
| review/tape_unrestricted.py | Exact search, within a depth budget, for a reduct in ANY order that carries a detector flag. Arguments: alphabet, script length, budget, guarded 0 or 1, words (- is the empty word) |
| review/tape_modelcheck.py | Shared code of the two programs above |

tape_unrestricted.py with script length 2 and budget 80 needs several gigabytes and up to nine
minutes per word.
