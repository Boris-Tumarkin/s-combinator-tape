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

**Status.** Not peer reviewed and not formalized in a proof assistant. Every check reported in the
paper can be run again with the programs here. Releases are frozen versions; later fixes get a new
version number and a list of changes.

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
