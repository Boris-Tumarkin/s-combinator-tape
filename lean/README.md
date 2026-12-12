# Lean 4 check of "A tape in pure S reduction"

Machine check of the proofs in `../Proof.md` (version 1.3, 12 December 2026; the proofs and
Appendix A are unchanged since version 1.2).
Lean 4.36.0, core library only (no Batteries, no Mathlib). 33 files, about 7,650 non-blank lines.

## Result in short

- `lake build` passes. There is no `sorry`, `admit`, `native_decide` or added axiom in any file.
- `#print axioms` on 144 main theorems shows only `propext`, `Classical.choice`, `Quot.sound`.
- Proved: Lemmas 0, 1, 2 (all four parts), 2a (all 19 rows), 3, 3a, 4, 5, 6, soundness of both
  detectors, existence of witnesses, regularity of both detectors, **Theorem 2 in full**, and
  the **halting part of Theorem 1** (soundness on every innermost reduct, detection on every
  fair innermost schedule and on the parallel ticks, permanence).
- Proved, **with definitions added by this check**: the **output part of Theorem 1**. The paper
  describes the output reader in one paragraph and does not define it. Stage 5 defines a
  reader and the traces (list in "Definitions added for the output reading") and proves, for
  that reader: the decoded trace is a prefix of the machine's trace on every finite innermost
  reduct; it only grows along innermost reduction (monotonicity); every finite prefix is
  decoded from some step on, on every fair innermost schedule and on the parallel ticks; on
  every innermost reduct that H accepts the decoded trace is the whole trace. Whether this
  reader is the one the paper means is a judgement about one paragraph of prose; the
  paragraph's own claims (one-crossing version, uniqueness of the crossing) are each proved.
- Appendix A of the paper states the Stage 5 reader in the paper's notation, with the flags
  indexed as in `Machine.once`. Its four statements are the Lean theorems
  `TM.output_assertions` and `TM.output_at_halt`. See "Appendix A of the paper".
- Not proved, because not formalized: that the test is "effectively constructible" and that
  the reader as a whole is "finite-state" (its flags are proved regular); the parallel-time
  bound; the recursively-enumerable-completeness corollaries for a universal machine;
  Sections 6, 7.6, 8.
- **The paper is therefore not fully verified.** See "Not formalized" below.
- No false statement was found in the paper. See "Problems found in the paper".

## How to run

Needs [elan](https://github.com/leanprover/elan); the file `lean-toolchain` selects Lean 4.36.0.

```
cd lean
lake build                          # builds everything, runs the #eval cross-checks
lake env lean STape/Audit.lean      # prints the axioms of every main theorem
```

## Statement table

Status is one of: proved / stated with sorry / not started. Nothing is "stated with sorry".

### Stage 1. Sections 1, 2 and 7.3

| Statement in the paper | Lean file and name | Status |
|---|---|---|
| Terms, the rule at any address, normal values, innermost steps, addresses | `Basic.lean`: `Tm`, `Step`, `Normal`, `IStep`, `IStepAt`, `Red`, `IRed` | definitions |
| Lemma 0, first sentence: two different enabled redexes persist through one another and commute | `Lemma0.lean`: `lemma0_persist`, `istep_diamond` | proved |
| Lemma 0, second sentence: a return in n contractions forces every maximal innermost reduction to return the same value in exactly n | `Lemma0.lean`: `lemma0_return`, `lemma0_maximal`, `lemma0_no_infinite`, `value_unique` | proved |
| Parallel tick; a tick can be serialized | `Lemma0.lean`: `tick`, `ticks`, `ired_tick`, `ired_ticks` | proved |
| Consequence for calls (the finite return derivation) | `Eval.lean`: `Eval`, `Apply`, `eval_iff` | proved |
| Returns, fails; a failed term stays nonnormal on every innermost prefix | `Eval.lean`: `Returns`, `Fails`, `Fails.ired`, `Fails.not_normal` | proved |
| Q, sealed, good; "sealed implies bad" | `Lemma1.lean`: `inQ`, `isSealed`, `isGood`, `sealed_bad` | proved |
| Lemma 1 | `Lemma1.lean`: `lemma1_sealed`, `lemma1_bad` | proved |
| Labels F, R, L, – | `Status.lean`: `label`, `label_eq_F`, `label_eq_R`, `label_eq_L`, `label_eq_dash` | definitions |
| Lemma 4: failure is invariant under arbitrary S steps in both directions; a term with a failed subterm fails | `Eval.lean`: `lemma4_step`, `lemma4`, `lemma4_subterm` | proved |
| Lemma 5: right-failing persists; after a root contraction both children are right-failing, permanently; neither is ever an innermost redex | `Eval.lean`: `lemma5_rf`, `lemma5_root`, `lemma5_both`, `RightFailing.not_innermost` | proved |

### Stage 2. Sections 3 and 4

| Statement in the paper | Lean file and name | Status |
|---|---|---|
| Library values G, B, Iᵢ, Mᵢ(X), Jᵢ, Kᵢ, menu, P; environments; encoding E | `Library.lean`: `G`, `B`, `tagI`, `cellM`, `J`, `K`, `menu`, `P`, `Env`, `Env.tm`, `encodeEnv`, `encode` | definitions |
| Leaf counts 707, 1414, 3628 | `Check.lean` | checked by `#eval` |
| Lemma 2 part 1 (pair of two failing functions; P·z; menu branch reaches Kᵢ·z) | `Lemma2.lean`: `lemma2_1`, `lemma2_1_P_left`, `lemma2_1_P_right`, `lemma2_1_menu` | proved |
| Lemma 2 part 2 (D(f)·z and G·z) | `Lemma2.lean`: `lemma2_2_D`, `lemma2_2_G` | proved |
| Lemma 2 part 3 (F₀ R L from Kᵢ·X reaches X·Mᵢ(X)) | `Lemma2.lean`: `lemma2_3` | proved |
| Lemma 2 part 4 (the cell: F₀, exactly i R steps, F₀; extra R when wrapped) | `Lemma2.lean`: `lemma2_4`, `lemma2_4_count`, `lemma2_4_wrapped` | proved |
| "Sound as soon as present", "each successful test is permanent" | `Lemma2.lean`: `Sound`, `Reach`, `Perm.persist` | proved |
| Lemma 2a, the 19 rows of the stage table | `Rows.lean` (generic rows), `Rows19.lean`: `row01_boundary` … `row19_restartP` | proved, for both reduction modes |
| Lemma 3 (a crossing represents the new stacks) | `Lemma3.lean`: `lemma3`; at the level of configurations `Machine.lean`: `cross_cfg` | proved |

### Stage 3. Sections 5 and 7

| Statement in the paper | Lean file and name | Status |
|---|---|---|
| Local state: arity status, first-argument status, IR, IR+ | `Basic.lean`: `arity`; `Status.lean`: `first`, `IR`, `IRp`; `Reduct.lean`: `uf`, `vf` | definitions |
| The two detectors H and H⁺ (clauses of Go, Back, Next, Seek, Fork; acceptance) | `Detector.lean`: `Ex`, `Clause`, `holds`, `Machine.clauses`, `Machine.accepts` | definitions, executable |
| Flag and clause counts 4276 / 9637, and 4278 in guarded mode | `Count.lean` | checked by `#eval` |
| Section 5: an accepted innermost reduct means the machine halts (plain detector) | `Sound.lean`: `sound_go`, `sound_plain` | proved |
| Lemma 3a (head factorization, equality of the two sets) | `Lemma3a.lean`: `head_factor`, `lemma3a`, `HRed.pair_unique` | proved |
| Lemma 6 (the two-branch check) | `Lemma6.lean`: `cell_not_IRp`, `lemma6`, `lemma6_test`, `fork2` | proved |
| Section 7.4: soundness of H⁺ on every finite unrestricted reduct | `Sound.lean`: `sound_go`, `sound_guarded` | proved |
| Section 7.5: existence of an accepting innermost reduct, also for a machine initially halted | `Complete.lean`: `complete_go`, `complete` | proved |
| Section 5: "every certified prefix survives further innermost steps" (plain detector) | `Complete.lean`: `Cert`, `Cert.ired`, `complete_permanent` | proved |

### Stage 4. Theorems 1 and 2

| Statement in the paper | Lean file and name | Status |
|---|---|---|
| Turing machine; tape convention (right move = 1 crossing, left move = 3 crossings) | `TM.lean`: `TM`, `TM.step`, `TM.HaltsOn`, `TM.toCrossing`, `TM.halts_iff` | proved |
| Fair sequential innermost schedule; a fair schedule and the parallel ticks overtake every innermost reduct | `Fair.lean`: `IRun`, `IRun.Fair`, `IRun.cofinal`, `ticks_cofinal` | proved |
| "A constant number of Boolean flags per node suffices": H and H⁺ are regular | `Regular.lean`: `TreeAut`, `Regular`, `regular_holds`, `Machine.accepts_regular`; `Theorems.lean`: `TM.H_regular`, `TM.Hplus_regular` | proved |
| The encoding depends only on the alphabet and has linear size | `Theorems.lean`: `encode_leaves_le` | proved |
| Theorem 1, halt test: no false positive on any finite innermost reduct, fair or not | `Theorems.lean`: `TM.theorem1_sound` | proved |
| Theorem 1, halt test: on every fair innermost schedule a halting run is eventually detected and stays detected | `Theorems.lean`: `TM.theorem1_fair`, `TM.theorem1_fair_iff` | proved |
| Theorem 1 / abstract: the machine halts iff some parallel-innermost iterate of E(w) is in H; and it stays in H | `Theorems.lean`: `TM.theorem1_ticks`, `TM.theorem1_ticks_stay` | proved |
| Theorem 1, halting part in one statement | `Theorems.lean`: `TM.theorem1_halting` | proved |
| Theorem 1, output part | see Stage 5 | proved for the reader defined in Stage 5 |
| A fair innermost schedule from E(w) exists (so the fair statements are not vacuous) | `FairExists.lean`: `fair_exists`, `TM.theorem1_fair_nonvacuous` | proved |
| Theorem 2: the machine halts on w iff E(w) →* t for some t in the regular language H⁺ | `Theorems.lean`: `TM.theorem2`, `TM.theorem2_statement` | proved |
| "For a universal machine this gives a single fixed regular target with r.e.-complete reachability" | none | not started |
| Parallel-time bound O(1+\|w\|+k) ticks per crossing (Section 5) | none | not started |
| Section 6 (scope), Section 7.6 (nondeterministic histories), Section 8 (costs) | none | not started |

### Stage 5. The output part of Theorem 1 (Section 5, "Output")

The paper's sentences are in the left column. The reader, the traces and the one-crossing
version are defined by this check; see the next section.

| Statement in the paper | Lean file and name | Status |
|---|---|---|
| "For the one-crossing version terminate Back at the next F instead of recursively asking for further controls. Keep a separate flag for each permissible entry and transition." | `Reader.lean`: `Machine.once` | definition (mine) |
| "From these flags a top-down reader follows a successful path and emits the finite transition output at the next boundary." "No previous output is consulted." | `Path.lean`: `walk`; `Reader.lean`: `Machine.readFrom`, `Machine.read` | definition (mine), executable |
| "On encoded innermost snapshots all successful alternatives give the same crossing by Section 5." | `PathSound.lean`: `der_cross`; `Reader.lean`: `Machine.once_cross`, `Machine.walk_cross` | proved |
| The reader's step is the machine's crossing (control, symbol read, next boundary) | `Reader.lean`: `Machine.walk_cross`, `Machine.readFrom_of_holds`, `Machine.next_cfgOf` | proved |
| Theorem 1: "On any finite innermost reduct of E(w) the decoded trace is a prefix of the machine's trace on w." | crossing machine: `Reader.lean`: `Machine.read_prefix`; Turing machine: `Output.lean`: `TM.output_prefix` | proved |
| Every finite prefix is decoded on some innermost reduct and on all its further innermost reducts (the machine need not halt) | `Reader.lean`: `Machine.Good`, `Machine.good_exists`, `Machine.Good.stable`, `Machine.read_complete`; `Output.lean`: `TM.output_complete` | proved |
| Theorem 1: "On any fair innermost evolution every finite machine prefix is eventually decoded and stays decoded." | `Output.lean`: `TM.output_fair` | proved |
| Theorem 1: "In particular these statements hold for the deterministic parallel ticks." | `Output.lean`: `TM.output_ticks` | proved |
| Theorem 1: "The entire output on halting is then available." | `Whole.lean`: `Machine.once_of_holds`, `Machine.read_whole`, `TM.output_at_halt`; `Output.lean`: `TM.trace_stable`, `TM.output_halting` | proved: on every innermost reduct in H the decoded trace is the whole trace; on fair schedules and ticks this holds from some step on. Membership in H is sufficient, not necessary: a transition is issued at its first crossing, so the whole trace can be decoded before H accepts (run-time check below) |
| "Turing machine ... with output on transitions" | `Output.lean`: `TM.theorem1_output_map` | proved for any function of (state, scanned symbol) |
| Tape convention: "Issue the transition's output only on its first crossing." | `Output.lean`: `TM.firsts`, `TM.decode`, `TM.firsts_ctrace`, `TM.trace_firsts` | definition (mine); relation of the two traces proved |
| Theorem 1, output part in one statement | `Output.lean`: `TM.theorem1_output`; with monotonicity and a word per transition `Mono.lean`: `TM.output_assertions`; the form without fairness `Whole.lean`: `TM.output_at_halt` | proved |
| Section 5: "each successful test is permanent", for every test the reader uses on an innermost reduct of E(w) (not only for the witnesses built by the completeness proof) | `Mono.lean`: `lift_menu`, `lift_K`, `lift_tag`, `lift_bare`, `lift_cell`, `lift_back`, `lift_next`, `lift_seek`, `lift_cross`, `Machine.readFrom_certified` | proved |
| Monotonicity (not a sentence of Sections 1 to 7; statement 2 of Appendix A): if E(w) →ᵢ* t →ᵢ* t′, the trace decoded on t is an initial segment of the trace decoded on t′ | `Mono.lean`: `Machine.read_mono`, `TM.decode_mono` | proved |
| The output statements for a crossing machine (the paper states them for a Turing machine) | `Reader.lean`: `Machine.read_prefix`; `Mono.lean`: `Machine.read_fair`, `Machine.read_ticks`, `Machine.read_halting` | proved |
| Output as a finite word per transition, concatenated; prefix, monotonicity, eventual visibility and whole output on halting in one statement | `Mono.lean`: `Machine.output_assertions`, `TM.output_assertions`, `TM.firsts_eq_flatMap` | proved |
| The reader is one function of the tree: the bound on the number of crossings does not matter, on every tree | `Fuel.lean`: `walk_size`, `Machine.walk_go_back_size`, `Machine.readFrom_fuel`, `Machine.read_eq_fuel` | proved |
| "a finite-state path reading" | `Whole.lean`: `Machine.once_flag_regular` (every flag the reader consults is a regular tree language) | partly: the flags are proved regular; no formal notion of a finite-state top-down reader is stated |

## Definitions added for the output reading

None of these is in the paper. They are this check's reading of the "Output" paragraph.

1. **Subtree at an address** `Tm.sub t a` (`Path.lean`): follow the list of left/right turns.
2. **Tracked derivation** `Der μ cl Q t e` (`Path.lean`): a derivation that the test `e` holds
   at `t`, recording a fact `Q n c x` at every use of a clause `c` for a flag `n` at a node
   `x`. `Der.to_holds`: a derivation implies `holds`. Used to speak about every successful
   path at once.
3. **The walker** `walk μ cl t e` (`Path.lean`): top-down, deterministic. At a flag it takes
   the first clause of the detector's list that holds; at an alternative the first that
   holds; below an F it returns the end of the walk in the left child if there is one, else
   that of the right child. The result is the last named flag on the path, with the node
   where it was evaluated. At a node it visits it consults the label and the truth of the
   detector's tests (`holds`) at that node and at both children, also the child it does not
   enter (the sibling tests of the clauses). It consults nothing else.
4. **The one-crossing version** `M.once` (`Reader.lean`): the same detector clauses for the
   machine whose controls are `(q, none)` or `(q′, some s)`; a control reached by a crossing
   remembers the symbol `s` read and is halting. So `Back((q′, some s), o′)` is
   `F(u,u) ∨ R(F₀(Back))`: it ends at the next F. Flags are indexed by entry and by
   transition `(q′, s)`. All the flags `Back((q′, some s), o′)` have the same clauses, so
   they are true at the same nodes: the transition is told by which of them the path
   reaches, not by a test at the boundary.
5. **The reader** `M.readFrom fuel q o t` and `M.read q0 t` (`Reader.lean`): at a boundary
   node with control `q`: stop if `q` halts; else walk from `Go((q, none), o)` of the
   one-crossing version; if the walk ends at `Back((q′, some s), o′)` at a node `t′`, emit
   `(q, s)` and continue at `t′` with `q′`, `o′`. `M.read` starts at the root with the start
   control and orientation R. The reader uses the plain tests (those of H, for innermost
   reduction); nothing is defined or claimed for H⁺. The first argument of `readFrom` bounds
   the number of crossings; `M.read` uses the size of the tree. On every tree a crossing
   goes to a strictly smaller subtree, so every bound of at least the size gives the same
   reading (`Fuel.lean`: `Machine.readFrom_fuel`, `Machine.read_eq_fuel`).
6. **The crossing machine's trace** `M.trace n c` (`Reader.lean`): the first `n` crossings,
   each as (control before the crossing, symbol read); it stops at a halting control.
7. **Goodness** `M.Good n q o X x` (`Reader.lean`): the node `x` is an opened innermost reduct
   of the boundary and carries a permanent certificate (`Cert`, `Complete.lean`, now with a
   recorded fact) of the next `n` crossings. A proof device only.
8. **The Turing machine's trace** `T.trace n c` (`Output.lean`): the first `n` transitions,
   each as (state, scanned symbol). The symbol written, the move and the next state are
   `T.delta` of that pair, so any output attached to transitions is a function of it.
9. **First crossings** `TM.firsts` and **the decoded trace** `T.decode q0 t` (`Output.lean`):
   the reader for `T.toCrossing`, keeping the crossings in phase 0 (the first crossing of
   each transition; a left move has two more).
10. **Canonical addresses** `crossAddr` etc. (`PathSound.lean`): the address, inside a reduct
    of the boundary `P·X`, of the node that is the reduct of the next boundary. Proof device.
11. **Weaker test** `Weak ρ e e′` (`Whole.lean`): `e′` is `e` with flags renamed and parts
    replaced by `u` or `v`. Proof device for "where H's Go holds, the one-crossing Go holds".

## Differences from the paper's wording

Every place where the Lean statement is not word for word the paper's statement.

1. **Values.** The paper's "function", "argument", "value" are normal terms. Lemma 1 and the
   rows therefore carry explicit hypotheses `Normal f`, `Normal z`. Not an extra restriction.
2. **Lemma 0.** "Exactly n contractions" is stated with a step-counting relation `IStepN`.
   "Every maximal innermost reduction" covers finite ones (`lemma0_maximal`) and infinite ones
   (`lemma0_no_infinite`: a returning term has no infinite innermost reduction).
3. **Lemma 2, "eventually present under fairness".** Stated per path as `Reach` (some
   innermost reduct shows the path) plus `Perm.persist` (once shown, it stays through every
   further innermost reduct). Fair schedules are not used in Lemma 2 itself. The fairness
   claim is proved once, globally, in `IRun.cofinal`, and used in Theorem 1.
4. **Lemma 2a.** Each row is stated for both reduction modes at once (`Rd μ` is innermost
   reduction for H and arbitrary reduction for H⁺). The "split" column of the Section 7.4
   table is part of the same rows.
5. **Environments** are an abstract syntax `Env k` (base P, or `D(⟨U, Dᵉ(Mⱼ(V))⟩)`) with a
   function `Env.tm` to terms. The search result of Section 5 is the function `Env.find`.
6. **Lemma 3** is the stack identity. Its operational half (the certified crossing is the
   machine's crossing) is in `sound_seek` (`Sound.lean`) and `cross_cfg` (`Machine.lean`).
7. **Machine model of Section 5.** `Machine k Qc`: alphabet `{0,…,k-1}`, a blank, a halt
   subset, a pop side for every control (the paper needs it only for nonhalting ones), and a
   total `delta`. Configurations are (control, left stack, right stack) with implicit blanks.
8. **Soundness** is proved as "an accepted reduct implies that the machine halts"
   (`sound_go`: `Go(q,o)` at a reduct of P·X implies halting from the configuration that
   (q, o, X) represents). The paper's uniqueness-of-trace wording is not stated separately.
9. **Guarded soundness** is proved by splitting at the first root contraction
   (`red_app_cases`) together with Lemmas 5 and 6. Lemma 3a is proved separately and is not
   used by that proof.
10. **Lemma 3a.** "Head reduction of l stops at S a b" is `HRed l (S a b)`, unique by
    `HRed.pair_unique`. The claim inside the paper's proof (about simultaneous disjoint steps)
    is proved for two-argument head forms, which is all the lemma uses.
11. **Lemma 6** is stated as the invariant of the paper's last paragraph: after a contraction
    at the seek fork the right subtree has label F and its right child fails IR+ (`lemma6`),
    hence the L clause `F(Seek(c), Cellⱼ(u))` is false there (`lemma6_test`).
12. **Back.** The same-node Go disjunct is inlined, as the paper prescribes.
13. **Regular** means: recognized by a deterministic bottom-up tree automaton whose state is
    a vector of n Booleans (`TreeAut n`). The transition function is shown to exist; the
    executable form of the same automaton is `holds` in `Detector.lean`.
14. **Finitely many states.** The regularity statements assume a list of all states of the
    Turing machine (`hall : ∀ q, q ∈ states`). The halting statements do not need it.
15. **Turing machine.** `TM k Q`: one tape, total transition function
    `Q → Fin k → Fin k × Bool × Q` (write, move left?, next state), a set of halting states,
    start with the head on the first input symbol. The tape is two stacks around the gap, as
    in the paper's tape convention. No output alphabet.
16. **Fair schedule.** `IRun` is an infinite sequence of innermost steps with the contracted
    address at each step. `Fair`: for every step n and every address p enabled at step n, some
    later step contracts at address p. Schedules from E(w) are always infinite
    (`encode_reduct_steps`). A fair schedule from E(w) exists (`fair_exists`, by a
    round-robin over addresses). The parallel ticks have their own theorems, proved directly
    and not by serializing ticks into a fair schedule as the paper's Lemma 0 proof suggests.
17. **Theorem 1, halt test.** "Stays detected": from some step on, every tree of the schedule
    is in H.
18. **Theorem 2** is proved as stated, for every Turing machine with finitely many states.
    Completeness produces a witness by innermost steps only, as in Section 7.5.
19. **"Effectively constructible"** (Theorem 1) is not a Lean statement. `Regular` asserts
    that an automaton exists; its transition function is obtained with `Classical.choose`.
    The constructive content shows only in `holds` being a function that runs.
20. **Theorem 1, output: "prefix".** `∃ n, decode t = trace n c`: the decoded trace equals the
    machine's trace cut at some length. `TM.trace_prefix` shows that the cut traces are
    initial segments of one another.
21. **Theorem 1, output: "eventually decoded and stays decoded".** For every `n` there is a
    step `N` such that for every later step `m` the first `n` transitions are an initial
    segment of the decoded trace of tree `m`. The machine need not halt.
22. **Theorem 1, output: "the entire output on halting is then available".** Proved in two
    forms. `TM.output_at_halt`: on every finite innermost reduct of E(w) that is in H, the
    machine's trace is finite and the decoded trace equals it (no fairness). And
    `TM.output_halting`: if the machine halts, then on every fair innermost schedule and on
    the parallel ticks, from some step on, the decoded trace is the whole trace and the tree
    is in H.
23. **"Output on transitions."** The Lean Turing machine has no output alphabet. The decoded
    object is the sequence of transitions (state, scanned symbol). `TM.theorem1_output_map`
    restates the prefix and fairness statements for the image under any output function of
    that pair. `TM.output_assertions` and `Machine.output_assertions` do the same for an
    output that is a finite word per transition, concatenated (`List.flatMap`).
24. **`Cert`** (`Complete.lean`) now takes a record `Q`. The halting theorems use the trivial
    record; their statements are unchanged.
25. **Monotonicity** is not a sentence of Sections 1 to 7 of `Proof.md`. It is statement 2 of
    Appendix A and is proved for the Lean reader: `Machine.read_mono` for a crossing
    machine, `TM.decode_mono` for a Turing machine. No fairness is assumed.
26. **Appendix A of the paper** states the reader with the indexing of `Machine.once`. See
    the next section.

## Appendix A of the paper

Appendix A of `Proof.md` states the reader of Stage 5 in the paper's notation.

| Appendix A | Lean |
|---|---|
| A.1 the one-crossing detector: the controls q and (q′,s), the clauses | `Reader.lean`: `Machine.once`; `Detector.lean`: `Machine.goClauses`, `Machine.nextEx`, `Machine.clauses` |
| A.2 the walk | `Path.lean`: `Ex.walkNode`, `walk` |
| A.3 read(q,o,x), the decoded crossing trace, first crossings only | `Reader.lean`: `Machine.readFrom`, `Machine.read`; `Output.lean`: `TM.firsts`, `TM.decode` |
| A.3 "the node x′ is strictly smaller than x"; the bound on the number of crossings | `Fuel.lean`: `walk_size`, `Machine.walk_go_back_size`, `Machine.readFrom_fuel`, `Machine.read_eq_fuel` |
| A.4 statement 1, prefix | `Machine.read_prefix`; `TM.output_prefix` |
| A.4 statement 2, monotonicity | `Machine.read_mono`; `TM.decode_mono` |
| A.4 statement 3, eventual visibility | `Machine.read_fair`, `Machine.read_ticks`; `TM.output_fair`, `TM.output_ticks` |
| A.4 statement 4, output on halting | `Machine.read_halting`; `TM.trace_stable`, `TM.output_halting`; `TM.output_at_halt` |
| A.4 statements 1 to 4 in one statement, with a word per transition | `Machine.output_assertions`; `TM.output_assertions` |
| A.4 "each named flag of A.1 is a regular tree language" | `Whole.lean`: `Machine.once_flag_regular` |
| A.4 the reader as a finite-state device; the running time of the reader | none, not formalized |

An earlier draft of the appendix, which is not in this repository, indexed the flags Entry,
Seek, Fork, Back and Next also by the symbol read, so that the symbol is fixed before the path
is followed. In `Machine.once` the Seek and Fork flags are indexed by (q, o, i), and the reader
takes the symbol from the Back flag where the walk ends. Appendix A uses the indexing of
`Machine.once`, so its statements are the Lean theorems as stated.

## Not formalized

- **"Finite-state" for the output reader.** No formal notion of a finite-state top-down
  reader is defined. What is proved: every flag of the one-crossing version is a regular
  tree language (`Machine.once_flag_regular`), and the walker's move at a node is by
  definition a function of the label and of the truth of finitely many tests at the two
  children (`Ex.walkNode`). That the whole reader is a finite-state device is not a theorem
  here.
- **"Effectively constructible"** for the regular test (difference 19).
- Parallel-time bound of Section 5.
- Universal machine and recursively-enumerable completeness (abstract, Theorem 2 remark,
  Section 7.5 last paragraph). The Lean theorems hold for every machine, so these follow from
  the existence of a universal Turing machine, which is not formalized here.
- Section 6, Section 7.6, Section 8.
- The equivalence of the two-stack tape with a tape indexed by integers (standard).

## Cross-checks by `#eval` (all pass at build time)

| Quantity | Paper / Python | Lean |
|---|---|---|
| Leaves of P, alphabet `0`,`1`,`_` | 707 | 707 |
| Leaves of the start term of the empty word | 1414 | 1414 |
| Leaves of the start term of `101` | 3628 | 3628 |
| Increment machine, plain detector: flags, clauses | 4276, 9637 | 4276, 9637 |
| Increment machine, guarded detector: flags, clauses | 4278, 9637 | 4278, 9637 |

Two run-time checks of the Lean detectors on parallel-tick snapshots (`Count.lean`):

- Machine started in a halting control: tick 0 rejected by both; tick 1 accepted by both;
  tick 2 accepted by H and rejected by H⁺ (H⁺ need not keep accepting, as the paper says).
- One-crossing machine on the empty word: H rejects tick 19 and accepts tick 20
  (451,114 leaves).

Run-time checks of the output reader on the same snapshots (`OutputCheck.lean`):

- Crossing machine `one`: the reader decodes nothing at tick 19 and the one crossing
  `(false, blank)` at ticks 20, 21, 22. Started in the halting control it decodes nothing.
- Turing machine `oneTM` (one right move, then halt): the machine's trace is `[(false, 0)]`;
  the decoded trace is empty at tick 19 and equal to it at ticks 20 and 21, where H accepts.
- Turing machine `leftTM` (one left move, three crossings, then halt): the machine's trace
  is `[(false, 0)]`; the decoded trace is empty at tick 19 and equal to it at ticks 20 and
  21, where H does not accept yet.
- A second crossing was not run: the parallel ticks grow by about 1.37 per tick (4.0 million
  leaves at tick 27), so a two-crossing snapshot is out of reach of a direct evaluation.

## Problems found in the paper

None in the statements that were checked: no counterexample and no missing hypothesis.

Observations that are not errors:

1. **Lemma 3a is not needed for Theorem 2.** The Lean proof of soundness of H⁺ uses only the
   elementary split "either no root contraction has happened yet, so the two children are
   independent reducts, or the tree is a reduct of the first root contractum
   `(a′ r′)(b′ r′)` with `l →* S a′ b′` and `r →* r′`", together with Lemmas 4, 5 and 6.
   Lemma 3a (head factorization) is true and is proved in `Lemma3a.lean`, but no other file
   imports it. Section 7.4 could cite the simpler split.
2. **The "Output" paragraph of Section 5 is a sketch.** It does not define the reader's flags
   or the emitted word. Stage 5 adds definitions and proves the output assertions for them;
   no claim of the paragraph failed. Appendix A of version 1.2 of the paper gives the reader
   as a definition.
3. **H⁺ does not keep accepting**, as the paper says: for a machine started in a halting
   control, parallel tick 1 is in H⁺ and tick 2 is not (`Count.lean`). Theorem 2 is
   existential and its Lean statement is existential too.
4. **Finiteness of the machine** is used only for regularity. The equivalences of Theorems 1
   and 2 hold in Lean for any state type.

## Axiom audit

`lake env lean STape/Audit.lean` (full output in `audit-output.txt`): 144 theorems.

| Axioms used | Theorems |
|---|---|
| `propext`, `Classical.choice`, `Quot.sound` | 100 |
| `propext`, `Quot.sound` | 22 |
| `propext` | 13 |
| none | 9 |

## Output of `lake build` (clean build)

Run on 2026-12-12 after `lake clean`. Exit code 0, no warnings, no errors. The file
`build-output.txt` holds a second clean build of this folder, with the same result.

```
✔ [2/68] Built STape.Basic (2.2s)
✔ [4/68] Built STape.Lemma0 (1.8s)
✔ [6/68] Built STape.Eval (1.0s)
✔ [8/68] Built STape.Fair (1.9s)
✔ [10/68] Built STape.Lemma1 (1.8s)
✔ [12/68] Built STape.Library (2.5s)
✔ [14/68] Built STape.Check (1.6s)
✔ [16/68] Built STape.Lemma3 (1.8s)
✔ [18/68] Built STape.Status (1.9s)
✔ [20/68] Built STape.Reduct (1.7s)
✔ [22/68] Built STape.Rows (1.7s)
✔ [24/68] Built STape.Lemma3a (1.7s)
✔ [26/68] Built STape.Lemma2 (3.3s)
✔ [28/68] Built STape.Rows19 (1.9s)
✔ [30/68] Built STape.Detector (2.6s)
✔ [32/68] Built STape.Machine (2.4s)
✔ [34/68] Built STape.Regular (2.5s)
✔ [36/68] Built STape.Lemma6 (8.6s)
✔ [38/68] Built STape.TM (8.6s)
✔ [40/68] Built STape.Count (8.8s)
✔ [42/68] Built STape.Path (2.8s)
✔ [44/68] Built STape.Sound (3.1s)
✔ [46/68] Built STape.Complete (2.4s)
✔ [48/68] Built STape.Theorems (2.3s)
✔ [50/68] Built STape.PathSound (2.4s)
✔ [52/68] Built STape.FairExists (2.0s)
✔ [54/68] Built STape.Reader (2.8s)
✔ [56/68] Built STape.Fuel (2.1s)
✔ [58/68] Built STape.Output (2.1s)
✔ [60/68] Built STape.Whole (21s)
✔ [62/68] Built STape.Mono (21s)
✔ [64/68] Built STape.OutputCheck (21s)
✔ [66/68] Built STape (2.1s)
Build completed successfully (68 jobs).
```
