# Lean 4 check of "A tape in pure S reduction"

Machine check of the proofs in `../Proof.md` (version 1.1, 12 December 2026).
Lean 4.36.0, core library only (no Batteries, no Mathlib). 24 files, about 4,750 lines.

## Result in short

- `lake build` passes. There is no `sorry`, `admit`, `native_decide` or added axiom in any file.
- `#print axioms` on 81 main theorems shows only `propext`, `Classical.choice`, `Quot.sound`.
- Proved: Lemmas 0, 1, 2 (all four parts), 2a (all 19 rows), 3, 3a, 4, 5, 6, soundness of both
  detectors, existence of witnesses, regularity of both detectors, **Theorem 2 in full**, and
  the **halting part of Theorem 1** (soundness on every innermost reduct, detection on every
  fair innermost schedule and on the parallel ticks, permanence).
- Not proved, because not formalized: the output reading of Theorem 1 and the statement that
  the decoded trace is a prefix of the machine's trace; the parallel-time bound; the
  recursively-enumerable-completeness corollaries for a universal machine; Sections 6, 7.6, 8.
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
| Theorem 1: finite-state path reading of the output; decoded trace is a prefix of the machine's trace; entire output available on halting | none | not started |
| Theorem 2: the machine halts on w iff E(w) →* t for some t in the regular language H⁺ | `Theorems.lean`: `TM.theorem2`, `TM.theorem2_statement` | proved |
| "For a universal machine this gives a single fixed regular target with r.e.-complete reachability" | none | not started |
| Parallel-time bound O(1+\|w\|+k) ticks per crossing (Section 5) | none | not started |
| Section 6 (scope), Section 7.6 (nondeterministic histories), Section 8 (costs) | none | not started |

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
    (`encode_reduct_steps`). That a fair schedule exists is not proved separately; the
    parallel ticks have their own theorem (`TM.theorem1_ticks`), proved directly and not by
    serializing ticks into a fair schedule as the paper's Lemma 0 proof suggests.
17. **Theorem 1** is proved for the halt test only. "Stays decoded" is proved for the halt
    test: from some step on, every tree of the schedule is in H.
18. **Theorem 2** is proved as stated, for every Turing machine with finitely many states.
    Completeness produces a witness by innermost steps only, as in Section 7.5.

## Not formalized

- **Output reading (Section 5, "Output") and trace prefix.** The paper describes the output
  reader in one paragraph and does not define its flags or the emitted word precisely enough
  to state a theorem without adding definitions. This is the main gap between this check and
  Theorem 1 as written.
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
   or the emitted word, so the output assertion of Theorem 1 could not be stated in Lean
   without inventing definitions. This is the part of the paper that this check does not
   cover at all.
3. **H⁺ does not keep accepting**, as the paper says: for a machine started in a halting
   control, parallel tick 1 is in H⁺ and tick 2 is not (`Count.lean`). Theorem 2 is
   existential and its Lean statement is existential too.
4. **Finiteness of the machine** is used only for regularity. The equivalences of Theorems 1
   and 2 hold in Lean for any state type.

## Axiom audit

`lake env lean STape/Audit.lean` (full output in `audit-output.txt`): 81 theorems.

| Axioms used | Theorems |
|---|---|
| `propext`, `Classical.choice`, `Quot.sound` | 55 |
| `propext`, `Quot.sound` | 6 |
| `propext` | 11 |
| none | 9 |

## Output of `lake build` (clean build)

Run on 2026-12-12 after deleting `.lake\build`. Exit code 0, no warnings, no errors. The file
`build-output.txt` holds a second clean build of this folder, with the same result.

```
✔ [2/50] Built STape.Basic (4.3s)
✔ [4/50] Built STape.Lemma0 (2.7s)
✔ [6/50] Built STape.Eval (2.0s)
✔ [8/50] Built STape.Fair (3.1s)
✔ [10/50] Built STape.Lemma1 (2.3s)
✔ [12/50] Built STape.Library (3.6s)
✔ [14/50] Built STape.Status (2.7s)
✔ [16/50] Built STape.Lemma3 (2.8s)
✔ [18/50] Built STape.Check (2.9s)
✔ [20/50] Built STape.Reduct (3.4s)
✔ [22/50] Built STape.Lemma3a (3.3s)
✔ [24/50] Built STape.Rows (3.4s)
✔ [26/50] Built STape.Lemma2 (4.9s)
✔ [28/50] Built STape.Rows19 (3.8s)
✔ [30/50] Built STape.Detector (3.9s)
✔ [32/50] Built STape.Machine (1.7s)
✔ [34/50] Built STape.Regular (2.3s)
✔ [36/50] Built STape.Lemma6 (7.9s)
✔ [38/50] Built STape.TM (7.9s)
✔ [40/50] Built STape.Count (8.0s)
✔ [42/50] Built STape.Sound (2.1s)
✔ [44/50] Built STape.Complete (1.6s)
✔ [46/50] Built STape.Theorems (1.2s)
✔ [48/50] Built STape (1.4s)
Build completed successfully (50 jobs).
```
