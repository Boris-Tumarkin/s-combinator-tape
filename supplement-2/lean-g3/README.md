# Exact computation in pure S · Lean 4.36.0

**Main theorem.** [G3.TapeSource.emulation](G3/Emulation.lean) proves that a deterministic two-way tape machine T on x halts with configuration y exactly when some parallel innermost tick of the compiled S term returns y under the fixed readout. The same equivalence holds along each fair sequential innermost run. On every finite innermost history, any hit yields an answer and every returned answer is correct. The result includes the entire recorded tape on both sides of the head and the terminal control.

The term has only S and binary application, with exactly one initial redex at the root even among unrestricted redexes. The reader takes only the current term and the two fixed machine dimensions. It has no transition table, input, width or time. The definitions are `start`, `readout` and `Computes`. See also `computes_individual`, `readout_at`, `readout_total_at_hit`, `initial_redex`, `input_linear` and `every_configuration` in the same file.

[The source convention](G3/TapeSource.lean) has m+1 states, absorbing state m, n+1 letters and blank symbol 0. The control may write and move left, right or stay. `step_spec` verifies the tape update at every integer coordinate. The compiler implements one instruction with one to three two-stack transitions. [G3.Encoding.fixed_pattern](G3/Halting.lean) gives the two-stack halting equivalence for all finite control and alphabet bounds. A stack rule can replace a present top by at most two letters or an empty top by at most one.

The test `pattern` in [Halting.lean](G3/Halting.lean) quantifies two independent arbitrary subtrees. With [x] = S x, P(x,y) = S x y and the fixed constants from the manuscript, the application being sought is

    P([A],[u]) · P(B,[w])       A = P(O,T₁₀)       B = P(O,T₉).

[Detector.lean](G3/Detector.lean) gives the executable Boolean test. [Compiler.lean](G3/Compiler.lean) defines the encoding `seed`. Only S and binary application occur in the term type. The sign language, row descriptions and proof invariants are used to prove facts about this term.

## Check it

Use the exact toolchain in `lean-toolchain`. Lean and Lake must be on PATH. The package uses Lean's bundled libraries and five local STape modules. No external Lean packages are required. From this folder run

    python -B verify.py

The script checks sources, builds with Lake, checks the dependencies of the 237 named results against [audit.txt](audit.txt) and reruns the finite certificate generator's checks. For a fresh kernel replay as well, run

    python -B verify.py --replay

For direct inspection use

    lake build
    lake env lean Audit.lean
    lake env lean RunLocks.lean
    lake env leanchecker --fresh --verbose G3

One Lean thread was used for the replay. On Windows PowerShell set `$env:LEAN_NUM_THREADS='1'` before that last command. The root imports every proof module. The build log is in [verification.txt](verification.txt) and the separate replay log is in [replay.txt](replay.txt). The generated file [Decoder.lean](G3/Decoder.lean) is already included. Its producer is [make_decoder.py](G3/make_decoder.py).

## The mixed-origin test in review item 12

[FullPayment.lean](G3/FullPayment.lean) gives an artificial sign reading in `mixed_start` for every k, L, tag and trailing word. Its companion theorem `mixed_price` shows that this reading to the specified mark needs at least k positives. A fresh K₀ opening has an additional negative. In [MenuSteps](G3/MenuSteps.lean), `Coin.after_partner` and `Token.short` prove that a positive partner surviving that opening has fewer than k left. The free and waiting cases both use this bound.

The new type `Program.ExitPair` restricts the input to `Program.restore` to a return on a launch, a return on an ordinary writer, or a live pair with a joint comparison before the last opening. The two base labels may differ in the live case. `ExitPair.cross` uses the specific stored wrapper and its unique residual data to continue the exclusion argument across the next k negatives. This step is used in the main proof. `Program.trace` applies the invariant under the assumption that every possible source fails. A raw hit then implies the existence of a successful common source.

[Existence](G3/Existence.lean) rules out finite normalization of these seeds and proves existence of a fair run. Thus the universal observation over infinite fair schedules is nonvacuous.

## Where the proof closes

| Obligation | Lean result or file |
| --- | --- |
| Effective machine, compiler, literal contraction and first redex | [Orbit](G3/Orbit.lean), [Compiler](G3/Compiler.lean), [Redex](G3/Redex.lean) |
| Raw matches are enabled, and the terminal bracket has a genuine source | [Observation](G3/Observation.lean), [Origin](G3/Origin.lean), [Initial](G3/Initial.lean) |
| All individual histories, including failed siblings | [EveryBranch](G3/EveryBranch.lean), [Rules](G3/Rules.lean) |
| Payments and switches between protected descents | [Menu](G3/Menu.lean), [MenuSteps](G3/MenuSteps.lean) |
| Two surviving paths, site spares, final-run bounds | [Lineage](G3/Lineage.lean), [Private](G3/Private.lean) |
| One stored continuation and the closed all-branch invariant | [Future](G3/Future.lean), [Boundary](G3/Boundary.lean), [Sound](G3/Sound.lean) |
| Common starts, writer padding, fixed and variable packets | [FirstCut](G3/FirstCut.lean), [Eliminate](G3/Eliminate.lean), [InitialStrip](G3/InitialStrip.lean), [SeamsOwn](G3/SeamsOwn.lean) |
| Literal seed iff a reading on one full spelling | [SeedReading](G3/SeedReading.lean), `Encoding.seed_iff` |
| Finite lock certificate within the logic | [Finite](G3/Finite.lean), `Certificate.checked_true` |
| From arbitrary possible cuts to the initial two headers | [LaunchCatalog](G3/LaunchCatalog.lean), [LaunchRead](G3/LaunchRead.lean) |
| Canonical row splits, including malformed proposals | [Parse](G3/Parse.lean), [ParseWords](G3/ParseWords.lean), [SeamsCross](G3/SeamsCross.lean), [SeamsPass](G3/SeamsPass.lean) |
| Repeated visits and descent on the number of remaining packets | [RouteRows](G3/RouteRows.lean), [RouteStart](G3/RouteStart.lean) |
| True orbit despite reverse comparisons | [Orbit](G3/Orbit.lean), [Physical](G3/Physical.lean), [CheckedRows](G3/CheckedRows.lean) |
| Constructive proposal for every real step | [PacketHistory](G3/PacketHistory.lean), [PrintBack](G3/PrintBack.lean), [Propose](G3/Propose.lean) |
| Unconditional sign-level equivalence, observed tags, three schedules | [Halting](G3/Halting.lean), `sign_halting`, `tag_iff`, `fixed_pattern` |
| Walk on the particular matched subtree, even through inert wrappers | [ExactWalk](G3/ExactWalk.lean), [ExactLow](G3/ExactLow.lean), [ExactDefs](G3/ExactDefs.lean), [ExactStep](G3/ExactStep.lean) |
| Backed continuations, both orientations, controlled restoration | [ExactJoint](G3/ExactJoint.lean), [ExactCatalog](G3/ExactCatalog.lean), [ExactExit](G3/ExactExit.lean) |
| A real post-mark suffix for every individual match | [ExactSound](G3/ExactSound.lean), [Track](G3/Track.lean), [TrackRows](G3/TrackRows.lean) |
| Decoding the signs into the final row, then four stacks | [TrackDecode](G3/TrackDecode.lean), [Payload](G3/Payload.lean) |
| A fixed pair of holes exists for each requested step | [TimeWitness](G3/TimeWitness.lean), [ExactPositive](G3/ExactPositive.lean), [RunOutput](G3/RunOutput.lean) |
| First-hit search and independence from the input width | [Collect](G3/Collect.lean), [WithOutput](G3/WithOutput.lean) |
| Size, whole-tree detection and selected-hole work | [SizeBound](G3/SizeBound.lean), [DecoderBound](G3/DecoderBound.lean) |
| Simulation, converse at arbitrary halts and the exact input-output graph | [TapeSource](G3/TapeSource.lean), [Emulation](G3/Emulation.lean) |

The finite window computation is discharged in Lean. Running the extra evaluation is a reproducibility check. The axiom set of the main theorem consists of `propext`, `Classical.choice` and `Quot.sound`. Classical choice in the proof includes a hypothetical continuation at a missing entry. This function does not participate in building the input term.

## Scope

* `decode_each` in [RunOutput](G3/RunOutput.lean) handles both actual hole contents at every matching address. The executable reader follows the left hole. It strips inert wrappers by inspecting their shape. The proof needs no universal claim about a prescribed sequence of child addresses.
* `decode_every_time` finds an event for each requested stack time. The time is recoverable given the initial width. At stack times `clock T x s`, `every_configuration` recovers the exact configuration after s tape instructions, even for a nonhalting run. Intermediate control modes may have pending writes. The events may be duplicated or discovered out of order. First-match selection is sufficient for the absorbing halt. To inspect all events one must examine all matching addresses.
* The [structural bounds](SizeBound.md) are formal. [Construction time](Encoder.md) is a separate algorithmic proof for fixed finite tables. No bound on the time or space of the simulated S evolution is claimed.
* The Lean theorem covers arbitrary deterministic tape machines. Specialization to a universal machine uses the standard external universality theorem for the source model. The project does not formalize an interpreter for that theorem or a simulation of a nondeterministic branching graph.
* The Lean compiler enumerates a finite palette and can retain unreachable locally legal packets. The small Python replays use a different enumeration. The Lean statements concern the formal compiler and its observations.
