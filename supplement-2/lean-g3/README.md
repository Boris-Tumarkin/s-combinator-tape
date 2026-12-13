# G3 in Lean 4.36.0

**Main result.** [G3.Encoding.fixed_pattern](G3/Halting.lean) proves the equivalence between halting of an arbitrary deterministic two-stack machine on its input and each of three observations on the same finite pure S term. The initial tree has exactly one redex, at the root, even if arbitrary redexes are counted. A match can be reached by a finite innermost history, it occurs on every fair innermost run, and it occurs on some parallel tick, each exactly when the machine halts.

The proposition quantifies the machine, input, state bound and alphabet size. The only machine constraint is part of its definition. A rule replaces a present top with at most two symbols or an empty top with at most one. Control value m is absorbing. No hypotheses about selected packets, lock certificates, intermediate histories or scheduler existence remain.

The test `pattern` in [Halting.lean](G3/Halting.lean) quantifies two independent arbitrary subtrees. With [x] = S x, P(x,y) = S x y and the fixed constants from the manuscript, the application being sought is

    P([A],[u]) · P(B,[w])       A = P(O,T₁₀)       B = P(O,T₉).

[Detector.lean](G3/Detector.lean) gives the executable Boolean test. [Compiler.lean](G3/Compiler.lean) defines the encoding `seed`. Only S and binary application occur in the term type. The sign language, row descriptions and proof invariants are used to prove facts about this term.

## Check it

Use the exact toolchain in `lean-toolchain`. Lean and Lake must be on PATH. The package uses Lean's bundled libraries and five local STape modules. No external Lean packages are required. From this folder run

    python -B verify.py

The script checks sources, builds with Lake, checks the dependencies of the 155 named results against [audit.txt](audit.txt) and reruns the finite certificate generator's checks. For a fresh kernel replay as well, run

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

The finite window computation is discharged in Lean. Running the extra evaluation is a reproducibility check. The axiom set of the main theorem consists of `propext`, `Classical.choice` and `Quot.sound`. Classical choice in the proof includes a hypothetical continuation at a missing entry. This function does not participate in building the input term.

## Scope and remaining work

* The formal statement is a reduction. The usual undecidability theorem for the source machine model and its tape simulation are outside this Lean project. No prize decision follows from the build alone.
* `Encoding.tag_iff` identifies exactly the set of reachable event tags. The row theorem recovers an actual time, old configuration and next configuration. [Payload](G3/Payload.lean) verifies decoding from the successful strip. The inference from a raw match to the existence of a reading forgets the particular two hole contents. The further claim that walking addresses in **each individual matched subtree** yields exactly that row is outside the formal theorem. The halting equivalence needs no such walk.
* The Lean compiler enumerates a finite palette and can retain unreachable locally legal packets. The Python compiler uses a different enumeration. The Lean result makes no claim of byte identity or correctness of the Python implementation, scaled experiments, code-generation costs or runtime bounds.
