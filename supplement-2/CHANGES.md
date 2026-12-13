# G3 review changes

This edition keeps the earlier section numbers. The [line-by-line diff](review.diff) is against the Markdown in the delivered S-guarded-verification archive. The original six tests and their supporting Python source files are unchanged.

## Exact emulation

The [main paper](Paper.md) adds an exact input-output theorem for deterministic two-way tape machines. [TapeSource](lean-g3/G3/TapeSource.lean) compiles the source model. [Emulation](lean-g3/G3/Emulation.lean) proves equivalence for the actual final readout at all finite dimensions. [RunOutput](lean-g3/G3/RunOutput.lean) gives soundness at every match and completeness at each stack time. The [structural bounds](lean-g3/SizeBound.md) cover the printed seed, detection and decoding. The [time analysis](lean-g3/Encoder.md) gives a sequential construction.

## Thirteen review items

| Item | Where to retest | Change |
| --- | --- | --- |
| 1 | [Supply §6](paired/Supply.md) | The example has a run of c + 1 at the V followed by Q. The four lengths are recorded. The example tests a constructive route and does not meet the universal menu hypotheses. |
| 2 | [Trace §4](crossing/Trace.md), [Theorem §4](crossing/Theorem.md) | Cut the two paths at the first packet exit. Separate writer padding, the extra negative, an internal grant, fixed ordinary packets, the closing packet with its D header, the terminal and the launch padding. Both references now cover Rails §§7–8. |
| 3 | [Rails §§1, 5](arithmetic/Rails.md) | State the legal entry offsets, the invariant of the two readers and its preservation through each available entry and ordinary transition. |
| 4 | [Theorem §4](crossing/Theorem.md) | Distinguish chronological growth from a reverse physical comparison. The extra last B is fixed inside its packet. Common guesses and the color test force the intervening joins. The forward return cancels a detour through a possibly different predecessor. |
| 5 | [Supply §§5–5.3](paired/Supply.md) | Define the compiler interval, its stopping cases and sterile work. State the joint invariant. Check the remaining budget after paying or changing strands, and prove all updates of the two-cursor witnesses. |
| 6 | [Supply §5](paired/Supply.md) | Lift contractions by occurrence, using the chosen address and retaining both copies of the duplicated argument. The structural continuation is shared on equal saved inputs. |
| 7 | [Supply §4](paired/Supply.md) | Cut just before the final a negatives. Count every opposing payment and deletion, separate the padding case and record what equality in a + j ≤ c forces. |
| 8 | [Local §2](paired/Local.md), [Marker §§2–3](crossing/Marker.md) | Replace reliance on the call list with induction on a finite contraction budget. Give the seed tests, their preservation, the first birth of the right side, and a direct proof that every raw match is enabled. |
| 9 | [Trace §3](crossing/Trace.md) | Count all positives before the third negative, at most four. Treat the dummy with only two negatives separately. |
| 10 | [Trace §§2–3](crossing/Trace.md) | Use the contraction time and then the remaining path depth for traceback. The separate row parser decreases the number of unconsumed variable packets. |
| 11 | [Rails §§6–7](arithmetic/Rails.md), [Trace §4](crossing/Trace.md) | Enumerate the launch alternatives in both orientations. Only the closing fixed packet has the variable list immediately after it. |
| 12 | [Supply §5.5](paired/Supply.md), [Trace §3](crossing/Trace.md) | Exhibit the mixed-origin success. Track each surviving companion separately. Enumerate the ways an intact Sₖ can survive or move. Prove the strict loss at K₀, preserve the record at equality and give all three ways of tracing the paid seam backward. |
| 13 | [Theorem](crossing/Theorem.md), [Rails §§3, 9](arithmetic/Rails.md) | Define fairness at enabled occurrences. Specify the palette restriction and give two ways an unauthorized spelling can still pass a comparison. |

## Retest item 12 first

The [mixed-origin control](origin_test.py) deliberately puts two fields together without tracing their origins. At k = 7, 90 and 130 it checks 45, 8,096 and 16,896 starts respectively. Only the marked block paired with the intact Sₖ succeeds at each size. The same pair fails after one lost positive or one additional negative. The [log](origin-test.txt) is for this targeted family. The reviewer's 2,686 pairs were not supplied as a test corpus.

[FullPayment.lean](lean-g3/G3/FullPayment.lean) proves the sign-level success and lower bound symbolically. In [MenuSteps](lean-g3/G3/MenuSteps.lean) both kinds of opening use the strict bound. [Boundary](lean-g3/G3/Boundary.lean) and [Sound](lean-g3/G3/Sound.lean) now require origin evidence in the proof of restoration. The explicit evidence has only the three constructors listed in Trace §3. This is part of the proof of the main result.

## Additional material

[Request A](small-run/README.md) includes two small empty-stack instances, a compressed schedule and a separate verifier. The halting replay is a literal pure S calculation on the smaller parameters. The large-parameter measurement and the nonhalting exclusion are separate checks.

The [one-transition example](one-step/README.md) starts in a running state and reaches a halt match after 10,444,652 contractions. The [address checker](raw_walk.py) walks the LRR, RR and RLR paths from all three replayed events. It compares the remaining signs with the expected final row through the terminal B. See the [two five-row results](small-run/walk-log.txt) and the [nine-row result](one-step/walk-log.txt). The replay functions return their final tree to support this check.

[Request B](lean-g3/README.md) includes the Lean source, exact toolchain, audit, clean build and replay logs. [Halting.lean](lean-g3/G3/Halting.lean) contains the halting reduction and the sign-level equivalence. [Sound.lean](lean-g3/G3/Sound.lean) proves the menu invariant and trace. [SeedReading.lean](lean-g3/G3/SeedReading.lean) removes all spelling assumptions for the actual generated seed. [RouteRows.lean](lean-g3/G3/RouteRows.lean) follows the two visits to each canonically parsed row.

The stronger proof in [ExactSound](lean-g3/G3/ExactSound.lean) fixes an individual hit and keeps its actual left hole throughout the argument. It excludes the use of hypothetical tails when identifying the reported data. The executable structural walk accounts for inert wrappers. The shorthand addresses exercised by the Python examples are unnecessary in this proof.

The overview and implementation guide now link to these checks. The HTML edition is regenerated from the revised sources. The original test results remain available alongside the [rerun](crossing/retest.txt).
