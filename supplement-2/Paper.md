# Computing with pure S by a fixed subtree observation

**Technical paper · Deterministic Turing machine emulation · 13 December 2026**

**Abstract.** A finite tree made of S and binary application can encode a deterministic two-way tape machine and an input. Apply only S x y z → (x z)(y z), contracting the innermost redexes in parallel. Inspect each tree for one fixed two-hole pattern. A hit eventually occurs exactly when the tape machine halts. From any hit a single descent in the tree recovers enough information to return the entire terminal tape and control state. The same conclusion holds for every fair sequential innermost schedule. For fixed machine dimensions the output reader needs neither the transition table nor the input. A stronger observation recovers the time, previous stacks and next stacks of every designated stack transition. These statements include computations of arbitrary finite length and are proved in Lean 4.36.0.

[Formal theorem](lean-g3/G3/Emulation.lean) · [Verification and scope](lean-g3/README.md) · [Construction](crossing/Theorem.md) · [Proof of the costs](lean-g3/SizeBound.md)

## 1. Computational convention

A term is a finite ordered binary tree, written by left-associative juxtaposition. Its leaves are S. A redex is an occurrence of ((S x) y) z. It is innermost when its three arguments are normal. A tick contracts every current innermost redex once. Distinct such occurrences cannot be nested, because the larger would contain a redex in a proper subtree. Replacement at distinct incomparable addresses commutes. This gives a deterministic tick and permits serialization in any order. A step enabled during the serialization waits until the next tick.

A fair sequential run eventually contracts each enabled occurrence. In a sequential innermost run, an enabled occurrence stays at its address until contracted. No move can take place strictly inside it or strictly above it. The S rule and these schedules refer to no source-machine data.

Let T be a deterministic tape machine with m+1 states and n+1 symbols. State m is absorbing. Symbol 0 is blank. The head is at relative coordinate 0. A nonhalting instruction replaces the scanned symbol, changes state and moves left, stays or moves right. Input w starts at the head and extends to the right, with blanks elsewhere. We also allow any specified initial configuration x with finite recorded tape halves. A finite record can contain explicit blanks.

Write T(x) ⇓ y if after some finite number of instructions the configuration is y in state m. This includes zero instructions. The result y contains both halves and the control. With a standard output convention, for example a finite word at the head followed by a delimiter, extracting that word is one additional scan.

## 2. Main theorem

There is an effective function E(T,x), a fixed pattern D independent of all parameters and a total, option-valued reader Rₘₙ on finite S trees. Its result is either absent or one tape configuration. Write t₀ = E(T,x) and tⱼ₊₁ = tick(tⱼ). Then

    T(x) ⇓ y    iff    there exists j with Rₘₙ(tⱼ) = some y.

For any tree t reached by any finite innermost history, including prefixes of unfair runs,

    Rₘₙ(t) = some y    iff    D occurs in t and T(x) ⇓ y.

Whenever D occurs in such a t, the reader returns a configuration. The equivalence for the sequence of ticks also holds with the trees of any given fair sequential innermost run. The initial tree has exactly one redex, at its root, even counting unrestricted contractions.

Put [u] = S u, P(u,v) = S u v and Tᵢ equal to S enclosed in i brackets. In the following display the two holes are independent.

    G = P([S],[S])            O = P([P([G],[G])],S)
    A = P(O,T₁₀)              B = P(O,T₉)
    D = P([A],[*]) · P(B,[*])

At every node the test uses only a constant part of the tree. The output function uses the left hole of the first match in root-left-right order. It uses no oracle for whether a candidate is correct. A match can disappear after a further contraction. The first hit suffices.

The exact definitions are `start`, `readout` and `Computes` in [Emulation](lean-g3/G3/Emulation.lean). Theorems `readout_at`, `readout_total_at_hit`, `initial_redex` and `emulation` state the claims. The word “halt” refers to the simulated computation. All the encoded S runs themselves continue.

## 3. From the tape to two stacks

Use two lists with their tops first. The left list starts with the nearest cell strictly left of the head. The right list starts with the current cell. A missing cell reads as 0. The pointwise equation in [TapeSource](lean-g3/G3/TapeSource.lean), `step_spec`, asserts that after displacement δ the cell with new coordinate i−δ has the old value at i unless i = 0, where it has the written value. The equation holds for every integer i.

The target machine selects one stack by its current control. It replaces a present top by a word of length at most two and an absent top by at most one symbol. In the ready state it consults the right stack. On a stay it writes the new symbol there. On a right move it removes the old scanned cell and pushes the written symbol onto the left stack. On a left move it writes on the right stack, removes the left top with blank default, and pushes the removed value onto the right. Intermediate states save the pending new control and any needed symbol. Only a ready halt is coded as a stack halt.

Let C(s) be the number of stack steps through s tape instructions, counting an absorbing step as one. The proofs `clock_bounds` and `simulate` give s ≤ C(s) ≤ 3s and equality of the resulting configuration with the representation of the tape configuration at time s. Conversely, if a stack halt occurs at time h, the run has the same value at C(h) by absorption. Simulation at that boundary shows that the tape has halted by h with precisely the recovered tape. This proves both directions including terminal data. The input stack length sum for w is exactly its length.

## 4. The S construction

The [construction and row argument](crossing/Theorem.md) and the following appendices specify the generator in detail. Here we isolate what the input-output proof uses from them.

1. [Local](paired/Local.md) and [Supply](paired/Supply.md) build a closed generator. It can print any finite list from a finite packet palette after a fixed opening and before a terminal block. Reflecting, discarding and duplicating arguments also create many unsuccessful alternatives. Each such branch must be included in soundness.
2. [Marker](crossing/Marker.md) identifies the literal event in an intermediate S tree. The final negative acting on the bracketed terminal supplies its right side. A designated positive supplies its left side. Such a subtree is enabled even when ancestors are still reducing.
3. [Locks](crossing/Locks.md) and [Rails](arithmetic/Rails.md) use opposite signs for paired advances and permit deletion of one positive. Locks synchronize finite compatibility checks. A successful pair of readings enforces the neighboring comparisons and internal joins of a proposed computation. Two visits to the same row refer to the same physical word. A reverse comparison is permitted. The following forward move recovers the original temporal data by determinism.
4. [Trace](crossing/Trace.md) excludes joining unrelated starts. In particular a marked block offered independently beside the final surplus of a terminal grant could succeed for **every** k. The proof in [FullPayment](lean-g3/G3/FullPayment.lean) exhibits this artificial success. At an actual full crossing the payer has already spent a positives on the preceding body's end and must spend all remaining k on the offered block. Opening a spare wrapper first consumes one additional positive. An intact payment at a true block must come from the particular earlier exit described in Supply §5.5.

It follows that some raw hit is possible exactly when a genuine row with the corresponding tag can be printed. That statement alone leaves a question about the data in an individual match. We address it next.

## 5. Why the actual matched subtree contains the answer

Fix an occurrence of the event with index i and left hole u. Index 10 is the stop event. Nonhalting indices distinguish the old control and the claimed top. The right hole can be arbitrary. The following argument holds for **every** finite innermost history and every occurrence in its final tree.

**Retaining u.** The local exclusion theorem is strengthened to exclude this particular u. At the only potentially observing call, if the positive has index i and the argument represents the terminal marker, its residual data must be unable to represent u. The induction through all other calls keeps u unchanged. [ExactLow](lean-g3/G3/ExactLow.lean) proves this for literal contractions. [ExactStep](lean-g3/G3/ExactStep.lean) propagates the condition through all menu and private-site cases.

**Reading a path.** A signed value has a tail under the right bracket. The negative and positive cases emit false and true. Inert wrappers emit nothing. A wrapper retaining one field leads to that field. At a stored join the walk follows the right side. [ExactWalk](lean-g3/G3/ExactWalk.lean) gives the complete two-constructor pattern match and proves the equations for a word, a stored continuation and the terminal B. The walk uses only one descending path and no supplied annotations. It works with inert wrappers that can occur on an actual reduction, so its proof need not assume that every address always has a particular unwrapped spelling.

**Real continuations.** The earlier existence proof could attach a hypothetical terminal packet to a missing continuation, enlarging the set of candidate readings. That enlargement would be unsound as evidence about a physical payload. Define a continuation to be backed if following the uniformly chosen stored successors reaches the actual terminal base. A missing successor fails this test. Each actual successor is structurally smaller. The test belongs to the proof only.

Let U be the bit string from walking u. Suppose no completed launch has a successful reading with U immediately after the observed mark. At each pair of cursors maintain the following implication in both orientations.

> If a reading can reach the mark on the first side and the final negative on the second, and the second continuation is backed, then the first continuation is backed and the suffix after the mark has bits different from U.

At a common start the backing implication is reflexive. The excluded suffix follows from the supposition, the launch-padding calculation, or exclusion of internal and ordinary writer starts. Prefixing any consumed pair of comparison words preserves the implication. On a short entrance both orientations are impossible. On a full entrance the payer keeps its own base. The other side passes through the one stored block supplied by the exit. The backing condition for that input is equivalent to the condition for that block's successor. Removing the k opposite pairs preserves the implication. If the two selected descendants instead come from a single later suffix, apply the common-start case there. These are [ExactJoint](lean-g3/G3/ExactJoint.lean), [ExactCatalog](lean-g3/G3/ExactCatalog.lean) and [ExactExit](lean-g3/G3/ExactExit.lean).

At the proposed hit the terminal side is backed. So the paying cursor is backed as well. Its represented tail reads exactly its completed suffix by induction through the stored input chain. If that tail represents u the bits equal U, contradicting the invariant. Thus the supposition fails. This proves `raw_word` in [ExactSound](lean-g3/G3/ExactSound.lean).

**Identifying the row.** On the successful spelling, every preceding row is unmarked. The final Q header carries the selected mark and its remaining suffix has no such mark. The uniqueness argument in [TrackRows](lean-g3/G3/TrackRows.lean) therefore identifies the suffix from the preceding paragraph with the one immediately following that header. The result `raw_payload` says that the bits obtained from this particular u are precisely the post-mark bits of a genuine final row.

## 6. Decoding and the converse

Starting at the header's first lock, [TrackDecode](lean-g3/G3/TrackDecode.lean) samples the slots at fixed intervals and alternates the A and B roles. It recognizes the penultimate token by its data. The two terminal tokens are fixed blanks. [Payload](lean-g3/G3/Payload.lean) reads the two controls, the event index and four tracks of symbols. Filtering padding recovers both old stacks and both successor stacks. Given the launch width d and row width w the stack step number is (w−d−4)/4. For the final output the timestamp is discarded. [WithOutput](lean-g3/G3/WithOutput.lean) proves that changing d does not affect the returned configuration. The reader uses d = 0 and needs no access to the input.

[RunOutput](lean-g3/G3/RunOutput.lean) proves `decode_each`. For every matching subtree, its decoded report has some time s, the true control and stacks after s stack steps, their actual successor and the correct tag. Conversely fix s **before** choosing a match. [TimeWitness](lean-g3/G3/TimeWitness.lean) follows the printed history of that time and retains its precise post-mark suffix. [ExactPositive](lean-g3/G3/ExactPositive.lean) realizes the reading with the same suffix in the physical left hole. The enabled event can be reached on parallel ticks and on every fair run. Theorem `decode_every_time` keeps both hole contents fixed across these schedules.

Now at any halt match the reported old configuration is halted and the next configuration is equal to it. Two halted configurations on one deterministic run agree by absorption. Consequently the first occurrence found by [Collect](lean-g3/G3/Collect.lean) suffices. Conversely any halt has a match on the promised schedules. Composing with §3 yields the main theorem. For an infinite computation every tape configuration at time s also has an observable event at stack time C(s). Events can be duplicated or discovered out of chronological order. This is an existence assertion at each instruction boundary. The timestamp counts stack steps. An intermediate mode may still have a pending tape write even if its saved target control is m. Projecting that mode onto its target control alone would therefore give an invalid stopping criterion. Only the dedicated stack halt has index 10.

One can recover the ordered run from the full set of reports as follows. Use the launch width, examine every matching address for every possible tag, and retain the reports indexed by stack step. Repeated indices agree by determinism and `decode_each`. Each finite prefix eventually arrives in full, since it needs only finitely many occurrences supplied by `decode_every_time`. In stack order retain only ready modes. The one-step cases in §3 show that these are exactly the instruction boundaries. This optional reconstruction can require buffering. It is unnecessary for the output theorem, and selecting just the first occurrence of each nonhalting tag would not justify it.

## 7. What the interfaces compute

Fix the tape machine, with its finite rule table represented literally. Let N be input length, V the number of tree nodes in a snapshot, and L the number of S leaves in one selected hole.

| Interface | Bound and interpretation |
|---|---|
| Initial term | At most 2(A + BN)−1 tree nodes for explicit machine-dependent constants A and B, proved by `input_linear`. |
| Initial construction | Direct list evaluation uses O((N+1)³) word operations. A sequential implementation writes the same prefix expression in O(N+1) multitape steps. The [algorithmic proof](lean-g3/Encoder.md) includes serialization. |
| Fixed halt test | An instrumented full scan uses at most 122V constructor comparisons. Early stopping can use the same per-node test. |
| One hole | At most L path visits. The structural budget in [DecoderBound](lean-g3/G3/DecoderBound.lean) is at most (31+5F)L with fixed table-call allowance F. The four decoded stacks contain at most 4L symbols combined. |

These are separate costs. A single scan can retain the first matching address and decode that one hole. The bounded table lookups use only the dimensions, including the compiled control modes for a source machine. The final tape conversion changes the control and retains the lists. The estimates do not sum the sizes of a reduction's snapshots or bound the time until a hit. In particular, the encoder never simulates the machine to determine when it stops. For a fixed universal tape machine the input word can include the simulated program and its data. The same fixed compiler context, schedule, detector and output reader then serve all such words.

**A concrete bound on the combined reader.** Here is a separate implementation argument for prefix strings, so the bound does not assume constant-time jumps over an arbitrary subtree. On a valid prefix expression, the end of any subtree can be found by counting open child slots. Start with one, add one at an application and subtract one at a leaf, stopping at zero. One scan suffices. A unary work tape implements each update in constant time. Thus any fixed child address can be resolved in O(V) multitape steps, including a return to the starting mark. Use separate marker tracks for the candidate root and the scan. Invalid input can first be rejected by the same slot count, checking that zero is first reached exactly at the end.

Test the V possible roots in prefix order, resolving the fixed finite list of pattern addresses at each. Only the first successful root needs a descent. Each of at most V visits resolves a bounded number of child addresses, emits at most one bit and moves to a proper subtree or stops. The remaining decoding uses a fixed stride, at most a fixed number of slots per token, a finite table and a fixed number of passes over the records. Timing information may be omitted from the result. This implements the same first-match function in O(V²) multitape time on every input, including unsuccessful searches. The linear structural counts above use tree access. Neither analysis depends on the existence of a valid machine history inside a candidate tree.

## 8. Universality consequence

**Corollary.** In the deterministic sense of computation by a fixed reduction order and a stopping observation, pure S computes every partial computable word function. One fixed choice of the three interfaces suffices, with the program supplied as part of the input word.

**Proof.** Use the [universal Turing machine theorem](https://people.cs.umass.edu/~immerman/pub/computabilityAndComplexity.html). Fix once and for all a deterministic universal machine U. On a word consisting of a binary program, a distinct separator and binary data, U simulates that program on the data. Use nonblank letters for both binary digits. On success require U to put the output word at the head, followed by a distinct end symbol, and enter a single halt state. These conventions can be implemented by U itself. Its finite control can reserve delimiters, mark the origin to simulate a one-sided tape if needed, and on completion copy a finite output into a delimited region and return to its beginning. Renumber the states and letters as in §1. The transition at the halt is immaterial.

Apply §2 with T = U. The external encoding concatenates the two strings with a separator and applies the fixed construction of §7. Run ticks until D occurs. If the program is undefined, U never reaches its halt and there is no hit. If it returns a word, a hit occurs and the first such tree yields the exact halted configuration. Scanning the right list up to the end symbol returns that word, including the empty word. On an arbitrary malformed output list reject a missing delimiter. This last scan takes at most the length of the returned list. Only the S evolution is run until an event of unknown time. The initial encoding and the reader have the independent bounds in §7. This proves the corollary.

The same specialization gives undecidability of eventual detection for this one D by reduction from the halting problem. The [challenge announcement](https://writings.stephenwolfram.com/2021/06/1920-2020-and-a-20000-prize-announcing-the-s-combinator-challenge/) discusses both deterministic evaluation and a stronger question about a whole branching graph. The theorem here addresses the deterministic formulation.

## 9. Verification and scope

The [Lean project](lean-g3/README.md) is the precise version of the reduction. Its implementation includes a finite palette enumeration, a fixed choice of lock words and an executable output reader. The theorem quantifies over all finite state and alphabet bounds. The construction includes large constants. The [small replays](small-run/README.md) and [one-transition example](one-step/README.md) use restricted palettes and smaller parameters. Their role is to exercise individual contractions. The Python examples and the Lean compiler have separate enumerations.

The result is deterministic input-output emulation by pure S. It also proves a statement about every fair sequential schedule. It does not simulate all branches of an arbitrary nondeterministic machine, establish a complexity-efficient universal simulation, or assert that arbitrary outermost histories are safe. The source universality theorem invoked in §8 and the multitape implementation bounds in §7 are mathematical arguments outside the Lean development.
