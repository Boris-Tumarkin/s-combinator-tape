<a id="top"></a>

# Computing with pure S by a fixed subtree observation

**A proposed solution to the Wolfram S Combinator Challenge**  
Boris Tumarkin · atikot@gmail.com · 13 December 2026 · version 2.0  
This paper extends the submission of 12 December 2026, "A tape in pure S reduction" (version 1.3). Its main theorem is stronger, and it is machine-checked in Lean 4. The earlier paper is unchanged in the same repository. Its second theorem, on unrestricted rewriting, is not repeated here.  
Prepared with two AI systems. Section 10 states who did what and how the proof was checked.  
Lean project, programs and the text of this paper: <https://github.com/Boris-Tumarkin/s-combinator-tape>, folder supplement-2, commit f7decfa

**Abstract.** A finite tree made of S and binary application can encode a deterministic two-way tape machine and an input. Apply only S x y z → (x z)(y z), contracting the innermost redexes in parallel. Inspect each tree for one fixed two-hole pattern. A hit eventually occurs exactly when the tape machine halts. From any hit a single descent in the tree recovers enough information to return the entire terminal tape and control state. The same conclusion holds for every fair sequential innermost schedule. For fixed machine dimensions the output reader needs neither the transition table nor the input. A stronger observation recovers the time, previous stacks and next stacks of every designated stack transition. These statements include computations of arbitrary finite length and are proved in Lean 4.36.0.

[Formal theorem](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/Emulation.lean) · [Verification and scope](#appendix-h) · [Construction](#appendix-a) · [Proof of the costs](#appendix-i)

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

The exact definitions are `start`, `readout` and `Computes` in [Emulation](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/Emulation.lean). Theorems `readout_at`, `readout_total_at_hit`, `initial_redex` and `emulation` state the claims. The word “halt” refers to the simulated computation. All the encoded S runs themselves continue.

## 3. From the tape to two stacks

Use two lists with their tops first. The left list starts with the nearest cell strictly left of the head. The right list starts with the current cell. A missing cell reads as 0. The pointwise equation in [TapeSource](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/TapeSource.lean), `step_spec`, asserts that after displacement δ the cell with new coordinate i−δ has the old value at i unless i = 0, where it has the written value. The equation holds for every integer i.

The target machine selects one stack by its current control. It replaces a present top by a word of length at most two and an absent top by at most one symbol. In the ready state it consults the right stack. On a stay it writes the new symbol there. On a right move it removes the old scanned cell and pushes the written symbol onto the left stack. On a left move it writes on the right stack, removes the left top with blank default, and pushes the removed value onto the right. Intermediate states save the pending new control and any needed symbol. Only a ready halt is coded as a stack halt.

Let C(s) be the number of stack steps through s tape instructions, counting an absorbing step as one. The proofs `clock_bounds` and `simulate` give s ≤ C(s) ≤ 3s and equality of the resulting configuration with the representation of the tape configuration at time s. Conversely, if a stack halt occurs at time h, the run has the same value at C(h) by absorption. Simulation at that boundary shows that the tape has halted by h with precisely the recovered tape. This proves both directions including terminal data. The input stack length sum for w is exactly its length.

## 4. The S construction

The [construction and row argument](#appendix-a) and the following appendices specify the generator in detail. Here we isolate what the input-output proof uses from them.

1. [Local](#appendix-b) and [Supply](#appendix-c) build a closed generator. It can print any finite list from a finite packet palette after a fixed opening and before a terminal block. Reflecting, discarding and duplicating arguments also create many unsuccessful alternatives. Each such branch must be included in soundness.
2. [Marker](#appendix-d) identifies the literal event in an intermediate S tree. The final negative acting on the bracketed terminal supplies its right side. A designated positive supplies its left side. Such a subtree is enabled even when ancestors are still reducing.
3. [Locks](#appendix-e) and [Rails](#appendix-f) use opposite signs for paired advances and permit deletion of one positive. Locks synchronize finite compatibility checks. A successful pair of readings enforces the neighboring comparisons and internal joins of a proposed computation. Two visits to the same row refer to the same physical word. A reverse comparison is permitted. The following forward move recovers the original temporal data by determinism.
4. [Trace](#appendix-g) excludes joining unrelated starts. In particular a marked block offered independently beside the final surplus of a terminal grant could succeed for **every** k. The proof in [FullPayment](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/FullPayment.lean) exhibits this artificial success. At an actual full crossing the payer has already spent a positives on the preceding body's end and must spend all remaining k on the offered block. Opening a spare wrapper first consumes one additional positive. An intact payment at a true block must come from the particular earlier exit described in Supply §5.5.

It follows that some raw hit is possible exactly when a genuine row with the corresponding tag can be printed. That statement alone leaves a question about the data in an individual match. We address it next.

## 5. Why the actual matched subtree contains the answer

Fix an occurrence of the event with index i and left hole u. Index 10 is the stop event. Nonhalting indices distinguish the old control and the claimed top. The right hole can be arbitrary. The following argument holds for **every** finite innermost history and every occurrence in its final tree.

**Retaining u.** The local exclusion theorem is strengthened to exclude this particular u. At the only potentially observing call, if the positive has index i and the argument represents the terminal marker, its residual data must be unable to represent u. The induction through all other calls keeps u unchanged. [ExactLow](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/ExactLow.lean) proves this for literal contractions. [ExactStep](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/ExactStep.lean) propagates the condition through all menu and private-site cases.

**Reading a path.** A signed value has a tail under the right bracket. The negative and positive cases emit false and true. Inert wrappers emit nothing. A wrapper retaining one field leads to that field. At a stored join the walk follows the right side. [ExactWalk](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/ExactWalk.lean) gives the complete two-constructor pattern match and proves the equations for a word, a stored continuation and the terminal B. The walk uses only one descending path and no supplied annotations. It works with inert wrappers that can occur on an actual reduction, so its proof need not assume that every address always has a particular unwrapped spelling.

**Real continuations.** The earlier existence proof could attach a hypothetical terminal packet to a missing continuation, enlarging the set of candidate readings. That enlargement would be unsound as evidence about a physical payload. Define a continuation to be backed if following the uniformly chosen stored successors reaches the actual terminal base. A missing successor fails this test. Each actual successor is structurally smaller. The test belongs to the proof only.

Let U be the bit string from walking u. Suppose no completed launch has a successful reading with U immediately after the observed mark. At each pair of cursors maintain the following implication in both orientations.

> If a reading can reach the mark on the first side and the final negative on the second, and the second continuation is backed, then the first continuation is backed and the suffix after the mark has bits different from U.

At a common start the backing implication is reflexive. The excluded suffix follows from the supposition, the launch-padding calculation, or exclusion of internal and ordinary writer starts. Prefixing any consumed pair of comparison words preserves the implication. On a short entrance both orientations are impossible. On a full entrance the payer keeps its own base. The other side passes through the one stored block supplied by the exit. The backing condition for that input is equivalent to the condition for that block's successor. Removing the k opposite pairs preserves the implication. If the two selected descendants instead come from a single later suffix, apply the common-start case there. These are [ExactJoint](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/ExactJoint.lean), [ExactCatalog](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/ExactCatalog.lean) and [ExactExit](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/ExactExit.lean).

At the proposed hit the terminal side is backed. So the paying cursor is backed as well. Its represented tail reads exactly its completed suffix by induction through the stored input chain. If that tail represents u the bits equal U, contradicting the invariant. Thus the supposition fails. This proves `raw_word` in [ExactSound](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/ExactSound.lean).

**Identifying the row.** On the successful spelling, every preceding row is unmarked. The final Q header carries the selected mark and its remaining suffix has no such mark. The uniqueness argument in [TrackRows](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/TrackRows.lean) therefore identifies the suffix from the preceding paragraph with the one immediately following that header. The result `raw_payload` says that the bits obtained from this particular u are precisely the post-mark bits of a genuine final row.

## 6. Decoding and the converse

Starting at the header's first lock, [TrackDecode](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/TrackDecode.lean) samples the slots at fixed intervals and alternates the A and B roles. It recognizes the penultimate token by its data. The two terminal tokens are fixed blanks. [Payload](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/Payload.lean) reads the two controls, the event index and four tracks of symbols. Filtering padding recovers both old stacks and both successor stacks. Given the launch width d and row width w the stack step number is (w−d−4)/4. For the final output the timestamp is discarded. [WithOutput](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/WithOutput.lean) proves that changing d does not affect the returned configuration. The reader uses d = 0 and needs no access to the input.

[RunOutput](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/RunOutput.lean) proves `decode_each`. For every matching subtree, its decoded report has some time s, the true control and stacks after s stack steps, their actual successor and the correct tag. Conversely fix s **before** choosing a match. [TimeWitness](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/TimeWitness.lean) follows the printed history of that time and retains its precise post-mark suffix. [ExactPositive](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/ExactPositive.lean) realizes the reading with the same suffix in the physical left hole. The enabled event can be reached on parallel ticks and on every fair run. Theorem `decode_every_time` keeps both hole contents fixed across these schedules.

Now at any halt match the reported old configuration is halted and the next configuration is equal to it. Two halted configurations on one deterministic run agree by absorption. Consequently the first occurrence found by [Collect](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/Collect.lean) suffices. Conversely any halt has a match on the promised schedules. Composing with §3 yields the main theorem. For an infinite computation every tape configuration at time s also has an observable event at stack time C(s). Events can be duplicated or discovered out of chronological order. This is an existence assertion at each instruction boundary. The timestamp counts stack steps. An intermediate mode may still have a pending tape write even if its saved target control is m. Projecting that mode onto its target control alone would therefore give an invalid stopping criterion. Only the dedicated stack halt has index 10.

One can recover the ordered run from the full set of reports as follows. Use the launch width, examine every matching address for every possible tag, and retain the reports indexed by stack step. Repeated indices agree by determinism and `decode_each`. Each finite prefix eventually arrives in full, since it needs only finitely many occurrences supplied by `decode_every_time`. In stack order retain only ready modes. The one-step cases in §3 show that these are exactly the instruction boundaries. This optional reconstruction can require buffering. It is unnecessary for the output theorem, and selecting just the first occurrence of each nonhalting tag would not justify it.

## 7. What the interfaces compute

Fix the tape machine, with its finite rule table represented literally. Let N be input length, V the number of tree nodes in a snapshot, and L the number of S leaves in one selected hole.

| Interface | Bound and interpretation |
|---|---|
| Initial term | At most 2(A + BN)−1 tree nodes for explicit machine-dependent constants A and B, proved by `input_linear`. |
| Initial construction | Direct list evaluation uses O((N+1)³) word operations. A sequential implementation writes the same prefix expression in O(N+1) multitape steps. The [algorithmic proof](#appendix-j) includes serialization. |
| Fixed halt test | An instrumented full scan uses at most 122V constructor comparisons. Early stopping can use the same per-node test. |
| One hole | At most L path visits. The structural budget in [DecoderBound](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/DecoderBound.lean) is at most (31+5F)L with fixed table-call allowance F. The four decoded stacks contain at most 4L symbols combined. |

These are separate costs. A single scan can retain the first matching address and decode that one hole. The bounded table lookups use only the dimensions, including the compiled control modes for a source machine. The final tape conversion changes the control and retains the lists. The estimates do not sum the sizes of a reduction's snapshots or bound the time until a hit. In particular, the encoder never simulates the machine to determine when it stops. For a fixed universal tape machine the input word can include the simulated program and its data. The same fixed compiler context, schedule, detector and output reader then serve all such words.

**A concrete bound on the combined reader.** Here is a separate implementation argument for prefix strings, so the bound does not assume constant-time jumps over an arbitrary subtree. On a valid prefix expression, the end of any subtree can be found by counting open child slots. Start with one, add one at an application and subtract one at a leaf, stopping at zero. One scan suffices. A unary work tape implements each update in constant time. Thus any fixed child address can be resolved in O(V) multitape steps, including a return to the starting mark. Use separate marker tracks for the candidate root and the scan. Invalid input can first be rejected by the same slot count, checking that zero is first reached exactly at the end.

Test the V possible roots in prefix order, resolving the fixed finite list of pattern addresses at each. Only the first successful root needs a descent. Each of at most V visits resolves a bounded number of child addresses, emits at most one bit and moves to a proper subtree or stops. The remaining decoding uses a fixed stride, at most a fixed number of slots per token, a finite table and a fixed number of passes over the records. Timing information may be omitted from the result. This implements the same first-match function in O(V²) multitape time on every input, including unsuccessful searches. The linear structural counts above use tree access. Neither analysis depends on the existence of a valid machine history inside a candidate tree.

## 8. Universality consequence

**Corollary.** In the deterministic sense of computation by a fixed reduction order and a stopping observation, pure S computes every partial computable word function. One fixed choice of the three interfaces suffices, with the program supplied as part of the input word.

**Proof.** Use the [universal Turing machine theorem](https://people.cs.umass.edu/~immerman/pub/computabilityAndComplexity.html). Fix once and for all a deterministic universal machine U. On a word consisting of a binary program, a distinct separator and binary data, U simulates that program on the data. Use nonblank letters for both binary digits. On success require U to put the output word at the head, followed by a distinct end symbol, and enter a single halt state. These conventions can be implemented by U itself. Its finite control can reserve delimiters, mark the origin to simulate a one-sided tape if needed, and on completion copy a finite output into a delimited region and return to its beginning. Renumber the states and letters as in §1. The transition at the halt is immaterial.

Apply §2 with T = U. The external encoding concatenates the two strings with a separator and applies the fixed construction of §7. Run ticks until D occurs. If the program is undefined, U never reaches its halt and there is no hit. If it returns a word, a hit occurs and the first such tree yields the exact halted configuration. Scanning the right list up to the end symbol returns that word, including the empty word. On an arbitrary malformed output list reject a missing delimiter. This last scan takes at most the length of the returned list. Only the S evolution is run until an event of unknown time. The initial encoding and the reader have the independent bounds in §7. This proves the corollary.

The same specialization gives undecidability of eventual detection for this one D by reduction from the halting problem. The [challenge announcement](https://writings.stephenwolfram.com/2021/06/1920-2020-and-a-20000-prize-announcing-the-s-combinator-challenge/) discusses both deterministic evaluation and a stronger question about a whole branching graph. The theorem here addresses the deterministic formulation.

## 9. Verification and scope

The [Lean project](#appendix-h) is the precise version of the reduction. Its implementation includes a finite palette enumeration, a fixed choice of lock words and an executable output reader. The theorem quantifies over all finite state and alphabet bounds. The construction includes large constants. The [small replays](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/small-run/README.md) and [one-transition example](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/one-step/README.md) use restricted palettes and smaller parameters. Their role is to exercise individual contractions. The Python examples and the Lean compiler have separate enumerations.

The result is deterministic input-output emulation by pure S. It also proves a statement about every fair sequential schedule. It does not simulate all branches of an arbitrary nondeterministic machine, establish a complexity-efficient universal simulation, or assert that arbitrary outermost histories are safe. The source universality theorem invoked in §8 and the multitape implementation bounds in §7 are mathematical arguments outside the Lean development.

## 10. Authorship and checks

### Provenance

This work was done with two AI systems, in sessions started and directed by the author. The statement below names every contributor.

* **Boris Tumarkin**, author and submitter, started the project, chose the problem and the direction at each stage, ran both systems, passed the output of each one to the other for checking, and takes responsibility for this submission. The mathematical content was produced by the two systems as follows.
* **ChatGPT** (OpenAI) produced the construction, the proofs, the text of Sections 1 to 9 and of Appendices A to J, the Lean 4 project and the Python programs.
* **Claude** (Anthropic, model Claude Fable 5.2) tested the first written version of the construction in three separate sessions and one follow-up, each with the instruction to break one part of it. The tests found no counterexample and listed 13 gaps in the written argument. The revised text in Appendices A to G addresses each of them. That revision was not tested again, and the Lean proof does not rely on it. Claude then built the Lean project from source on a second computer and audited it as described below. It wrote this section and assembled the paper from the parts.

### The statement that is machine-checked

The Lean 4.36.0 project is in the folder `supplement-2/lean-g3` of the repository, at commit f7decfa. The main theorem is in `G3/Emulation.lean`:

    def start (T : Machine m n) (x : Config m n) : Tm :=
      Encoding.seed (compile T) (encode x)

    def readout (m n : Nat) (t : Tm) : Option (Config m n) :=
      (answer (states m n) (n+1) t).map (decode m n)

    def Computes (T : Machine m n) (x y : Config m n) : Prop :=
      ∃ s, run (step T) x s = y ∧ y.control.val = m

    theorem emulation (T : Machine m n) (x : Config m n) :
        (∀ t, IRed (start T x) t →
          (pattern t ↔ ∃ y, readout m n t = some y) ∧
          (∀ y, readout m n t = some y → Computes T x y)) ∧
        (∀ y, Computes T x y ↔ ∃ k, readout m n (ticks k (start T x)) = some y) ∧
        (∀ r : IRun, r.tree 0 = start T x → r.Fair →
          ∀ y, Computes T x y ↔ ∃ k, readout m n (r.tree k) = some y)

Here `Machine m n` is a deterministic tape machine with states 0 to m, where m is the halt state, and symbols 0 to n, where 0 is the blank. A rule gives the next state, the symbol to write and a move to the left, to the right or none. `Config` holds the state and the two halves of the tape. `Tm` has the two constructors S and application. `IRed` is a finite sequence of innermost contractions, `ticks k` is k parallel innermost ticks, and `IRun` with `Fair` is a fair infinite innermost run. `pattern t` says that the pattern D of Section 2 occurs in t. The numbers m and n, the machine and the configuration are arbitrary.

The theorems `initial_redex` (one redex in the initial tree), `input_linear` (size of the initial tree) and `every_configuration` (every configuration the machine passes through is reported by an event, also when the machine never halts) are in the same file. The halting equivalence alone, for two-stack machines, is `G3.Encoding.fixed_pattern` in `G3/Halting.lean`.

### The audit

The audit was done on 13 December 2026 on a second computer (Windows, Lean 4.36.0, commit 611c117b), from the source files, with no build products.

| Check | Result |
|---|---|
| Source scan of all 131 Lean files (21,213 lines) | No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `opaque`, `extern`, `implemented_by`. No macros and no elaborators. The only imports are `Std` and the project's own modules. |
| `lake build` | Exit 0 in 218 s. 129 modules, no error, no warning. |
| `#print axioms G3.TapeSource.emulation` | `propext`, `Classical.choice`, `Quot.sound`: the three standard axioms, nothing else |
| `lake env lean Audit.lean` (237 named results) | Output equal to the recorded file `audit.txt` line by line. No result uses another axiom. |
| The statement as the kernel stores it (`#check`, full names) | Quantified over m, n, the machine and the configuration. No further hypothesis. |
| Every definition that the statement uses, printed and read: terms, innermost step, run, fairness, parallel tick, the pattern, tape machine, step, `Computes`, `start`, `readout` | They say what Sections 1 and 2 say. |
| The reader `readout`, read as a program | It takes the term and the two numbers m and n, and nothing else. It finds the first match of D, makes one descent through the left hole that emits one bit for each sign, takes the slots at fixed distances, and looks them up in a finite table. It does not receive the rules of the machine or the input, and it does not simulate the machine. |
| `start` and `readout` | Ordinary compiled definitions, so they are computable functions. Small parts of the encoder were evaluated. `readout` returns nothing on small trees that hold no match. |
| The five files in `lean-g3/STape` | Byte-identical to the Lean files of the earlier paper. Terms, steps, runs, fairness and the parallel tick are those definitions. |
| Two concrete machines, in a separate file written for the audit | A machine that writes one symbol, moves right and halts: Lean derives from `emulation` that some tick makes the reader return exactly that tape, and that the reader returns nothing else on any reachable tree. A machine that never halts: the reader returns nothing and D never occurs. So the statement is not empty. |
| `lake env leanchecker --fresh --verbose G3` (replays the project and all that it imports in a new kernel environment, one thread) | Exit 0 in 367 s |

The audit read the statements, the definitions and the axioms. It did not read the proofs. The Lean kernel checks those.

To repeat the check, with [elan](https://github.com/leanprover/elan) installed:

    cd supplement-2/lean-g3
    lake build
    lake env lean Audit.lean
    lake env leanchecker --fresh --verbose G3

### What is not machine-checked

* **The corollary of Section 8.** It uses the existence of a universal tape machine, which is the textbook theorem. No universal machine is formalized.
* **The time bounds of Section 7 and Appendix J.** The bounds on the number of tree nodes, on the comparisons of the detector and on the work of the reader are Lean theorems (Appendix I). The multitape time bounds and the time to construct the initial term are written arguments.
* **The written proofs of Appendices A to G.** They describe the construction for a human reader. The Lean project is the precise version. Where the two differ, the Lean project counts. That the appendices and the Lean project agree in every detail was not checked.
* **The Python programs.** The small replays in the repository use short lock words and a restricted list of packets. They are special cases, not instances of the Lean encoding.

### Limits of the result

* The theorem is for innermost reduction: the parallel innermost tick and every fair sequential innermost run. Nothing is asserted for other reduction orders.
* A match is an event. The matching application is an enabled redex, and a later contraction can remove it. An observer must test every tree of the run.
* The initial trees are very large. In the Lean encoding the central parameter k is about 6.8·10¹¹ for a tape machine with two states (one is the halt state) and two symbols (one is the blank). No tree of the general encoding has been built or reduced.
* No bound is given on the number of contractions or on the size of the trees of a run.
* The earlier paper (version 1.3) has a theorem on unrestricted rewriting. This paper has none.

## Appendices

Appendices A to G are the written account of the construction. Appendix H is the report of the Lean project, Appendix I states the size and cost bounds that are Lean theorems, and Appendix J is the written argument for the time to construct the initial term. Their text is that of the files in the folder `supplement-2` of the repository. Only the headings and the links were changed.

<a id="appendix-a"></a>

## Appendix A. A fixed two-hole pattern for halting in pure S

**Theorem.** Write application by juxtaposition, [u]=S u, P(u,v)=S u v and Tᵢ for S with i brackets. Fix

    G = P([S],[S])        O = P([P([G],[G])],S)
    B = P(O,T₉)           A = P(O,T₁₀)
    D = P([A],[*]) · P(B,[*]).

There is an effective encoding E of deterministic two-stack machines and inputs as finite closed pure S trees. Each input tree has exactly one initial redex. These statements are equivalent.

1. The machine halts on the given input.
2. Some finite sequence of individual innermost S contractions from E reaches a tree containing D as a subtree.
3. Every fair innermost schedule from E encounters D.
4. Some iterate of simultaneous contraction of all innermost redexes from E contains D.

An innermost redex is enabled when all its proper subtrees are normal. A schedule is **fair** if, from every time at which a redex is enabled, that occurrence is contracted after finitely many further steps. Occurrences are distinguished by their addresses. A finite schedule counts as fair only if it ends in normal form.

A match is a literal binary-tree match. The stars denote arbitrary independent subtrees. There is no test of equality, normality, ancestry, labels, or of a path leading to the match. The observer needs a single tree traversal, with constant work per position. In particular the bounded-pattern decision problem is undecidable even for this one fixed pattern. The matching application may itself be contracted.

There is a stronger statement about top-of-stack operations. It uses the same encoding with additional distinct tags for nonhalting instructions. A designated event is a literal enabled S call with the displayed shape, changing only the tower index 10 to the tag of the event. Each such call carries the true current stacks and their actual successor at the represented step. It is impossible to expose a designated call reporting a wrong top for that step. Conversely every step, including the stop if any, has such a call on every fair schedule. Several copies and an arbitrary order of discovery are allowed. See §5 for the operational scope.

**Scope of the Lean proof.** [G3.Encoding.fixed_pattern](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/Halting.lean) proves the four equivalent conditions and uniqueness of the initial redex. In the same file `tag_iff` identifies exactly which event indices can occur. [Payload.correct](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/Payload.lean) verifies the old and new configurations and time given a successful final row. [ExactSound](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/ExactSound.lean) and [RunOutput](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/RunOutput.lean) extend the result to the two concrete holes of every match and the structural walk of §5. The [main paper](#top) derives exact tape-machine output and explains the separate cost bounds. The [verification report](#appendix-h) gives the reproduction commands.

### 1. Machine convention

Use a deterministic finite control with two stacks of finite words, top at the left. In a nonhalting state q the control designates a stack i. A rule for its top symbol, including the empty case, gives the new state and replaces the top by a word of length at most two. In the empty case it adds at most one symbol. There is one absorbing halt state. Use a special padding symbol 0 outside the stack alphabet.

This model can run a tape machine. Keep the scanned symbol in finite control and the two sides, nearest first, in the stacks. A right move pushes the written symbol on the left, then removes the right top into the control, taking a blank on empty. A left move interchanges the two roles. Pushing on a nonempty stack replaces its top x by the two symbols written-symbol, x. A stationary change leaves the requested stack unchanged. Intermediate states remember which half of the move is pending. Thus a decision procedure for halting of these machines would decide tape-machine halting. The latter is impossible by the diagonal argument. With such a procedure a program on input e could loop if program e halts on e and halt otherwise. Running it on its own code contradicts either answer.

### 2. A regular row for a stack transition

Use the rows, packets and vertical comparison of [Rails](#appendix-f). Only the choice of finite horizontal automaton changes from its tape example. Each row has a header and then the two stacks written side by side, padded with zeroes to the right. A column contains one symbol from each stack. The header contains the old control, the claimed top of the requested stack and the predicted next control. The cells contain their old and predicted columns. All rows have at least twelve tokens and at least three final zero columns for both tracks, including predictions. Take an even initial width w with at least six spare columns. Each temporal step adds one column.

The first four temporal steps leave the configuration unchanged. Thereafter take a machine step when leaving phase 1 modulo four, using the absorbing loop at a halt, and hold on the other phases. Count the initial row as phase 1 with a separate initial kind. Thus the configuration at temporal distance 4+4s is the configuration after s machine steps. The row there predicts one more step. Vertical comparisons copy the old row's predicted control and columns into the next row's old control and columns. The extra last column is zero. In the event version the final Q may be any phase-1 row of the allowed final kind. Its header carries the event tag determined by this row. Use index 10 only for a halt. Use a different index greater than 10 for every other pair of control and proposed top.

Here are finite checks giving a horizontal automaton.

* At the header select the control and the top proposal. Calculate the predicted control and replacement by the rule or hold. Check the proposal at the first column. Copy the other stack throughout. Enforce zero padding after the first zero of each old stack.
* For replacement by one letter, write it first and thereafter copy. For replacement by two letters, write the first and retain the second. At each later column write the retained letter and retain the old letter. For a pop of a nonempty stack, remember each new letter until the next column and require it to be the next old letter. For empty input with empty replacement just copy zeros. Require any outstanding letter to be zero at the right margin.
* Count positions up to the minimum and check parity, row kind and phase. A transition consuming a pair of zero columns, old and predicted, may enter a fixed penultimate state once the minimum is met and all further all-zero columns are legal. That state forces the last two all-zero columns. Erase temporary data on entry to this suffix. Thus the terminal A,B transitions can be fixed in advance. Both color guesses of this terminal pair can be end, since the last row never has a following row and its penultimate A faces the previous last B.

Both necessity and sufficiency of the stack check follow column by column from the one-letter delay. Even a real push needs only one more column, so the initial spare margin suffices forever. The entire initial row, the second header and the initial row's guesses about the second row are computable without exploring an unbounded run. The second row is a hold and its kind and outgoing checks are fixed. The variable palette need never supply an initial or second header.

### 3. From a machine to one application

Make the finite vertical compatibility table, including the comparisons of horizontal states specified in Rails §3. The two guesses in an A,B pair are shared inside that packet. A label includes the guesses it needs to expose. Each forbidden pair can be excluded with a sign slot. More economically, any rectangle of forbidden pairs can be excluded by one slot which is negative on its A set and on its B set and positive elsewhere. The single-label rule of Rails is a special case. Extra slots with negatives on just one side are harmless. Use them when needed to record data uniquely. This makes the old and predicted columns and header recoverable from their slot strings.

Use the three locks of [Locks](#appendix-e). Take the packet formulas and lengths of Rails §4. An upper bound on the number of negatives of a last B body can be used in m₀ in place of the maximum, for instance the whole body length b. The inequalities m₀+1<a and m₀ sufficient for the extension payment still hold. The launch is the literal initial row with the following D header and its tail, preceded by the counted padding and negative run. Its count p stops just before that D header's unique grant. The remaining signs include further negatives. The palette consists of all allowed nonterminal packets of the variable rows. Use the fixed terminal packet with the unique final pair as the bottom. In particular the final Q header, with the marked sign, belongs to a separate ordinary packet. It cannot be in the terminal packet.

Convert a negative with continuation t to F(t) and a positive to V(t) as in [Supply](#appendix-c). A marked positive of index j uses

    Aⱼ = P(O,Tⱼ)        Vⱼ(t) = P([Aⱼ],[t]).

Install these words in the Build instructions of Supply §1. With H its reserve instruction and Yₑ the terminal word, the entire seed is

    G · P(H,P(O,V(F(Yₑ(B))))).

In particular the number of future rows or packets is absent from the seed. All the builds are finite expressions in normal values. The two initial operands are normal and the root is enabled. For a fixed machine, the templates, palette, vertical tests, k and the tags are constants. Input length determines only the initial literal part and padding. The size of the unshared seed and the construction time are linear in that length for a fixed machine. These constants can be extremely large.

[Local](#appendix-b) proves the complete local calculation of calls, including the returning helpers. [Marker](#appendix-d) proves the literal observation property for index 10. The same proof works simultaneously for the finite set of indices just specified. Every Aⱼ is passive like A. The towers are pure bracket chains with no pair and no occurrence of B. B itself occurs only underneath the last F. No other helper or wrapping has the marked function shape on the tested right argument. An absent tag cannot be selected. The last pair of signs is therefore an opening of the actual final negative with precisely the indicated partner.

### 4. Soundness and completeness

Suppose the detector fires, allowing any one of the event indices for now. Supply §§4–5 classify all extra entries, including partially constructed suffixes. [Trace §§2–4](#appendix-g) follow the two actual ancestors of the hit. In particular, the first time a surviving pair crosses a variable seam, the true packet comes from the saved base of the very body whose exit supplied the other reader's grant. This identity applies anew at each such seam. Here are the source exclusions used in Trace §4, with [Rails §§5, 7–8](#appendix-f).

* A reserve has neither ending sign. A fresh start at a saved input is traced from that input. A common start at a negative cannot move. A start inside the terminal packet has no mark available.
* In an ordinary writer the signed word before the saved input is P^(n+d+2) N Y, where n counts the negatives of Y. The extra N itself cannot be a common start. If both start in the padding, consider the first path to reach the saved input. It must do so to reach the terminal minus. If the payment of the final N^a used padding, the paying path has paid all n+1 negatives from that padding and has P^j N Y left with j≤d+1=k−4, possibly zero. The extra N and the start of Y make k+1 consecutive negatives. No menu alternative has more than k initial positives to pay them. In the other direction the j positives cannot pay the intended packet's k negatives, a suffix's at least k−2 negatives, or the k+1 of another padded packet. In the three remaining forms of Rails §1, all initial positive runs before the next entry have length at most d, including any isolated positive. Hence the k+1 negatives still cannot be crossed. Reaching that next entry consumes at least one of the j positives and leaves the same problem with a strictly smaller j. Induction excludes success. If the payment did not use padding, it came entirely from one run in Y, since the extra N separates the padding from Y.
* The same final payment is necessary for a common start inside a nonterminal packet. Stop at the first exit from that packet by either reader. Starting inside its final N^a is impossible, and a partner already stopped at the mark could not pay the run. The only possible paying runs have length c=a+k. At most k positives remain. At the packet's own continuation the entry lemma forces all k and the intended packet. The two readers are now exactly in the situation excluded by Rails §7. This also excludes a private exit already traced to a grant beside its own continuation.
* Inside the fixed launch, its initial negative run cannot be a common start. At a literal cut between fixed packets the continuation is the particular next packet, beginning with N^k. The same payment argument works without a menu. In every fixed packet before the last, both grants are in a nonlast B. After the separator, if present, and the B comparison, the ordinary crossing would compare the next fixed packet's own A and B, forbidden by their equal phase. Only the last fixed packet needs the Q-end cases of Rails §7. Either grant in its last B forces a penultimate A at the continuation. The extra D header must then face a Q header. The first cell B paired with that Q header would face the same penultimate A on re-entering the continuation after the D header, contrary to the position test. The remaining possible grant is in the D header itself, a nonlast B, giving the same forbidden comparison within the next packet. Thus the two paths must originate in the padding of one launch with its own list.

By Rails §§5–6 the first comparison is the initial header against the particular second header. The next header on each path is the physical successor of the row just read on that path. One path starts a row ahead of the other. Uniqueness of the list means each repeated visit uses the very same packets, including the guesses. To see why this forces genuine whole rows even on a reversal, consider any comparison from two headers.

1. The roles alternate. As soon as either row reaches a last B, that B must face a penultimate A by the position table. That A is joined **inside its packet** to a B. Its outgoing state admits only the last transition, whose old and predicted columns are both (0,0). Thus the longer row has exactly one more token, and its extra B is fixed even though it gets no vertical comparison on this visit. The position table puts the shorter row earlier in temporal order. These facts use no agreement of states across packet boundaries.
2. Consider any B-to-A cut inside either row. Both tokens are compared, since the only possible unmatched token is the final B and the A at the cut cannot be last. Opposite this cut is an A,B pair in one packet. Let g₁,g₂ be its shared guesses. Let χ be the color of the B leaving the cut. The physical crossing forces the entering A to have color χ. In detail, use of the first grant to pay the seam requires a separator on the entering A, and use of the second requires its absence. Choosing the wrong form would compare distinct locks. The first comparison equates the outgoing state of the departing B to g(χ). The second equates the incoming state of the entering A to that same g(χ). This A faces a cell, so it is a cell and has a real incoming state. Each real state includes its row kind and phase. Equality therefore excludes a change of kind at the cut even when two kinds have the same color or phase. Color equality alone would miss such a change. This proof includes the cut after a D header and does not presume temporal direction.
3. Together with the internal A-to-B joins this gives one legal horizontal path per row. The two kinds are constant along their respective rows, so the direction prescribed by consecutive phases is constant throughout the comparison. The checked header and columns, with the fixed extension just proved, implement exactly one temporal step in that direction. The terminal pairing requires the marked header of the final Q opposite the dummy of that very row, after the other visit has checked its full horizontal path.

Let the physical rows be Q₁,D₁,Q₂,D₂,…,Qₕ. Write f for the deterministic temporal transition on configurations including phase, width and the initial flag. Equalities below are on these data. Auxiliary kinds used to indicate proximity to the end need not coincide on two distinct rows. A temporal step always adds one token. A physical passage may increase or decrease the width.

Every physical Qᵢ followed by Dᵢ has f(Qᵢ)=Dᵢ, since the extra D header in its end packet forces the forward phase. In particular D₁ is on the orbit from the prescribed Q₁. Suppose Dᵢ is on that orbit at distance t. On a forward Dᵢ-to-Qᵢ₊₁ passage, Qᵢ₊₁ is at distance t+1 and any following Dᵢ₊₁ at distance t+2. On a reverse passage Qᵢ₊₁ is one token **shorter** than Dᵢ. It is Dᵢ whose last B goes uncompared on this visit, and that B is the forced blank of step 1 above. We have f(Qᵢ₊₁)=Dᵢ. The final kind can only be later, so Qᵢ₊₁ cannot be final. There must be a Dᵢ₊₁ and

    Dᵢ₊₁ = f(Qᵢ₊₁) = Dᵢ.

Thus Dᵢ₊₁ is back at distance t. The predecessor Qᵢ₊₁ may be off the true orbit, since a stack transition can forget a popped symbol. It cannot report an event. Only a final-kind header carries a mark, and the shared-state tests prevent grafting such a header onto this nonfinal row. Nor can this detour change any subsequent D state or its time relative to the orbit. Induction puts every D on the genuine orbit at distance equal to its width minus w. The last Q is a forward successor of such a D and is on that orbit as well.

The final kind has phase 1 and cannot be initial. Its distance is positive and divisible by four. Hence it is at distance 4+4s for an integer s≥0. Its checked header and first column give the actual state, requested stack and correct top after s steps. Its predicted columns give the true successor. The halt tag therefore implies halting.

Conversely take any s and the true history up to distance 4+4s. Give it the allowed initial, second, interior, penultimate and final kinds. Fill the guesses from the actual adjacent rows. Use the finite list of packets so obtained. Supply §3 gives individual innermost paths preparing as many reserves as needed and writing this very list in reverse order above the fixed terminal. Rails §6 and Trace §5 give the reading and its realization in pure S. The specified tagged call is reached. In particular a halt gives D.

An enabled innermost redex persists until contracted. Every other enabled redex is at a disjoint address, since neither can be a proper subterm of the other. The contractions commute. To transport a finite route into any fair schedule, wait for its first redex, commute the intervening disjoint steps past it, and proceed by induction. More explicitly, insert each intervening contraction through the remaining route until it coincides with a route step or commutes past the final enabled call, which stays present until contracted. In the first case remove the coincident step. If the coincidence is with the final call itself we have already witnessed it. The new remaining route is no longer than before. Fairness supplies each still-required first step in finite time, strictly shortening that route. Parallel ticks serialize into such a fair schedule and an enabled call newly produced in a tick cannot be contracted by a different redex in that tick. Conversely a tick history serializes to an individual one. This proves the theorem.

### 5. What is launched and how to read it

The verified event itself is a literal application

    Vⱼ(t) · P(B,[w]).

Write L and R for the left and right children of an application. Take LRR from the event to obtain t. The following [executable walk](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/ExactWalk.lean) handles the inert wrappers as well as the signs. Use these rules in the order shown.

| Current shape | Emit | Continue at |
| --- | --- | --- |
| P(G,[y]) | negative | y |
| P([a],[y]) | positive | y |
| Any remaining P(l,[y]) | nothing | l |
| Any remaining P(l,r) | nothing | r |
| Other | nothing | stop |

By [raw_payload](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/ExactSound.lean) the resulting bits are precisely the signs after the mark of a genuine last row, starting with its first header lock. The [slot reader](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/TrackDecode.lean) alternates the roles, samples the fixed slots and stops at the penultimate token. The last two tokens are implicit blanks. The [payload reader](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/Payload.lean) returns the control and columns, ignoring padding. At a halt this gives both complete output stacks. Counting the tokens gives the width and hence the stack step number by §4 if desired. The decoder does no simulation.

In the explicit unwrapped paths of the [small replays](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/raw_walk.py) a sign goes to RR and the exposed continuation uses RLR as in Supply §5.6. The formal theorem uses the table above and needs no claim that a prescribed address spelling occurs at every saved base.

The first two contractions of the event, writing e=P(B,[w]), give

    Vⱼ(t) · e  →  P(Aⱼ,e) · P(t,e)
                →  (Aⱼ · P(t,e)) (e · P(t,e)).

Thus it actually activates the selected action on a payload containing the successor. There is no external comparison against a stored stack, top or pointer in the observation. For a wrong top the corresponding designated call at that step has no route, by §4. The independent tags permit all events in one seed with the same halt detector.

This is an implementation by checking candidate prefixes inside S. Intermediate builders and comparisons may speculate freely. Only the designated calls assert transitions. The calls may be found out of order, and one certificate need not be built by executing the preceding certificate's final call. In particular the construction does not change the older linked-stack program to prevent every incorrect internal probe. The bounded observation and the set of true event calls are the conclusions proved here.

### 6. The two proposals in a pop

Take a state that removes the left top when present. Suppose the actual stack is 12 with 1 on top, and use the tags of the implementation example. The correct header proposes 1. The next column in the same packet has old left symbol 1 and predicted symbol 2. The next horizontal state remembers the 2 and verifies it against the following old column. The event is the index-12 instance of §5. Its payload predicts the stack 2.

Now propose 2 at the same step. The wrong header can be written. A first column labelled 1 cannot be put after it in the same packet because the incoming state requires 2. If the first column is changed to 2, it disagrees with the prediction 1 on the preceding row. The data slot of the opposite A therefore has N opposite N. The locks on either side of the slot preclude reaching the next aligned cut. Indeed the total weight of the intervening pieces would be −2. In S terms an opening on either of these negatives leaves the other one acting on the opened tail. That action only reflects the tail and loses the partner's origin. Here the local calculations, ignoring inert wrappings, are

    e = P(u,[w])
    V(v) · e  →²  (O · P(v,e)) (e · P(v,e))
    F(v) · e  →   (G · e) ([v] · e)
    G · e     →   P(S,e) · P(S,e)  →  [P(S,e)] (e · P(S,e)).

The second branch in the first line of contractions retains both v and u. In the negative case the return of [v] is trapped beside the failed reflection, leaving only u. Arbitrarily offsetting deletions cannot evade the weight calculation, and the common-source argument in Trace excludes recovering a false event from a surviving suffix. The statement concerns this step. In the example a genuine index-13 call for top 2 belongs to the following step.

<a id="appendix-b"></a>

## Appendix B. The reduction rules used by the guarded supply

This gives the operational foundation for [Supply](#appendix-c).
All terms expand over one leaf S and ordinary binary application.
No choices of a field or of a branch are extra reduction rules.

### 1. Normal calls and returns

Write [x]=S x and P(x,y)=S x y, with application left associative.
The normal forms are precisely S, [x] and P(x,y) with normal
fields. This follows by considering the left spine of an
application. With normal operands the only enabled contraction is

    P(x,y) · z  →  (x · z) (y · z).

Call a value large if some pair P occurs in it. Call a pair
P(x,y) sealed if x is large or y is sealed. A leaf or a bracket
is never sealed, although a bracket can be large.

A call returns if it can reduce by individual innermost steps
to a normal value. For a leaf and a bracket the immediate returns
are [z] and P(x,z) respectively. For a pair the two child calls
must both return, say to u,v. The remaining call is then u on v.
This decomposition follows because an ancestor contraction is
disabled until both operands are normal. It also gives the
converse by concatenating the two child histories and the final
one. Return values are unique, by induction on a returning
derivation, comparing it to any second derivation. A child that
cannot return permanently prevents any contraction at that
ancestor. All steps thereupon take place in the two children,
possibly interleaved.

Every return contains the argument as a **proper** subterm.
A return of a bracket or a pair is a pair. If a pair returns
on a large argument its result is sealed. Prove these statements
together by induction on a returning derivation. They hold
immediately for the leaf and bracket cases. In the pair case
both u and v properly contain z and the final result properly
contains v. Since u is never S, that final result is a pair.
If z is large and x=S then u=[z] and the result P(z,v) is
sealed. Otherwise x is a bracket or pair, u is a pair and v
is large. Apply induction to u on v.

**Nonreturn lemma.** A sealed function cannot return on a large
argument. Suppose a shortest counterexample is P(x,y) on z.
If y is sealed its child call would be a shorter one. Otherwise
x is large. A large bracket [p] returns P(p,z) with p large.
A pair returning on z also gives a sealed result by the preceding
paragraph. In either case u is sealed and v is large, so u on v
would be a shorter counterexample. This contradiction proves
the lemma.

We can therefore follow a call diagram that records either
child of a split and, when both children return, also their
update u on v. Every enabled contraction in any finite history
comes from this diagram. Indeed an initial normal operand has
no internal step. Project subsequent steps independently into
the two children until an update is possible and repeat the
argument there. Conversely a finite route through the diagram
can always be followed. Leave the unused sibling in place,
except where an update requires its normal return.

There is no scheduling assumption in this decomposition. Two
distinct enabled contractions cannot be nested because the
proper subterms of an enabled redex are normal. Thus their
positions are incomparable. The steps commute and either
redex persists until contracted. In a fair history, any fixed
enabled first step of a finite witnessing route eventually
occurs. All earlier steps commute past it, so it can be placed
first without changing the subsequent history. Repeat for the
remaining finite route. In particular an enabled target call
on such a route occurs in every fair history. For simultaneous
innermost ticks one may serialize each finite set of disjoint
steps. An enabled call first created within such a tick cannot
be removed elsewhere in the same tick.

### 2. Interfaces

Below z,t,x stand for sealed values unless otherwise stated.
A request at z is z on [z]. Both z and [z] are large. A join
P(x,t) permits following either field on the same argument.
With an ordinary argument or a request bracket both fields
fail by the lemma. In each of

    D(x)=P(S,x),          P(x,[w]),          P([w],x)

the field x fails and the other application returns normally.
Here w is any normal value. No update can use the return.
Thus these wrappings keep exactly the choices of x. In
particular the presence of a previous mixture under the
bracket in P(x,[w]) gives no extra active field.

Use

    E(u)=P([u],S)       M(u,t)=P([u],[t])
    G=M(S,S)            O=E(M(G,G))
    F(t)=P(G,[t])       V(t)=M(O,t).

The following identities hold on **any** normal w and for
arbitrary normal parameters in E and M.

    E(u) · w → P(u,w) · [w]     → (u · [w]) (w · [w])
    M(u,t) · w → P(u,w) · P(t,w)
               → (u · P(t,w)) (w · P(t,w)).

The intermediate operands are normal because they are bracket
applications to normal values. The first arrows in these
displays each use exactly one contraction. No unlisted
subcomputation is required.

#### Reflection and a negative

G need not be sealed. On z its first split gives D(z) on
D(z), with D(z) sealed. Following its active child reflects
z on D(z), and the other child is normal. On c=[z], put
g=D(c). Here G on c returns

    G · c  →  g · g  →  [g] (c · g) = P(g,P(z,g)).

In F(t) on z the G child therefore fails and the right
child [t] on z is normal. In F(t) on c the G child returns
as just given, while [t] on c gives e=P(t,c), sealed. Now

    P(g,P(z,g)) · e  →  (g · e) (P(z,g) · e)
    P(z,g) · e       →  (z · e) (g · e)
    g · e            →  [e] (c · e) = P(e,P(z,e)).

The two g returns are blocked beside z on e, which cannot
return. This is exactly the opening operation. It supplies
the requesting mixture z as functions on the wrapping e of
the opened tail t. In particular it never supplies z as a
second active component of the argument e.

#### Passive functions and the isolated spare

Let T₀=S and Tᵢ₊₁=[Tᵢ]. Use

    tag=P(O,T₈)        B=P(O,T₉)        A=P(O,T₁₀).

On w=z or w=[z] the first branch of O gives M(G,G) on [w].
Its first split gives F(w) on F(w). The value F(w) is sealed,
even for a bracket w. The ordinary F calculation above needs
only a normal parameter w because the [w] child is blocked.
The spare therefore reflects forever. More explicitly, each
further active argument is F(w) up to iterated D wrappings,
and the F can only reflect on it. There is no request from
this computation. The other branch of O gives w on [w],
a request for ordinary w or a normal bracket application
when w=[z]. Each of tag, B and A adds a returning tower
sibling beside this failed O call. Thus all three have the
same continuing behavior. A itself is used for marked signs.

#### Positives, reserve and menu instructions

For this row take M(u,t) with **both** u and t sealed. On
ordinary z its two continuations are u and z on P(t,z).
That argument is a sealed join exposing exactly t and z.
Both continuations fail. On [z] the only continuing branch
is u on P(t,[z]). The latter is a wrapping of t alone and
the bracket sibling is normal. The failed u branch blocks
the update. The instances are

| Function | u | t |
|---|---|---|
| V(t) | O | signed tail t |
| marked positive | A | signed tail t |
| T(x) | menu action L | C(x)=F^d(x) |
| H | reserve builder h | tag |

Each listed tail is sealed, including the last tail of a
body, which is a sealed saved input or B. In particular
the marked sign has literal function P([A],[t]) before
executing its M split. At an opening the call with that
function and e=P(B,[z]) is an actual enabled redex.

#### Compiler and auxiliary calls

For Push(u,b)=E(M(u,b)), b is G, [O], [A] or [L].
Each b is large. Each Push is sealed since its left
bracket contains a pair. The menu L is a nonempty join
of Push sites, or one such site. Thus L and the builder
h are sealed too. On z the E split gives a request and
M(u,b) on [z]. The request fails by §1. For the other
branch the M formula gives

    (u · P(b,[z])) ([z] · P(b,[z])).

The argument P(b,[z]) is sealed since b is large. The
bracket application is normal. Either u is a remaining
Push, sealed, or u=G, which fails on that argument by
reflection. In both cases the bracket return is blocked.
This verifies by induction every step in the compiler
including its last instruction and every spare. In
particular the helper M(u,b) never acts on an arbitrary
ordinary input in this calculation.

#### Why the interface table is exhaustive

Fix the tag being tested. For a concrete application t define
C(0,t) to hold always. Define C(n+1,t) to mean that no occurrence
of the marked call is enabled in t and that C(n,t′) holds for
**every** single innermost successor t′. The excluded observation
is the genuine call with normal operands. Marker §§2–3 show that
this suffices for the raw subtree test. Using the bound n keeps
the proof valid on infinite computations.

At each n keep these obligations together.

* An ordinary call has a represented function field on a
  represented sealed argument. Each available positive has
  the prescribed continuation on that argument. A mark with
  the terminal argument is the one successful exit.
* A request is a represented field from a mixture y, applied
  to the bracket of **that same** y. An opening continues with
  y on the opened tail wrapped by the blocked bracket. This
  retains the partner set of the request until a field is
  selected.
* A site has one of its actual remaining instruction lists
  on its constructed argument. Its possible spare starts are
  precisely the suffixes, including the original input and
  the fully built word. Auxiliary calls are the returning
  computations displayed in this section or are permanently
  blocked at the parent with each child checked separately.

Here is the induction rule which makes this list sufficient.
An application has a root step, a left step, a right step or no
step. A normal operand allows no step inside it. A split on
normal operands is therefore forced if a step is taken there.
In a returned helper follow its displayed finite computation
until either the budget ends or its result is available.
When one child cannot return, the parent has no root step at
any later time. C for the two children then implies C for the
parent by induction on the budget, reducing the bound for the
untouched child as well. Failure persists after a step, since
a return afterwards would be a return before the step.
When both children return, uniqueness of the two results makes
the next application independent of their interleaving. Until
then a hit must be inside one child. This covers partially
reduced contexts as well as the displayed complete calls.

To close the induction, a join recurs on either child, a
wrapping on its sealed field, and G on the reflected argument.
The F ordinary case reflects or blocks as calculated above.
The F bracket case supplies the opened argument to the
requesting mixture. V, H and T use the two M branches, with
the first giving the passive action or the exact compiler site
and the second applying the old argument to the enlarged data.
A bracket in that second branch returns locally. The E spare
and each remaining Push use the compiler case above. O and its
tag extensions end in the passive cases. Those are all outer
constructors of Supply §2. Each recursive invocation on a
new application follows at least one contraction. Selecting a
subfield without a contraction strictly shortens the remaining
path in the existing join. Thus induction on the budget and
then the selection depth suffices. Supply §5 supplies the
actual closed collection of represented arguments. The formal
versions are `Exclude.Clear`, `Exclude.Rules` and
`Exclude.rules`.

All constructed top-level values in the continuing
calls are now accounted for. A joining operation or
wrapping preserves sealing. Every compiler step produces
a sealed new argument. Every bracket request has sealed
contents, apart from the explicitly evaluated auxiliary
calls above. The isolated spare can involve F of a
bracket but it has no other interaction. The only
updates with two returning children needed beyond the
first arrows of the E and M formulas are the G return
and the F opening just computed, and the auxiliary
terminating calls displayed with them. In particular
arbitrarily interleaving unused siblings cannot create
a further continuation that merges their results.

### 3. What the rules imply for an observation

Any tested opening in these rules is a real call on
normal operands. In particular when a marked partner
is an active field of a requesting mixture, each
descent to it through a join or wrapping preserves
e literally. No equality between subterms in two holes
is required.

The call diagram by itself does not classify arbitrary
raw subtrees. An observer can also see an unevaluated
outer application and the partial work in a blocked
sibling. For the specific two-hole detector the missing
step is proved in [Marker](#appendix-d).
Briefly, the small bracket [B] cannot be created by
a contraction on any of the reached arguments. Its
original location is the final F(B). A tested right
side P(B,[w]) must therefore be born from that field
on a bracket. Until its first use the only possible
opposite terms are the three G states of §2. None is
the tested left side. The opening calculation then
exposes the partners, and a subsequent update strictly
increases argument size by §1. Marker follows the
normal child terms and remaining initial syntax as
well. Thus the reduction analysis and this separate
raw-pattern argument cover both enabled observations
and transient applications. No such claim for an
arbitrary detector is needed.

<a id="appendix-c"></a>

## Appendix C. A guarded reserve for one sequence of signed blocks

One closed S seed can prepare arbitrarily many instructions and
write an arbitrary finite sequence from a fixed palette. On the
specified routes there is one complete data successor at each
boundary. On **every** route a saved argument which offers an
unguarded block start offers no second data field at all. Other
saved arguments can offer proper suffixes. The statements below
describe the physical generator. To use it in an undecidability
proof one still needs to justify which paths can pass the verifier.

### 1. Seed and parameters

Use [x]=S x and P(x,y)=S x y. Write Tᵢ for the i-fold bracket of S.

    E(a)=P([a],S)     M(a,b)=P([a],[b])      D(x)=P(S,x)
    G=M(S,S)          O=E(M(G,G))           B=P(O,T₉)
    V(x)=M(O,x)       F(x)=P(G,[x])         tag=P(O,T₈)
    Push(a,b)=E(M(a,b)).

For a list of values C, let Build(C) start at G and replace its
current value u by Push(u,b) for each b in list order. On input
s it has a path to G on the composition of the maps x ↦ P(b,[x]),
in the displayed order, outermost first. Write a plus for [O] in
such lists and a minus for G. They produce V and F respectively.
Sign strings also denote functions.

Let d≥2. Use a finite palette of ordinary words Y and one terminal
word Yₑ. Every word starts with at least k minuses. Ordinary words
end in at least a consecutive minuses, with a≥2. The terminal
word needs only to end in one minus, directly over B. Allow a
special launch word +^p I with p≥1, I starting in minus, ending
in at least a minuses and having strictly more than p minuses.
Use c as an upper bound on positive runs in the words and I,
excluding compiler and launch padding. The construction works
also with no launch site. Parameters of particular interest are

    k≥7,   a=2k,   c=a+k,   r=k−2,   ℓ=k−1,   d=k−5.

For ordinary Y with n minuses take the action

    Build(+^(n+d+2) − Y).

Let L be a join by P of these actions and Build(+^p I) if
present. Each site is a function on a sealed input. Define

    C(z)=F^d(z)           T(z)=M(L,C(z))      R(z)=F(T(z))
    h=Build(+^(d+1) − [L] −^d)                 H=M(h,tag)
    Kᵢ(Y,x)=V^i(F(Y(x)))                       Jᵢ(z)=V^i(R(z)).

The [L] in the list for h is a single value. The minus before
it constructs R(z) and the final d minuses construct C(z).
Use the **one** closed application

    G · P(H,P(O,K₁(Yₑ,B))).

K₀ has one extra minus around a complete word. The letters K and
J count spare positive signs. All statements about signs and
fields below are by origin.

### 2. Local rules

A pair is sealed if its left child contains a pair or its right
child is sealed. On an argument containing a pair a sealed
function cannot return. The proof and the full local branch
analysis are in [Local](#appendix-b). Every ordinary argument below is
sealed. Joins are binary P trees of sealed arguments. A wrapping
of x can be made by D(x), P(x,[w]) or P([w],x). They leave the
active choices in the sealed child alone. Splitting a wrapping
cannot use the normal sibling beside that failed child. A field
list stops at the specified instructions and signs, keeping their
exact saved parameters. Write x+y for union of the lists when
the precise join and wrappers are immaterial. A request on y
is y applied to [y].

The two splits of E and M give

    E(u) · y    →² (u · [y]) (y · [y])
    M(u,t) · y  →² (u · P(t,y)) (y · P(t,y)).

Either child may be followed. In particular Push(u,b) on y has
a request spare and a route to u on P(b,[y]). The unused [y]
in the M split applies normally and stops. The branch with u
does not return. A remaining Push is sealed. For the final
u=G the argument P(b,[y]) is sealed, since b is G, [O],
[L] or the marked variant [tagₘ] of §5. Thus the G reflection
below applies. This proves the Build formula and
lists all spares, one request on each previously formed suffix
including the original input.

Here are the continuing choices. In the bracket column y is
the contents of the bracket. Wrappings are suppressed.

| Field | On y | On [y] |
|---|---|---|
| O, tag, B | request y | no productive continuation |
| F(t) | reflect y on itself | y on P(t,[y]) |
| V(t) | O or y on t+y | O on t alone |
| T(z) | L or y on C(z)+y | L on C(z) alone |
| H | h or y on tag+y | h on tag alone |

The last three rows use the M formula. At a bracket the second
branch returns normally and is blocked beside the failed first.
O has an additional isolated F(y) on itself, followed only by
reflection, also for bracket arguments. Indeed M(G,G) on [y]
yields precisely that call. The passive tags add returning
tower siblings to O. For ordinary y the G child of F yields
D(y) on D(y). On [y] it returns P(g,P(y,g)) with g=D([y]).
Applying this to P(t,[y]) exposes exactly the y call, with
the g calls returning and blocked. These calculations cover
the auxiliary branches.

All useful ordinary updates on a mixture can therefore add a
V tail, C(z) or a passive tag, reflect, request, or invoke a
compiler as above. A V on a bracket restarts with its tail
alone. At an opening of F(t), the old argument y is blocked
under the bracket in P(t,[y]). Just **one** old partner acts
there. It can add a V tail, start a compiler with a tag or
C(z) added, add one of those without starting it, or leave t
alone. In particular a T partner cannot reinsert itself. L
is never an ordinary data field. It is used only as a function
after T.

### 3. The constructive path

Call the two operands self if both offer the indicated active
choices. G supplies self by reflection. From self a positive can
add its tail while keeping all old choices by two second branches
of that positive. Its first branch can request via O. After
opening a negative with a V partner take the second V branch.
This gives the opened tail as functions on a union of that tail
and the positive's continuation. An F in the opened tail can
reflect through G. A V, T or H there can use its second branch
to give both choices again, along with at most its own additional
contribution.

**Reserve.** Begin at self with H, O, the terminal K₁ and
the already produced reserves. Choose H and its first branch.
Put z=P(tag,y) for the actual input to h. Reach G on J_{d+1}(z),
obtain self and peel every V while keeping the longest one.
Open R(z) with J_{d+1} as partner. This gives T(z) as functions
on its union with J_d(z). Use the second T branch twice. This
adds C(z). Open its d negatives with J_d,…,J₁ as partners in
turn. Use reflection at the intermediate negative tails and
the second H branch in z at the last step. The resulting self
has the earlier choices and exactly one additional reserve R(z).
There is no unguarded T. Iterate to obtain n+1 reserves for
n ordinary writes. Each saved z has just the older reserves,
H, the terminal K₁ and passive fields.

**Delivery.** Suppose self offers V(F(b)) and a selected R(z).
Open R(z) with that positive. Use T twice as above to obtain
self with T(z), F(b) and C(z). A request is available by T's
first branch and the spare of the first Push at any L site.
Open F(b) with T(z) as partner and take its first branch. The
actual resulting call is

    L · P(C(z),P(b,[w]))

where w is the requesting mixture. Its argument offers exactly
C(z) and b. In particular neither the old terminal choice nor
T is free. To start, use the terminal K₁ and the newest reserve.

**Write.** At such an L call write x for its argument, choose
an ordinary site and reach G on V^(n′+d+2)(F(Y(x))), where n′
counts the minuses in Y. Keep the longest V, peel to F(Y(x))
and open this minus and all n′ body minuses in order, using a
successively shorter padding V for each payment. At a body plus
expose its tail by the ordinary second branches. At the final
opening reflect by the guard in the restored x. This gives self
with x and K_{d+1}(Y,x). Spend d more payments on C(z) from x,
using the same route as in the reserve step. Now z and K₁(Y,x)
are present. Use delivery with the newest remaining reserve in
z. The only data body in the next L argument is Y(x).

Thus any specified list can be written, last block first, with
just one data continuation at each constructed boundary. Finally
choose the launch site to reach G on +^p I(x). All steps are
individual innermost contractions. Enabled innermost redexes have
incomparable addresses and persist until contracted, so a finite
path to an enabled call also occurs under every fair innermost
schedule.

### 4. What spurious branches can deliver

Distinguish intervals inside a compiler's private word from
ordinary mixtures. A **saved input** is an argument of h or L
at entry, including an input reached when H or T is the partner
of an opening. It includes the arguments stored under signs and
guards. The terminal body has base B.

**Ordinary writer.** Up to first active contact with x, all
continuations are signed suffixes, G reflections, requests and
the passive spares of §2. Each spare starts on a suffix of the
padded word. Reaching x, other than by the first spare, requires
opening its last F. At that opening there is at most one
additional contribution, the tail of a single V partner. If
it still contains writer padding or ends exactly at K₀, it is
Kᵢ with i≤d+1. Indeed reaching x after entering the padding
requires n+1 openings by tracing that particular x copy through
its negative ancestors. Each opening preserving padding requires
a padding partner and removes one V. No opened tail ever contains
this padding. All other contributions are proper body suffixes
immediately after a positive. In particular an intact unguarded
Y cannot be returned beside x.

**Launch.** The same argument leaves no launch padding, since I
has more than p minuses. Its only possible extra field is a suffix
of I immediately after a positive. A two-reading launch can
indeed have a second live reading when the first reaches x.

**Final run.** Here is a proof that counts positions on the two
actual paths. Work up to the first exit on a given branch. Delete
steps which only copy, reflect, select or wrap. An ordinary positive
can advance one position. An opening retaining both paths advances
one negative and one positive simultaneously. An opening which
loses a path cannot be used to trace that path further back. If two
required copies first have the same ancestor, start the comparison
there. The four ancestry cases in Trace §2 justify this reduction
even in the presence of retained old copies.

1. Immediately after an exit with an extra signed field, the
   exiting path has consumed its last minus. The extra field is
   immediately after the positive which paid it. Stop **at** this
   operation, before any later exposures. Thus the compared
   prefixes end in opposite signs.
2. The exiting path starts before or at the first of the final a
   minuses. This is automatic for an incoming word containing that
   run. If the paths start together on a later suffix consisting
   entirely of minuses, their first two signs would both be
   negative. They could not make a two-path step. A spare on that
   suffix has no other source of positives.
3. Cut the comparison at the instant the exiting reader reaches
   those a minuses. Its remaining word is all negative. No negative
   on the other path can now be paid. Every remaining sign on that
   path up to the exit is positive, with at least one for each of
   the a minuses. Deleting extra positives only lengthens this
   consecutive segment. Switching to another negative loses one
   required path and starts a different comparison.
4. If the other path still has private padding, the preceding
   padding count applies. Otherwise its last a positives are
   consecutive **in the body**, since the first negative separates
   private padding from body signs. Extend their run to both ends
   within that body. If its length is m and j positives remain,
   then a + j ≤ m ≤ c. Hence j ≤ c − a = k. Equality forces m = c
   and exactly a signs consumed in that run. In particular no
   earlier deletion from that run or extra deletion during the
   final payment is possible.
5. A spare K₀ needs one opening for the minus outside the k
   negatives of its body. A residual grant with k positives
   cannot pay k + 1. Retaining the distinction between k and k − 1
   at the first opening is essential.

The proofs of the cut and the length bound are
`Lineage.Together.after_run` and `Lineage.AfterRun.grant` in
`G3/Private.lean`. They also cover paths from two different incoming
suffixes.

**Reserve writer.** The only negative before T(z) is the one
in R(z). At its opening a retained Jᵢ has i≤d. Thereafter T
is an ordinary field of §2. A spare at T asks T and gives L
only on a wrapping of C(z). A spare on F^j(z), 1≤j≤d, asks
that field alone. At its opening the partners only reflect on
the tail. For j>1 this leaves pure reflection, for j=1 it
restores z without any extra active field. Earlier spares
give the request at entry. No private reserve suffix can
export a short guard as an extra V tail.

Thus outside private intervals the possible active fields,
besides passive fields and H,T, are

* Kᵢ with 0≤i≤d+1, Jᵢ with 0≤i≤d and guards F^j(z) with
  1≤j≤d,
* suffixes of Y, Yₑ and I over their respective saved bases.

The initial self satisfies this accounting. The private exits
just proved and the ordinary table give the induction. The
bounds concern exposed fields. A compiler's private padding
may be much longer.

### 5. A closed set of menu and interior states

A **compiler interval** begins when the active branch enters
the private instruction list of h or one site of L. It includes
the construction steps and the signed computation on the site
word, or on any suffix selected by a spare. End the interval on
first reaching the saved base as active data. A spare at the base
ends it immediately. In the reserve case the signed word ends at
T(z). Its first active exposure, alone or with the residual J,
ends that interval. The spare at T(z) therefore starts an ordinary
T request. A spare strictly inside the guard starts a solitary
negative descent to z. A fresh compiler call begins a fresh
interval, even when nested in a larger unfinished application.

**Sterile work** consists of the auxiliary computations proved
incapable of a tested call in Local, including normal returns
blocked forever by the failure of a sibling. A blocked sibling
can still reduce internally. Its own branch must be checked by
Local before discarding it. Failure of the parent alone is
insufficient.

Use now the parameters k,a,c,r,ℓ,d displayed in §1. The following
word hypotheses suffice.

1. Each data body, including Yₑ, has the form F^k A. The rest A
   of each ordinary body includes the whole final F^a run.
2. In the data bodies and I, every positive run of length at
   least a has length at most c and is followed by F^ℓ b.
   Here b denotes the remainder of that particular body. For a
   nonterminal body, including I, b contains the whole final F^a.
   All shorter positive runs are unrestricted.

Write Sᵢ for **any** of the suffixes

    V^i F^ℓ b,        0≤i≤k,

including its exact saved base under b. Write S⁻ for F^(ℓ−1)b
with the same base. Thus S₀ and S⁻ differ by a minus. Denote
the short guard F^(d−1)(z) by C⁻(z). In this section a true
block is an unguarded complete Y(x) or Yₑ(B). Keep all identities
by origin, even if some binary trees coincide.

One may mark a designated positive sign by taking

    tagₘ=P(O,T₁₀),      Vₘ(t)=M(tagₘ,t).

Use [tagₘ] at that list position instead of [O], or Vₘ itself
in the terminal word. All sign and run counts are unchanged.
On ordinary y this positive gives tagₘ or y on P(t,y) and on
[y] gives tagₘ on P(t,[y]). Its tag has the same continuing
branches as O, with an extra blocked returning tower sibling.
When used as opening partner the literal call is Vₘ(t) on
P(u,[w]), exactly as for an unmarked positive. Neither
reflection nor passage through a join or wrapping changes its
function tree. For the application to Trace and to the Lean
proof take every long grant to be unmarked. Require nonempty
minus-ending remainders A and b in the terminal word as well.
Trace §1 gives the additional short-prefix and marking conditions
used to exclude hits there. The length counts alone treat a
marked positive exactly like an ordinary positive.

**Menu theorem.** Outside compiler intervals, every continuation
is covered by the following menu states, the descents from these
states specified below, or sterile work. A menu can have any
of the fields

    passive O, tag, B
    H, T(z)
    Jᵢ(z) for 0≤i≤d,    Kᵢ(Y,x) for 0≤i≤d+1
    C(z),               Sᵢ for 0≤i≤k.

It can also have at most one distinct protected field, from

    a true block,        C⁻(z),        S⁻.

If a protected field is present, neither H nor T is present.
In a **saved input** with a protected field the only other
fields are passive ones and full guards C(z). Every saved
input is a menu. There is no need for a bound on the number
of full guards or surviving Sᵢ fields.

Here and below, listings of possible companions allow their
absence. They are upper bounds. At an opening the selected
partner may be an incoming function on the just opened tail.
The state description counts the data fields after using that
partner. A function H or T used there does not become a data
field by this use.

**Single induction invariant.** Carry the following alternative
at **each** continuing call, including the two possible children
of a split separately. Record all saved bases with the same
stored-input restriction, recursively. Their trees are proper
subtrees beneath the stored signs or guard.

* A free menu has only unprotected fields. It may have H or T.
* A waiting menu has a particular negative field F^h(x), h > 0,
  optional passive fields or full guards, and zero or more
  contributions. It has no H or T. Restoring x alone must be
  allowed. For each companion V^n F(t) and **every** j with
  h + j ≤ n, restoring x with V^j F(t) must also be allowed.
  A contribution remembers its J, K or S maximum. Its index
  never exceeds that maximum. At a true block the one full
  S payment requires the actual paired continuation of §5.5.
* In a private interval, use the site, its exact saved input and
  the suffix alternatives of §4. In a live interior, keep the
  exact bases of all exposed suffixes and the pairwise comparison
  witnesses specified in §5.3.
* A branch which has no such continuing call is covered by the
  sterile or returning cases of Local.

The restoring conditions have explicit destinations. They are
a stored input alone or with one strictly reduced contribution,
or a signed interior at the indicated individual or paired
entrance. This definition does not assume safety of future
computations. For example a short guard returns to its recorded
input, and a paid S⁻ can enter with at most S₂. To use closure for
an arbitrary history, induct on the number of contractions still
allowed before a proposed hit. With zero allowance there is nothing to check.
With positive allowance inspect the actual root. After its contraction use the invariant on each possible child
with a smaller allowance. If a helper returns, follow its explicit
local formula. This is the induction implemented by `Exclude.rules`
and `Menu.closed`.

**Equal syntax.** Annotate *occurrences* in an unfolded tree.
A split P(u,v) · z has one occurrence of each of u and v and
two copies of z in the result. Copy their annotations accordingly,
retaining the annotations of untouched nodes. Choice of a redex is
by address. Equal trees at different addresses therefore do not
exchange parents or annotations. Erasing annotations commutes with
each split, and every contraction of the erased tree lifts at its
specified address. Selection through a join follows the chosen
child. A coincidence of two descriptions of one value requires
only the description inherited on that branch. For the common
continuation used in Trace one may also work by structure. At a
stored true block the only candidates are the block itself or
the right child of its designated wrapping. These two shapes have
different roots in the field description. Removing k leading
negative constructors is injective. Copying this stored input
therefore copies the very same continuation.

#### 5.1. Ordinary menu steps and first openings

Use induction through menu visits, including the point at which
a new compiler input is saved. A positive's tail in a menu is
one of Jᵢ, Kᵢ or Sᵢ, at an index strictly below the previous
one. Call these the positive contributions. No such contribution
is H,T or protected. Positive exposure, restarts, reflection,
requests and the ordinary additions of tags and full guards
obey the menu assertion. In particular if an H or T already
in a menu launches a compiler there, the input has no protected
field. Its bracket case saves only a tag or a full guard.

For each of the four kinds of unprotected negatives the table
below gives the entire opened side, ignoring the blocked bracket.

| Opened field | New side |
|---|---|
| K₀ | a true block |
| J₀(z) | T(z) |
| C(z) | C⁻(z) |
| S₀ | S⁻ |

The old partner can supply one positive contribution, only a
passive tag or full guard, or nothing. It can instead start h
or L with only that tag or guard added to the new side. In
particular a T partner opening S₀ **can** cause S⁻ to be stored.
The new side in this table never supplies a protected field
and H or T together. If a protected side is saved, its only
companions are the permitted tag or guard.

At a private ordinary write or launch, §4 shows that at first
return we have the old menu and at most one additional field.
This field is either Kᵢ in the stated range, or the suffix of
a run after spending at least a positives. The second word
hypothesis identifies the latter as Sᵢ with i≤c−a=k, including
the case i=0. No protected field, H or T is added. The private
reserve alternatives of §4 lead to the saved z, to T(z) and
possibly Jᵢ, or to an L invocation with just C(z). These are all
permitted. The initial self is a menu with no protected fields.

#### 5.2. Protected descents

Suppose the negative opened in a menu belongs to a protected
field. No H or T is available as partner. After the opening
the new side is accompanied by at most one positive contribution.
The following bounds hold on reaching the displayed end of the
run along this strand.

| Source | Negatives to spend | New side | Possible extra field |
|---|---:|---|---|
| C⁻(z) | d−1 | saved z | a positive contribution |
| true block | k | A | S₀ |
| S⁻ | ℓ−1 | b | Sᵢ with i≤2 |

Indeed until the end of the run the opened side supplies just
the next F. If it survives each opening, its only companion
which can keep contributing loses one V at each step. Ordinary
deletions can reduce the index further. A companion starting
as J or K has at most d+1 positives, fewer than either k or
ℓ−1. An S has at most k, and k−(ℓ−1)=2. This proves the table
on continuing through the indicated run. The C⁻ row returns
to a menu, since the positive contribution cannot supply H,T
or another protected field.

There is also a possible change of strand **during** one of
these descents. After the first opening and before finishing
the run, the only alternatives to the waiting F are from a
single positive contribution and its ordinary tails down to
its own first minus. These are a valid unprotected menu on
their own. If a different negative is opened, the waiting F
cannot keep its origin as partner. It merely reflects on the
opened side. All other partners are from that unprotected list.
So §5.1 applies to the new opening, dropping the pending run.
To see the quantified condition directly, after paying once
from V^n F(t) against F^h(x), the bounds are n−1 and h−1.
Every j with (h−1)+j ≤ n−1 already satisfied h+j ≤ n. Ordinary
exposure retaining the longer copy adds a shorter copy whose
condition follows by inclusion. The waiting negative is never
a positive contributor. If a different negative wins, the
waiting field is lost and the partner can add only a shorter
contribution, or nothing. In particular a newly opened K₀ can
now be joined by at most Sₖ₋₁. If a guard has been restored, its
new contribution is also strictly shorter than its original
maximum. A bracket restart on a positive likewise keeps just a menu
field. This handles abandoned descents without assuming that
a single origin is voluntarily followed to completion.

#### 5.3. Live interiors

The last two rows of §5.2 enter the actual body interiors. At
entry no J, K, H, T or guard is left. Every active sign comes
from one of the indicated suffixes, with the passive terminal
B allowed if already reached. Until a nonterminal base is
reached the entire computation consists of the V,F rows and
passive operations of §2. In particular there is no compiler
on an arbitrary interior suffix. A terminal exit can supply
B, but not a menu instruction. The other reading, if any, may
continue.

At the first nonterminal base reached in this interval, the
exiting strand has traversed at least its final a negatives.
The entry suffixes A and b contain them by hypothesis, as do
the nonterminal S companions. Trace the actual exiting copy
as in §4. Its final a openings must have a single positive run
as partner throughout if there is any extra signed contribution
on exit. No positive run can cross a body end. Every contributing
run therefore leaves a suffix Sᵢ with i≤k by the second word
hypothesis. Here is the pairwise invariant used in this argument. Give
each sign a cursor consisting of its remaining word and its
particular base. For every ordered pair of live cursors keep
either a comparison from two incoming cursors, or a comparison
from one and the same suffix of an incoming cursor. The empty
comparison handles a cursor paired with itself. For an ordinary
exposure of a positive, old pairs persist, and each pair involving
the new tail and an old cursor extends its old witness by deleting
one positive. On a positive restart there is just the one tail.
At a negative opening, the two surviving tails extend the old
pair by one opposite pair. A lone surviving tail has its
one-cursor witness. A terminal exit contributes a passive B,
which adds no cursor. A nonterminal exit alone restores the
stored menu. For an exit beside a live tail the final-run
calculation uses the witness for precisely those two positions.
This lists every update of the cursor set, including switch and
restart. It does not require that all pairs use one global
comparison.

The opened base is an earlier saved menu. Restoring
it with this one contribution respects the menu theorem. This
completes the simultaneous induction.

#### 5.4. Consequences and limits

Every saved input offering a true block has that **one**
unguarded block with only passive fields and full guards.
Even after recovery from a contaminated older menu, storing a
second partial guard or a second S⁻ beside such a block is
impossible. To reach an A start from a saved input by following
the exposed body paths takes its k preceding negatives. A b
start after the long positive run requires at least ℓ−1 negatives.
In particular the only one-minus discount for that latter
access is the explicitly allowed S⁻. A full run V^c or its
suffix V^(c−1) within a body cannot be active in a menu. In a
live interior there is no J or K. Consequently neither of these
two run positions can meet the spare K₀ of an ordinary write
in these phases. A genuine block's last F leading to a saved
input remains possible.

Several Sᵢ can coexist. An Sₖ can pay the negatives of another
S₀, or even of a stored S⁻. One must account for the possible
b entrance with an S₂ companion in a verifier. The theorem does
not exclude that entrance by a freshness assumption.

#### 5.5. Origin of a simultaneous true block and Sₖ

**Why this is necessary.** Take a true block whose first header
bears the mark, and independently take the last k positives of
the last grant of a terminal packet. With P for a positive, N for
a negative and M for the mark, these two starts give

    N^k P^ℓ N P M ...
    P^k N^ℓ P N N

Every column through M is opposite. This is a successful reading
even if the choices have nothing to do with one another. An
argument that permits any two well-formed fields to be paired
would therefore be false. The question is how the two fields can
be active **together on one continuing branch**.

**Invariant at a true block.** Use the single menu invariant of
§5 with the following explicit record for its waiting case.
Distinguish copies as in §5, even if their S trees agree. A true
block starts at F^k(A). Along a continuing descent write h for
the number of these k negatives still pending. Compare the
waiting field separately to **each** available companion whose
origin is Sₙ = V^n F^ℓ(b), including its saved base. Then

1. n ≤ h.
2. If n = h, keep the exit that placed that companion with this
   block. The exit opened the last negative of a nonterminal
   body over a particular stored input z. This block is the
   protected field of z. The record contains the two actual
   cursors at the exit and their comparison from §4 or §5.3.
   Its payer consumed the first a positives of one maximal run
   of length c. Along the chosen copies it then paid exactly
   k − h of the leading negatives of this block from the next
   k − h positives of that same run.

Here h = 0 refers to the instant of entry into the interior,
before any further sign operation. This record is local to one
pair. No assertion is made that different pairs have taken the
same route. A true block alone may enter A without such a record.
For a J or K companion the initial index is at most d+1 < k.
Until that pair is lost the same update below keeps its index
strictly less than h.

**Creation and transport of the record.** At the start the
terminal block is still under K₁. Consider the following complete
list of ways an intact Sₖ can survive, move, or first meet the
waiting block. The cases are the request and ordinary columns
of §2, followed by the possible ends of a private or live interval.

| Operation | Effect on the proposed pair |
|---|---|
| Copy, selection through a join or wrapping, reflection, passive request | A retained occurrence keeps its record. Selecting only a proper part can drop the companion or the block. No field from a different child is added. |
| Ordinary positive with the old mixture retained | Old occurrences keep their records, even when one is Sₖ. The added occurrence is the **tail** of the selected positive. From Sₙ it is Sₙ₋₁. It cannot be an intact new Sₖ. |
| Positive on a bracket | Only its tail is active. It carries no old block alongside it. An isolated spare returning to an earlier input is covered by the stored-input case below. |
| H or T acting in an ordinary free menu | A passive field or a full guard can be added, and the input can be saved, with all the old Sₖ fields intact. A free menu has no protected block. On a bracket the new input contains just the passive field or guard. H and T are unavailable in a waiting menu. |
| Unprotected negative opened, including a switch from a pending descent | The active side is the corresponding entry of §5.1. The old mixture is sealed under the bracket. Only a single selected partner can add a tail. A positive has spent one sign. A negative reflects the opened side. A passive partner supplies no old active field. H or T, if available, can save that side with only a passive field or guard. |
| Descent of C⁻ | Restores its own stored input, alone or with one contribution that has paid at least d−1 ≥ 1 positives. An intact Sₖ already *inside* that input may reappear. A new contribution cannot be Sₖ. |
| Descent of S⁻ | Enters b alone or with at most S₂. Any later return from that interior has to pass the separate exit test below. |
| Stored input restored, including a spare at the base | If it contains an Sₖ, it is free and contains no protected block. If it contains a protected block, it contains no S field. Nested inputs obey this same disjunction separately. An added short contribution may coexist with a block but cannot give equality at h = k. |
| Reserve writer and its spares | §4 gives the original input, a solitary guard descent, a T request, or T with at most J_d. None combines a recovered Sₖ with a new block. |
| Ordinary writer, launch or live interior returning to a nonterminal base | At most one extra contribution survives. Private padding yields at most Kᵢ with i ≤ d+1. A body run yields Sₙ with n ≤ k. The only new equality at h = k is the case proved below. |
| Terminal exit | Its own side contributes only B. A terminal grant may be the **payer** at a different body's nonterminal exit. That case keeps the terminal cursor and the other body's actual base. |

In the unprotected opening row there is a particularly dangerous
case. K₀ is F(Y(z′)), with Y(z′) = F^k(A). On the request for
that F the old mixture y acts on P(Y(z′),[y]). There is no
active copy of y in the new argument. Selecting Sₖ as the old
function means using V(Sₖ₋₁) on this very argument. The
ordinary V formula exposes Sₖ₋₁ alongside it. In either
continuing child the old argument had no other accessible
Sₖ. A copy of y serving as a function can select another
partner, but that selection again pays the same one sign to
contribute its tail. A bracketed copy cannot be reopened by a
returning sibling, by Local §2. Thus the **extra** minus of K₀
is outside the k minuses of Y. At h = k the surviving companion
has index at most k−1. The block may proceed alone.

For the remaining nonterminal exit case write p for the payer's
base and z for the base just restored. In a private writer or
launch both are the site's stored argument. In a live interior
they can differ. The cursor comparison in §5.3 is required for
these particular occurrences. By §4 the payer has at least a
consecutive positives immediately before its current suffix.
If k remain, the maximal run has length at least a+k and at
most c = a+k. Its left endpoint is therefore exactly the start
of those a payments. There was no deletion on the paying path
in this run. Restoring z either gives no block, or gives its
unique protected block with no S companion in z itself. In the
latter case attach the record just described. In particular
the proof never searches a free menu for a suitable block.

**Preservation during the descent.** Opening the waiting
negative removes all the old active fields from the argument.
To preserve the proposed pair one must select that positive
companion as partner. This sends (h,n) to (h−1,n−1). Equality
is preserved exactly when it held before, and the new opposite
pair is appended to its witness. Ordinary positive exposure
which retains the old copy leaves its record alone and gives
the new one a strict inequality. A restart drops the waiting
field. Opening a different negative abandons the descent and
uses the unprotected opening row above. With no positive partner
the waiting side can continue alone. These are all updates of
a surviving pair. They also show why positives from different
copies cannot be pooled to make the final payment.

Consequently at h = 0 a surviving second cursor must be S₀
and must have the full record. Its k payments follow the
preceding a without a gap on that path. Neither a true block
nor an Sₖ needs to be unique in the whole term. The claim
concerns the two occurrences that reach this entrance.

**Formal version.** The proof of exclusion stores the consequence
of the record needed at the next entrance. In [Menu](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/Menu.lean)
the `Wait.pay` condition for this companion requires the destination
for every j with h+j ≤ n. At equality only j = 0 is possible.
For a short contribution there is no such j. In
[MenuSteps](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/MenuSteps.lean), `Coin.after_partner`,
`Token.short`, `freeCan` and `waitCan` enforce the loss at K₀,
including after a switch. `Wait.advance` and `Wait.rules` preserve
the obligation. [FullPayment](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/FullPayment.lean)
formalizes the artificial success, its exact price and the
three sources of an exit. The actual destination required
at equality is proved in [Trace §3](#appendix-g).

#### 5.6. The address of the true successor

For any invocation by origin of the data compiler L whose
actual input x offers a true block Y, the input has the
**literal** shape

    x = P(C(z),P(Y,[w])).

Here Y includes its continuation, and may be the terminal
block. Indeed L is invoked by T(z). A bracket action gives
only a wrapped C(z). An ordinary action by a T in a mixture
cannot see a true block there, by the protected-field
assertion. Thus T must be an opening partner. The only
opening with a true block on its new side where T can be
such a partner is the K₀ row of §5.1. An opening returning
a saved base through C⁻ has no T available, nor does a
private or interior final opening. The K₀ opening gives
the requesting w on P(Y,[w]). Descents through w to T(z)
do not change the argument. Its first M branch supplies
exactly L on the displayed x.

Use left and right directions in the raw binary application
tree. From x the path **right, left, right** leads to Y.
In any V, Vₘ or F sign the path **right, right** leads to the
next parameter. These paths are independent of the sizes
and contents of z and w. They apply at every saved entry along
the successful packet list because each ordinary packet and
the launch were produced by L. In particular the raw marked
call need not record any generation history to give access to
the subsequent sign string. The interpretation of those signs
as a tape or other output separately uses the chosen verifier.

### 6. Literal checks

Run `python -B supply.py` and `python -B double.py` in this
directory. They use the binary S operations of
[literal.py](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/paired/literal.py) and need no additional modules.
Each contraction checks
its own normal operands. Syntax sharing is immutable and affects
no unselected occurrence. The containing reduct is rebuilt.

The first program checks reserve production, delivery, arbitrary
packet writes and launch. With short test words it makes 64
writes and launches after 66,034 contractions. With k=8 and a
body containing the full 24-positive run and 16-negative tail,
eight writes and launch take 20,406 contractions. An additional
test deliberately uses a short terminal outside §5 and obtains
an actual marked terminal call in 795 contractions.

The second program goes through two visits to the **same
marked block**. This is a constructive route test only. Its
artificial words violate §5 hypothesis 2. In Yₑ the final V of A
meets the initial V^c of Q. The same adjacency occurs in I after
V^ℓ F V. The resulting run has length c + 1, namely 22, 25, 49 and
97 at the four tested values of k. No all-branches conclusion is
drawn from this example. The words are

    A = F^k V^ℓ F V       Q = V^c F^ℓ V F       E = F^a
    Y = A Vₘ E           Yₑ = A Q F
    I = E V^ℓ F V Q Q E.

Use as many launch positives as there are negatives in I up
to the second Q. The program grows two reserves, delivers Yₑ,
writes Y and launches. It reaches the first active return of
the launch base with Sₖ from the first Q, then meets the
marked Y, skipping that mark on this visit. The second Q
supplies the comparison with Yₑ. The terminal Q brings back
the original Y from the very same launch base. The program
checks the identity of that Y and its Vₘ, then the literal
call Vₘ(t) on P(B,[w]). For k=7,8,16,32 these paths take
5,769, 6,583, 13,095 and 26,119 contractions.

The variant with a separator uses the short test lock
Z=V F F V. In I replace the second Q by Q bar(Z) F^r Q,
where the bar exchanges V and F. In Yₑ insert
Z V^r F^c V^ℓ F V after A. The launch padding now pays to
the last Q. During the terminal comparison the two interior
grants are used, the separator and its complement align, and
the internal F^c is paid in full. The same block is recovered
with its actual marked partner. At k=7,16,32 these paths
take 7,619, 17,096 and 33,944 contractions. The tests check
the physical mechanism. The all-branches results rely on
§§4–5.

<a id="appendix-d"></a>

## Appendix D. A raw two-hole observation for a dynamically written packet

This lemma concerns the exact seed of [Supply](#appendix-c) with the marked positive described here. It also applies if the prescribed sites have many copies of the marked positive. The packet layout will use it only at one logical position.

### 1. A tag for an opening partner

Write T₀=S, Tᵢ₊₁=[Tᵢ]=S Tᵢ and P(u,v)=S u v. Use the G, O, B, H and T(z) of Supply. In particular B=P(O,T₉) occurs at the bottom of the unique initial terminal word. Put

    A=P(O,T₁₀)       Vₐ(t)=P([A],[t]).

At a marked positive write Vₐ instead of V, so the corresponding entry of the compiler list is [A] instead of [O]. Both are closed normal list entries. The operational rows for V are unchanged up to a passive tag. Indeed A on any argument supplies O on that argument and a normal tower application, trapped beside the failed O call. This also applies to a bracket argument. All these positive letters still have a sealed parameter.

Use the raw pattern

    P([A],[*]) · P(B,[*]).

Here the dot is one more binary application. Both stars are independent holes of completely unrestricted shape. They need not match equal terms or even normal forms. Everything else expands literally into the binary symbol of application and the leaf S.

**Lemma.** A match in any finite individual innermost history requires an opening of the terminal F(B) with an actual marked positive as the partner. Conversely such an opening reaches a matching enabled redex, hence a match on every fair history of the original seed, including parallel ticks.

### 2. The right side fixes the source of the match

Write X for the initial argument in G · X and put m = leaves(X).
For the right-side argument we need just three facts about the seed.

1. G and X are normal and m is strictly larger than leaves([B]).
2. Every occurrence of l · [B] has l = [G].
3. No occurrence of [B] · [w] is present.

**Syntax proof.** The normal-value constructors are S, a bracket
on a value and P on two values. Each list entry is normal and
each Push, join, sign or wrapping made from such values is normal.
The terminal ends in F(B) = [G] · [B]. This occurrence of [B] is
strictly inside X, proving the size inequality.

For the other two facts use the following simultaneous test at
each constructor. Record whether the entire result equals B or
[B], whether every right child [B] has left sibling [G], and
whether [B] is ever a left child. At an application inherit the
two child tests and check the new edge on each side. A bracket
equals [B] only on B. A pair equals B only when its fields are
O and T₉. Towers consist solely of nested brackets. G and O
pass the tests by substitution. The passive tag has tower 8
and all prescribed event towers have indices other than 9.
Tower indices are distinguished by their leaf counts. The
terminal F(B) passes the parent test by the displayed formula
and is itself neither B nor [B]. Starting with this one
exceptional constructor, all enclosing negatives and positives
have their usual first fields and a bracketed tail. Neither
can equal B, and the tail is never B. In the compiler the
entries G and brackets of actions pass the tests. In making
the next M or E the bracketed functions and the S field of E
cannot form O,T₉ as the two fields. A single Push has this E
form. A nonsingleton menu joins sealed sites or submenus, so
its right field is not a tower. The H and terminal choices
are M forms. The two outer joins have a pair on the right,
and the seed application has a pair on the left. Thus no
other constructor makes the exceptional child, and it is
never a left child initially. These inductions are
`Supply.initial_syntax` and `Supply.initial_size`.

**Invariant under individual contractions.** At every depth
a nonnormal application has a left child different from S
and a right child with at least m leaves. This holds initially.
At an innermost split P(a,b) · z the argument z is normal and
has at least m leaves. The new calls a · z and b · z satisfy
the invariant. If either function is S its child call is
already normal. The outer application has a nonleaf left child
and the right child b · z contains z. At an untouched ancestor
a changed left child cannot become S, and a changed right child
cannot shrink in leaves. A previously normal ancestor cannot
contain a contraction. This proves the invariant at every step.
It implies that **every bracket has normal contents**, including
one inside a partially reduced term.

Fact 2 persists. The right children in a newly split application
are z or b · z, both too large to be [B]. A changed right child
at an older application contains the result of a contraction
and is likewise too large. If the old right child is [B],
its sibling [G] is normal and cannot change.

Consider the first new occurrence of [B] · [w]. Neither bracket
can be created by changing a subtree into a bracket. A root split
has an application as its left child, a change on the left
cannot produce S, and a change inside a bracket is impossible.
At a fresh split the outer node has left child a · z too large
to be [B]. The child a · z would require a = [B], but then
S · a in the old function contradicts fact 2. The child b · z
requires b = [B] and z = [w]. Fact 2 applied to [a] · b forces
a = G. The parent redex is exactly F(B) · [w]. Old occurrences
copied into new subtrees trace back one step. This proves the
birth assertion without enumerating reduction orders.

### 3. No transient left side can counterfeit the tag

At any raw match the two holes occur inside brackets. By §2
their contents are normal. The fixed fields A and B are normal
as well. Consequently the matched application is already an
enabled innermost redex. This argument works even if the parent
or a sibling is still reducing. It does not require a size
bound on either hole or a separate argument that [[A]] cannot
be rebuilt. See `G3.enabled_of_raw`.

For completeness, apply the call invariant in Local §2 to the
enabled occurrence. In every ordinary call check the function
at the root *before* taking its split. A request bracket is
never the required pair argument. A join has a sealed field
where a bracket would be needed. D has a leaf there. In either
one-sided wrapping the sealed field again prevents a match.
G and F have different first fields. O and Push have the S
field of E, and passive towers cannot be the required pair.
A passive tag has its own two fixed fields O and a tower,
with O different from [A]. For an M call the first parameter
must be exactly A. Neither the builder h nor the data menu L
equals A. A single site has right field S and a nonsingleton
menu has a sealed right field, whereas A has right field T₁₀.
An ordinary positive uses O and a differently marked positive
uses a different tower. In the two helper splits the intermediate
functions and arguments are the explicit bracket applications
of Local. Their helper actions are the remaining compiler,
G or a passive field, and the auxiliary M receives a bracket.
In the F(B) bracket case the initial left partner is G · [w],
which is not normal. Its return is P(g,P(w,g)) for g=P(S,[w]),
whose right field is a pair. Further selection is through w
on P(B,[w]). The failed-branch and returning-helper rules
of Local exclude a new parent call from an unused sibling.

The only surviving function is therefore the marked sign.
In the represented argument P(B,[w]) the exposed left field
is the terminal base. The right-side birth proof and the
request rule identify the actual negative opening. The
complete case check for a represented argument is
`Exclude.noPos` and `Exclude.rules`. This step distinguishes
an arbitrary raw pattern from the particular route used to
construct one.

Conversely the G calculation and descents through the
requesting mixture give the marked sign on that argument.
Enabled innermost redexes have incomparable addresses. Their
proper subterms are normal, so contracting a different enabled
redex leaves the first enabled at the same address. Commute
the finitely many intervening disjoint steps past it. Induction
on the length of a successful route, using fairness for each
successive step, gives the hit on every fair history. Here
fairness means that every enabled occurrence is contracted
after finitely many further steps. Parallel ticks contract
all current enabled occurrences and can be serialized in any
order. Each enabled observation persists until its own step,
so the tick sequence encounters the same observation.

<a id="appendix-e"></a>

## Appendix E. Three finite locks and the readings through a token

Write P and N for a positive and a negative sign, printed as + and − in the check. A step of a reading consumes opposite signs on the two paths, or a single P on either path. A cut specifies the number of signs already read on each path. A bar interchanges P and N letter by letter.

This note gives the lock construction, the finite certificate, the slot test and the precise boundary at the end of a token. No assumption about which path first arrives at a lock is needed.

### 1. The words

Use the following rule with seeds 1, 2 and 3 for J, H and Z respectively.

1. Set x to the seed and begin the word with PN.
2. Repeat 2,998 times. Replace x by (1,664,525x + 1,013,904,223) modulo 2³². Append PN if x ≥ 2³¹ and NP otherwise.
3. Append NP.

Every word in J, H, Z and their complements has length 6,000 and weight zero when P weighs 1 and N weighs −1. Its prefix weights are between −1 and 1 since each two-letter piece has weight zero. Every contiguous fragment therefore has absolute weight at most two. A constant run has length at most two. J, H and Z begin and end in P, and their complements begin and end in N.

**Finite certificate.** The 128-letter substrings at all offsets 0 through 5,872 in these six words are pairwise distinct. None has period two, including the constant case. The following exhaustive finite calculation proves the assertion. It is implemented in [locks.py](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/crossing/locks.py).

    seen = empty set
    for w in (J, H, Z, bar(J), bar(H), bar(Z)):
        for i from 0 through 5872 inclusive:
            u = the 128 letters of w starting at i
            check u[0:126] differs from u[2:128]
            check u is absent from seen
            add u to seen
    check the size of seen is 35238

The check uses the complete strings for equality. The end indices in the two slices are exclusive. In particular 128 consecutive opposite pairs wholly within two locks force the locks to be complements and the offsets to agree. Indeed complementing the second substring gives two equal substrings from the list.

### 2. Entering the locks

For a fixed m≥1, the two bodies are

    A     J       s₁ H       … sₘ H
    B     bar(J)  t₁ bar(H)  … tₘ bar(H).

Each slot sᵢ or tᵢ is a single sign. The two preludes immediately before these bodies are

    A     P^L N P      with an optional additional P called the mark
    B     N^L P N.

There are two other cases. An intermediate lock Z can replace the A body, with the ordinary unmarked A prelude. Similarly bar(Z) can replace the B body. A terminal dummy has precisely one last N after the B prelude and no lock. Here L≥1. At this position an endpoint of the A reading is allowed only by consuming the mark. The B reading can end only by consuming that terminal N. Such an endpoint must be the last joint pair with the endpoint on the other path. An ordinary reading through the bodies or intermediate locks has no other stopping position in these signs.

Suppose the two paths start simultaneously at the beginning of these preludes and can continue through the bodies or to the prescribed endpoints. Each of the first L minuses of B requires a positive from the initial A run. Deleting even one of those A positives would leave two minuses facing each other before the B run ended. Thus these runs pair exactly.

On any interval of cuts, the number of single deletions equals the sum of the weights of the two consumed fragments. The absolute difference of advances on that interval is at most this number. These identities follow by summing the contribution of each step.

From the cut after the initial runs, stop when the first of the two first locks finishes. Each consumed path fragment consists of at most three exceptional prelude signs and a lock prefix. At every intermediate cut the sum of the two weights is at most 3+3+2+2=10. Thus at most ten singles have occurred. This bound also works if one side has only the short ending. In that case a whole lock on the other side is impossible because the advances would differ by more than ten. Hence either both first locks are traversed or the mark and terminal dummy end together. The latter choice is possible by matching NP followed by the mark against PN followed by the terminal N.

For the side completing a first lock consider its letters with zero-based indices 300 through 5,699. Throughout this interval the other side is inside its first lock. Indeed the advances from the cut differ by at most ten and the numbers of exceptional signs differ by at most three. Even omitting ten singles on the completing side, at least 5,390 of these letters have partners. Singles on either side divide these pairs into at most eleven consecutive stretches, so some stretch has at least 128 pairs. Section 1 gives a cut in the interiors of the two locks at equal offsets. The cut can be taken with at least 128 letters on either side of it inside each lock. In particular the only possible lock combinations are J opposite bar(J) and Z opposite bar(Z). A real first lock against an intermediate lock is impossible in either direction.

### 3. The slots

Start from one such interior cut. Until the next lock first finishes, each path has at most one old lock suffix, one slot and one new lock prefix. Each fragment weighs at most 2+1+2=5. Thus at every cut before the first completion there are again at most ten singles in total. The old suffix lengths coincide, and the slots have equal length. The central interval argument of §2 gives another equal-offset interior cut in the new locks.

Between these two equal-offset cuts the old suffixes cancel in weight, as do the new prefixes. The combined weight is exactly the sum of the two slot weights. This cannot be negative. In particular two N slots are impossible. Iterate for all slots, including the last, obtaining an equal-offset cut in the last H and bar(H).

Conversely if no two corresponding slots are N, pair the complementary locks in order. At an opposite pair of slots pair them, and at two P slots delete both singly. The two-letter prelude endings NP and PN pair as written, with the extra mark deleted if that body is being read through. This proves precisely the required slot test.

### 4. Leaving the last or intermediate locks

Suppose the signs immediately after the last H and bar(H) are respectively

    A     N^r
    B     P^r N^q  …

where r≥3 and q≥3. Only these lower bounds are needed. In particular one may use either a full terminal negative run on the B side or the initial negative run of an extra-cell extension. Both readers must pass this boundary to continue toward any later endpoints.

The same claim applies to the intermediate locks with roles exchanged, namely N^r following bar(Z) and P^r N^q following Z.

**Boundary lemma.** The two length-r runs must be paired in full. In particular there is a simultaneous cut just after both runs.

Start at the equal-offset cut in the final locks given by §3, or in the intermediate locks given by §2. The remaining lock suffixes have equal lengths and combined weight zero. If one lock ends first and a nonempty suffix u of the other lock is still unread, the number of singles up to this cut is precisely −weight(u). It is at least |u| by the difference of advances. Thus every letter of u is N, and |u|≤2 by §1.

If the lock preceding N^r ended first, the next two signs would both be N. If the lock preceding P^r ended first, the opposite path still has |u| minuses followed immediately by r further minuses. Only r positives are available before the next minus. Again continuation is impossible. Consequently the two locks end together. The r consecutive negatives must now be paid by all r positives, since the next sign after those positives is N. This proves the lemma. In fact the argument uses only q≥1.

In particular, an N^r P^c N^L P N bar(Z) passage opposite P^r N^c P^L N P Z can be continued only by matching all r signs and then all c signs. The latter step is forced because P^c is followed by N. The preludes then align, the intermediate locks align and their outgoing runs align. The same calculation holds if the N^c run is split across a boundary into N^a and N^k with a+k=c, provided that continuation has been chosen. Ruling out different continuations at a boundary is a separate entry test.

### 5. Reproduction

Run the following from the directory containing this note.

    python -B locks.py

The three ASCII words on the alphabet + and - have the following SHA-256 values, useful for comparing implementations.

    J  a24211d6d397f8cd44baa6623416f701aefef3de9f7a385e65ad6456197eaffe
    H  83f9c4cefc57b22a7fed301b38a98a04467ef7ef3ca30c88be59e6df5629cd4c
    Z  2aa4ca8934b9ab65ad2e0acc4214835d2591ece39b95a63ad8ca7f4f4a14d1b2

The certificate checks 35,238 distinct factors. A separate check explores 349,313 states in twenty-two finite reading calculations. It uses the three allowed one-step moves without imposing a bound on the lag of the readings. It checks both first-lock preludes with all four combinations of first and intermediate locks, all four slot pairs after both possible old lock types starting at every equal offset, and three outgoing run examples in each of the two orientations. The proofs in §§2–4 give the general results independently of these extra examples.

<a id="appendix-f"></a>

## Appendix F. A verifier with protected packet boundaries

This is the two-reading part of the guarded supply construction. It proves soundness and completeness for the **reading interface below**, and gives two exclusions for other starts. Transferring the interface to every branch of the pure S seed is a separate step.

### 1. Sign interface

Use the sign constructors of [Supply](#appendix-c) and the detector of [Marker](#appendix-d). Here B as a token name below is distinct from the terminal S value, which we denote by B₀. Write P and N for the positive and negative signs V and F. Powers of a sign are written P^u or N^u. Each move consumes opposite signs together, or one positive on either side alone. The two stopping signs are the marked positive Vₐ and the last negative over B₀. The construction for a yes instance uses them as the last pair.

The reader sees a fixed launch I followed by an entry X. A packet Y begins with a token of role A and has one or two further tokens of role B. A nonterminal packet ends in N^a followed by another entry. A fixed terminal packet ends with the sole final negative over B₀. The actual hierarchy may be finite with sharing. At each entry X permit the following alternatives on each visit, independently.

1. At most one intended whole packet including its particular continuation X′ if nonterminal.
2. Any number of suffixes Sᵢ, 0≤i≤k. Such a suffix begins at the last i signs of an internal B positive grant, hence starts P^i N^L P N followed by a full B body, a separator lock, or one further N at the terminal. Also allow S⁻ beginning with N^(L−1) P N at the same position.
3. Words of the following forms, where each indicated X′ can be any allowed entry and Y′ any whole packet.

           P^u N Y′                     0 ≤ u ≤ d+1
           P^v N P N^d X′              0 ≤ v ≤ d
           P N^d X′
           N^j X′                       j ≥ d−1

Only the bound and initial behavior of the alternatives in items 2 and 3 will be used at a legitimate crossing. The first lock in a B body has no long positive run. The separate result in §7 about a comparison **starting with** a suffix requires that the suffix come from a packet whose own continuation is this very X. A start already inside a grant of a terminal dummy is excluded from that result.

We study finite readings ending with the two stopping signs paired. The launch case starts the two paths in copies of the same launch over the same X. They may have different amounts of its leading padding left. Section 8 treats a common position farther inside the launch. A start involving a second independent launch, or a common start elsewhere in the writer, needs its own analysis.

### 2. Tape and the two roles

Use a deterministic one-sided tape machine with stationary halting loops, a finite specified initial prefix and an undecidable halting problem. Allow a stationary delay before every move if desired. A row consists of a header and tape cells. Start with an even number w of tokens, at least twelve and sufficiently many for the input and six blank spare cells. Each successive row has **one more token**. A head moving at most one step per time unit stays strictly inside the right edge. Impose at least three unoccupied blank rightmost cells, including their blank predictions. Odd-numbered rows are Q and even-numbered rows D. The role strings are

    Q    (AB)^n
    D    B(AB)^n.

A finite automaton checks the tokens of a row. A cell label includes its scanned symbol with any head annotation, the predicted symbol with its new head annotation computed from the triple of neighboring old symbols, and a position class first, interior, penultimate or last. Give each transition the guessed triple. Retaining the last two entries of this triple until the next transition checks every overlap. Use the left-end convention of the machine and a blank outside the right edge. Reject any attempt to move out of the represented interval. The control checks one head, the initial or halting requirements when applicable, the minimum length and the blank right margin, together with role alternation, row kind and phase modulo four. After a penultimate cell the only possible next transition is the last blank. Make the final row's penultimate and last transitions fixed blanks. This is possible by checking the head, termination, minimum length and other requirements before entering that forced suffix, using the available margin. The header has a fixed outgoing state for each row kind and phase. The initial prefix is supplied literally. The final row is a Q of phase one modulo four at height at least five. Use kinds initial, second, interior, penultimate row and final. A halting history can be padded accordingly.

The vertical tests are the following.

* The two roles are opposite. Row phases are consecutive modulo four and specify a unique direction. Kinds can follow one another in that direction in the list initial, second, one or more interior rows, penultimate row, final. In particular final is permitted **only as the later row**. A special initial header can check only against the special second header.
* Headers check with headers. On every cell pair the old prediction agrees with the new scanned cell. Position classes in earlier-to-later order are first to first, interior to interior, penultimate to interior and last to penultimate. In particular if either token is last it has role B, the opposite token has role A and is the later penultimate, and the following B on the later row is the fixed blank last cell.
* Include the horizontal join tests of §3.

There is never a legitimate comparison between the A of a packet and its immediately following B. They are in the same row phase. The possible additional B in a packet is a header, while the A in such a packet is a penultimate cell.

### 3. Horizontal verification without a field across the cut

Each token is a transition with its incoming and outgoing horizontal states. A header does not have an incoming within-row state and a last cell does not have an outgoing one. Whole packets are chosen from the following possibilities.

* An ordinary consecutive pair A,B of one row, internally legal, with B nonlast. This includes a Q header paired with its first cell.
* The final A,B of a D row, internally legal.
* The final A,B of a nonterminal Q row, internally legal, and the header B of a legal next D row. This header has phase exactly one more than that Q row modulo four, and a legal next kind. Thus each such physical Q-to-D passage goes forward.
* The unique terminal pair A,B of the final Q row.

Require the final kind to end only in the terminal packet. A D header occurs only as the extra header in the third case. Initial and second headers occur only in the fixed launch. Distinguish the within-row states by role, phase and kind. In particular an A entered by an ordinary horizontal join is never a header.

**Palette hypothesis.** Every whole packet in §1, including a Y′ under an extra minus, must come from this palette with exactly the marks, preludes and tails of §4. The initial and second headers are reserved for their stated literal positions. The extra choices at X in §1 do not enlarge the palette of whole packets. This restriction is an input to soundness. For example, on a genuine history one could insert an extra marked P before J of an intermediate Q header and delete it on each visit. One could also exchange tail₁ followed by A₁ for tail₂ followed by A₂ at an ordinary join, or conversely, keeping all body labels fixed. The two constructions in §5 would still pass that join. They force the two forms to agree across a cut. The palette ties the forms to the labels and determines which headers carry a mark.

The only unchecked within-row joins in this packaging are from B to A. Every such join is opposite an A-to-B pair **inside one packet**. The physical boundary of §§4–5 enforces equality of a bit on the B leaving this join and on the A entering it. Use color 1 for phases 1 and 2 modulo four and color 2 for phases 3 and 0. Two possible neighboring phases of a given phase always have different colors.

Supply the A,B pair inside one packet with two common guesses, one for each of the two possible colors of the opposite row. Each guess is a horizontal state of the opposite row or the exceptional value end. Use just the guess corresponding to the partner's color in any one comparison. The A in this packet requires the opposite B's outgoing state to be the guess, or end if that B is last. The immediately following B in the packet, when compared, requires the incoming state of the opposite A to be the guess selected by that A's color. A non-header A must have a real incoming state. The B serving as the extra D header is not the second token of such an A,B pair. It needs no guess and can compare only with a Q header. The second B of an A,B pair must compare with a non-header A. The guesses are attached to the transition labels for purposes of the vertical test.

Consequently, after an aligned A against a nonlast B, the next comparison of the B inside the packet against the next A in the opposite word enforces that whole horizontal join. Indeed the two vertical checks must use the **same** guess by physical color equality, before assuming any phase agreement across the join. The checked states on its two sides therefore agree, including their phase. If the first B is last, the associated A is penultimate and its B is the extra blank, with no second comparison on this visit. Its guess for this direction is end. Its guess for the other direction is chosen independently. The terminal pair is needed only as the last pair of a later row, so the unused guess there may be set arbitrarily. The initial row's guesses for the second row are computable from its one deterministic successor. All the required guesses on genuine histories are therefore available.

### 4. Exact sign layout

Take the three locks J,H,Z and their complements from [Locks](#appendix-e). Each has length 6,000 and weight zero, with all fragment weights of absolute value at most two. The uncomplemented locks begin and end with P. Pairing 128 consecutive signs between locks forces complementary locks at equal offsets. Each token has a fixed-length body

    A    J  s₁ H  …  sₘ H
    B    bar(J)  s₁ bar(H)  …  sₘ bar(H).

The first slot is N on A except at the final Q header, where it is P. It is P on B. For each A label include a slot N on that A label alone among A labels and N on precisely its forbidden partners among B labels. All unspecified signs are P. This realizes the whole finite vertical test. Optionally add equal numbers of slots to all bodies, each P except for N at B headers. In particular one can make the number of negatives in every B header exceed the maximum in a B last body by more than forty. These supplemental slots impose no new restriction. Take b to be the common body length and fix

    q = 20,   m₀ = 2q+3+3000 + maximum number of negatives in a B last body,
    k ≥ 100(b+100),   L=k−1,   r=k−2,   d=k−5,   a=2k,   c=3k.

The number m₀ is a length, unrelated to the slot count m. Define

    A₁      N^k P^L N P Z P^r N^c P^L N P body_A
    A₂      N^k P^L N P [mark if applicable] body_A
    B       N^r P^c N^L P N bar(Z) N^r P^c N^L P N body_B
    Bhead   N^r P^c N^L P N body_B
    U       P^r N^q P^L N P Z P^r N^q P^L N P^m₀
    tail₁   P^r N^a
    tail₂   P^r N^c P^L N P Z P^r N^a.

Use the row color of the relevant token for A and for tail. There are two exceptions at changes of row. A Q header always takes the plain A₂ form. The tail after a D last always takes the plain tail₁ form. The special Bhead is only the extra D header inside a Q-end packet. Its outgoing tail has the color of the new D row. The B within an A,B pair always has the two grants shown, even if it is a last cell.

The mark is one extra P, written as Vₐ, immediately before J of a final Q header. It is the only use of Vₐ. In particular the unmarked N P in the A prelude is present even at that header. The four packet forms of §3 are exactly

    ordinary          A B tail
    D end             A B U N tail₁
    Q end             A B U P Bhead tail
    terminal          A B U P N^r P^c N^L P N N.

The final N of the terminal has B₀ as its continuation. The initial literal prefix, through the first D header and its tail, is

    I = P^p N^a  [the complete initial Q packets, including the first D header and its tail].

Here p counts all minuses after the padding up to, but excluding, the P^c grant of that first D header. This includes the initial N^a and the header's N^r. The D header has not yet read its body at that grant. The remainder after the tail is the first variable entry. The marked Q header can be in an ordinary packet, and must be checked in full on one visit as shown below.

Every grant P^c is immediately preceded by N^r and followed by N^L. The only runs with at least a positives after the launch are those grants. The consecutive N^a at an ordinary menu tail occur after P^r. The A and B prelude signs isolate the locks from the long runs. A B body ends with N and an A body ends with P. By Marker the distinguished sign is needed literally at the last opening.

### 5. Synchronization and ordinary entries

Call the moment when one reader is about to consume P^L N P and the other N^L P N an aligned prelude. These signs can precede real bodies or the separator locks Z and bar(Z). For a marked A, allow the one additional mark as displayed. For a terminal dummy, use N^L P N N on the B side.

At an aligned prelude all L minuses must be paid out of the one length-L grant, since that grant is followed by N. The N P and P N can then be paired. Even if signs near the first locks are used differently, the two first locks align at equal offsets. Give P weight 1 and N weight −1. The total weight consumed on both paths between two cuts is precisely the number of single positives deleted, since all opposite pairs weigh zero. It bounds the absolute difference between the two advances.

Starting immediately after the L pairs, stop when either first lock completes. There are at most three exceptional signs before either lock and each lock fragment has absolute weight at most two. At most ten single positives can therefore have been deleted. The middle 5,900 signs of the completed lock, after removing single deletions, must be paired within the other lock since the difference of advances is at most ten and the prelude lengths differ by at most one. At least 5,890 paired signs fall into at most eleven uninterrupted stretches. One stretch has length at least 128, forcing equal offsets and complementary locks. At such an aligned cut the preceding lock suffixes have equal length. The same bound applies through a slot up to completion of the next lock, since each path now has at most two lock fragments and one slot. Induct over all slots. Between two successive aligned cuts the opposite lock fragments cancel and two slot minuses are impossible. Every vertical test follows.

If one reader stops, the other cannot read a full lock against at most three exceptional signs, since a full lock has 3,000 minuses. Thus a stopping pair here requires exactly the mark and the terminal dummy. An ordinary A cannot stop, and an ordinary B does not end here.

After aligned final H locks the A path has N^r and the B path P^r. After aligned separator locks it is the Z side that has P^r and the bar(Z) side that has N^r. In both cases the P^r is followed by minuses. To see that the lock ends must be simultaneous, start at an aligned cut in the last locks. When one finishes, let u be the unread suffix of the other lock. The number of singles is minus the weight of u and is at least its length. Hence a nonempty u consists entirely of N and must be on the complemented lock. In the H case the finished A path now has N^r facing u, impossible. In the Z case the finished path has P^r against u followed by N^r, again impossible. So both locks end together. The two r runs must then pair exactly.

**Invariant at cuts.** Fix a successful finite reading, with the actual alternative selected at each visit. Regard a literal join inside I as a singleton entry. In order along each path, every entry passed so far on the packet sequence has used its intended packet with that packet's own continuation. At the next cut, up to interchanging the paths, the unread signs have one of the following forms.

* At a comparison they begin at aligned preludes. For real bodies the two tokens occupy the same column of the two rows being compared, counting their headers as column zero. At a separator we retain the pending comparison of the real bodies. A dummy is possible only at the endpoint.
* After real bodies and the r pairs, the B just checked is either nonlast, with the two grants of the opposite B facing the remainder of its colored tail, or last, with the two row endings of §6 still to cross.
* At an entry X, the other path has

      P^i N^L P N R,      0 ≤ i ≤ k,

  where R starts with a full B body or bar(Z), or is the last N of the terminal dummy. Any continuation beyond the displayed lock is unrestricted for this test. During a return to a further entry through an alternative of §1 the same description holds with a smaller i.

These are cuts in the reading, with the moves between them accounted for below. In particular we must establish the last condition **before** using the entry lemma. The following observation does that for any passage through N^a X. Until the last of these a minuses has been paid, the opposite path can consume only consecutive positives. If all runs of at least a available there are grants P^c, the payment uses part of one such grant. Its unread residue has the displayed form, since c−a=k and the continuation of the grant is fixed. This argument permits deletions, a grant already partly spent and an empty residue. The color argument below identifies the available runs in an ordinary passage. Section 6 does so separately for the row endings and initializes the invariant from the launch.

**Entry lemma.** Against at most k positives followed by N^L P N and an ordinary B body, a separator lock or the terminal dummy end, the only successful entry is the intended packet beginning with N^k. All k positives are needed.

Here are all the cases at X. No mark or final negative is available before the indicated negative runs.

1. The intended packet starts with N^k. The other path must have i=k, with no deletion. The next cut has the packet's A prelude against N^L P N R.
2. For Sᵢ or S⁻, both paths have at most k initial positives before runs of at least L−1=k−2 minuses. The first of those runs to begin must finish using the other path's initial positives, leaving at most two. At that cut one path starts with P N followed by a lock or the dummy end. The other has at most two positives and then at least L−1 minuses. The first path cannot finish the lock before the second finishes those minuses, since the lock itself needs 3,000 positives. Nor can the second finish first. Its consumed weight would be at most 2−(L−1), while a prefix of P N and the lock has weight at most two. Their sum would be negative. For the dummy there is only one positive after the cut, insufficient to pay the other run, and neither prefix offers a mark. Thus this case fails in both orders.
3. In P^u N Y′ we have u≤d+1<L. The opposing N^L cannot be passed on u positives. The N and the beginning of Y′ instead require k+1 consecutive payments out of at most k.
4. In P^v N P N^d X′ the first v≤d positives cannot pay N^L. The single N therefore consumes one of the i positives. The isolated P cannot pay N^L either, so N^d must also be paid from those positives. If X′ is reached the opposing word still has the same N^L P N R, now with at most i−1−d positives left.
5. In P N^d X′ the same argument gives at most i−d positives at X′. In N^j X′ all j≥d−1 payments come directly from the i positives. A negative upper bound in any case means the passage is impossible.

In the return cases the entry condition is preserved and the nonnegative integer i strictly decreases. Induction on i rules out every chain of returns, since the only successful first case requires k positives. This proves the entry lemma even if some entries lack an intended packet or the return choices lead to unrelated menus. Consequently every successful passage through N^a X described above uses **all** c positives of a hitherto untouched grant, paying N^a N^k with no deletion. After it the two preludes are aligned.

**Color lemma.** After A has checked against a nonlast B, the next B within that A,B packet has two grants. The r pairs put the first grant exactly opposite the first negative run of the colored tail on the nonlast B side. In particular no menu is reached on the grant side during this payment, since the grant is followed immediately by N^L.

* For tail₁ the first grant must pay N^a and the entry. By the entry lemma it pays exactly N^a N^k. The next preludes must align. The B path supplies bar(Z), so only A₁ can continue. A₂ has a real J instead, and even a putative marked stop cannot pay a whole separator. After Z and bar(Z) the r runs pair and N^c consumes the second grant exactly. This gives aligned real body preludes.
* For tail₂ the first grant pays the whole N^c. The ensuing opposite separator locks align, then the r runs pair. Now the second grant must pay N^a and the entry. By the same lemma it pays exactly N^a N^k. This time the B path has a real bar(J), forcing the plain A₂. A header is excluded by the label test against the B inside an A,B pair.

In both cases the B inside the pair is a cell. The body test excludes a header opposite it, including a Q header using the exceptional plain form. Thus the next A is a non-header with the same color as the preceding B. Section 3 enforces the whole horizontal join, including the phase and kind. In either case the two grants are consumed exactly. We have restored the comparison cut one column later with the roles interchanged, using the intended next packet. The stated pairings also give the constructive passage.

### 6. The extra cell and the endpoint

When the B is last, the position test forces the opposite A to be penultimate. The following B in its packet is the fixed blank last cell with blank prediction. The packet checks that transition even though this B has no opposite token. The phase test gives one Q and one D, and the palette fixes their endings. This works with either row shorter. In a comparison begun at the headers, all earlier joins have already been checked by §5, so neither row can have changed kind at a preceding cut. Start immediately after the two bodies. The B last path has U followed by either

    N P^r N^a X          if D ends,        or
    P N^r P^c N^L P N …  if Q ends.

The latter uses either the next D header or the terminal dummy. The A penultimate path has

    N^r P^c N^L P N bar(Z) N^r P^c N^L P N body_Blast U

and then the **other** of the two displayed continuations. Call the path supplying the D end the D path. This description follows from the role strings and the checked position classes.

The initial P^r and N^r match as in §5. Consider the first of the following two long negative runs to start on the two paths.

* On D it is the N^a of the displayed D continuation.
* On Q, if the continuation contains a new D header, consider the first long negative run in its outgoing tail, N^a for tail₁ or N^c for tail₂. With a terminal dummy there is no such run on Q.

At least one such run must start. D has no stopping sign before its N^a, even if Q has reached the dummy. At the first such start neither path can have entered a new menu. On D the first menu lies beyond this N^a. On Q any new menu lies beyond the indicated tail run, and the dummy has none. Thus we can list the available payments using only the two displayed words, without any assumption about the choices to be made at those menus.

Up to the indicated runs the only positive runs of length at least a are the two grants of the extra B and the single grant of the Q continuation. Indeed the B body has length b<k and ends in N. In U the pieces separated by negatives have length at most the largest of r, L, 1+6000+r and m₀+1, all below a. The last bound includes the continuation P on Q. The intervening preludes and bar(Z) have no such run either. A shorter payment cannot continue through a negative on the paying side. Consequently N^c needs a **whole untouched** P^c. For N^a the residue is precisely of the entry form in §5, with R beginning in bar(Z), a B body or the dummy end. The entry lemma now forces a whole untouched grant in this case too. This proves the required entry condition without assuming alignment inside U.

All the indicated long negative runs are immediately preceded by N P^r. For D the isolated N is the one after U, and for the new D header the last sign of its body is N.

Neither of the two grants inside the extra B can serve. Indeed the opposite path begins its U after the initial r pairs with q minuses. They cannot be paid before the first extra grant, so that grant cannot be used intact. The second extra grant is immediately preceded by the last N of bar(Z) and another r minuses. To use the grant untouched, the opposite path must first pass the last N before its own P^r. The positive paying that N has to be **before** these r+1 minuses, since no positive separates them and none of the grant may yet be spent. Only r positives remain on the opposite path to pay r+1 minuses, impossible. This argument does not assume that the separator inside U has aligned or that surplus positives were spent in a specified order.

The only remaining grant is on Q, so the first long run must be D's N^a. The payment leaves k positives of that grant opposite X. The entry lemma forces the intended packet and consumes those k against its N^k. No separator is present before the header or terminal, so its opposite cannot be A₁, which would require one. A real D header enforces a Q header by the vertical test, restoring the comparison cut at column zero. The terminal dummy instead requires the mark, again on a Q header. In particular the Q path could not already have consumed that terminal grant. These are all exits from the row crossing.

For existence pair the leading P^r and N^r. Use q of the first extra grant to pay N^q, delete its other positives, pair P^L against N^L, and pair N P Z against P N bar(Z). Pair the next two r runs. Again use q of the second extra grant, delete its surplus and pair P^L against N^L. Use the single negative in U against the next positive. The remaining P^m₀ can pay the isolated negative, every negative of the extra B body and the 2q+2+3000 negatives of the other U. Delete all other positives on the two sides up to the continuation cuts. The N and P in the continuations pair. The P^r pays N^r and P^c pays N^a N^k. This gives the next aligned prelude. At the terminal prelude use the final negative on the mark.

**The launch is forced.** Call the paths slow and fast in order of *later* and *earlier* departure from the padding, breaking a tie arbitrarily. Allow either path to start with any remaining amount from zero through p. Stop immediately when the slow path has used its remaining padding. Neither stopping sign occurs in the padding. Until this cut every minus consumed on the fast path has required one of those slow positives. Hence at most p fast minuses have been passed. The grant of the first D header is preceded by exactly p minuses, and followed by N^L. The fast path cannot have passed even the first of these L minuses. In particular it cannot have visited the first variable entry, regardless of the alternatives offered there.

The slow path now begins N^a N^k, a single run of c minuses. Here is the complete list of possibilities at the fast cut.

1. The next sign is N, including the case of simultaneous departure at the initial minuses. No move is possible.
2. The next run has fewer than c positives left. This includes any partly spent grant. The fast path reaches a minus before it can make c payments. Outside the padding only the displayed grants can have length c. The bounds for U above apply, and the A and B bodies, the preludes with their locks, and the tails all have their shorter positive runs separated from grants by negatives.
3. An untouched first grant of a two-grant B pays all c. After payment the initial plain A₂ prelude would put J against bar(Z), excluded by §5.
4. An untouched second grant of such a B pays all c. The real bodies must then pass the vertical test. This B is a cell, including the possibility of a last cell, so it cannot face the initial header.
5. The untouched grant of Bhead pays all c. There is just one Bhead in this prefix, the fixed second header in the last packet of I. Its comparison with the initial header starts the invariant at column zero.

There is no terminal dummy or other header grant in the bounded prefix. In case 5 all p slow positives were needed before the cut. Conversely, use the full padding on the slow copy, delete any fast padding, and pay each fast minus up to the specified grant, deleting the intervening fast positives. Pair the untouched grant with N^a N^k. This constructs the starting cut.

**Induction over the cuts.** The two positions at launch are the headers of the initial Q and the following D. A real-body comparison in §5 either fails or reaches the cut after the r pairs. A nonlast B leads by the color lemma to the next column, including any separator comparison. A last B leads by the row crossing above to the next two headers or the stopping pair. These steps exhaust the alternatives because every A has its B in the same packet. Every step consumes signs, so induction on the remaining length of the finite reading reaches the stopping pair. Every entry encountered in this induction has the form proved in §5 or in the row crossing. The supplementary choices of §1 were available independently on every visit.

To see which headers follow a row crossing, write the physical order as Q₁,D₁,Q₂,D₂,… . From Qᵢ,Dᵢ the Q path continues to Dᵢ in the same end packet, while the D path takes the entry for Qᵢ₊₁. From Dᵢ,Qᵢ₊₁ the D path takes that same entry for Qᵢ₊₁, while the Q path reaches Dᵢ₊₁ or the dummy. At every replay the header and then each whole packet and its own continuation are fixed by the preceding choice and the uniqueness in §1. Thus the physical row is the same on both visits. Between boundaries, §3 validates every horizontal transition. Each compared pair of configurations gives a true transition in the direction prescribed by the phases. Even if phases allow a reversal on a malformed history, eventual halting is invariant on these undirected edges of a deterministic transition function with halting self-loops. The special initial row is the specified input.

A terminal dummy can occur only after the last packet of the final Q row. On a successful traversal its additional B has been certified as the forced blank if it was the extra cell. That row has passed its horizontal halting check. The path stopping at the mark need not inspect that Q row, since the path reaching the terminal has done so. Conversely a genuine halting history extended to an allowed height supplies all packets and guesses. Ordinary allowed slots use opposite pairs or two positive deletions. The launch and extension instructions just given reach the genuine marker against the last negative.

### 7. A suffix beside its own continuation

Suppose a comparison begins with one Sᵢ from a nonterminal packet with continuation X and the other path at that same X. Here a packet means **one** of the forms in §4. In particular, when X is the variable entry after I, only a grant of the **last packet of I** qualifies. A grant in an earlier fixed packet qualifies with the singleton entry immediately after that packet. No conclusion here concerns a grant taken arbitrarily far back in I beside the variable entry after I. Assume all subsequent menus satisfy §1. By the entry lemma, only i=k and the intended packet at X can have any chance. Call its first two tokens A′,B′.

The suffix may begin in either grant of a B, including a B last. At the first grant the aligned preludes must lead to Z and bar(Z), so A′ must have the A₁ form. Then the r runs and the N^c of A₁ against the second grant pair exactly. Starting instead at the second grant, or at the only grant of Bhead, forces the plain A₂ form because a real body follows immediately. In all cases the first actual body comparison is the B of this suffix against A′. This reasoning does not require that some outgoing tail color was checked before the start.

If the B of Sᵢ is nonlast, the next ordinary crossing compares A′ itself with B′. This is forbidden since they are in one row. The argument includes the B serving as the extra D header of a preceding Q packet.

If the B of Sᵢ is last, A′ is necessarily a penultimate cell. In particular it cannot bear a mark. For a D last B the next row crossing has the same X supply A′ against a D header or a terminal dummy. Neither a header nor a mark can be supplied by A′. For a Q last B in a nonterminal packet, its D header must next compare with an actual Q header. This Q header is paired in its packet with a first cell B. After the D header the next ordinary crossing uses X, so that first B cell would have to compare with A′, a penultimate cell, which the position test forbids. Thus even an entire residual length k cannot launch a successful comparison with its own continuation.

This last argument needs the stated origin identity. It is not an exclusion of comparing an arbitrary long B suffix with some independent packet list.

### 8. Common sources away from the padding

Here is an application of §7 which does not require unique decoding of arbitrary prefixes of a packet. At the sign-reading level, allow a common source in a single nonterminal packet, including a packet of the fixed prefix I. Count static joins inside I as singleton entries. Take the first end of a nonterminal packet reached by either of the two readers. Such an end is required if either reader is eventually to reach the terminal minus. If the source is already in the last negative run, the two identical starting minuses forbid a step. Otherwise passing the whole final N^a requires one run of at least a positives on the other reader. If the other reader had earlier stopped at a mark it could not do this. The only possible run is an internal P^c in the very same packet, because neither reading has yet left it. Its residue is an Sᵢ with i≤k, and the other reading is at that packet's own continuation. Section 7 excludes success. The initial N^a before the first packet of I also cannot be a common source.

A common source inside the terminal packet cannot reach a mark, since its A is a penultimate cell. These exclusions also apply if a pair of surviving origins has been shortened to their last common signed suffix in a packet. This observation alone does not analyze any compiler or prove that two unrelated menu fields always have a common source of the required form.

### 9. Realizing a successful reading

The following construction gives a finite route. For the separate schedule assertion of [Theorem](#appendix-a), an innermost redex is enabled when its proper subtrees are normal. A schedule is **fair** if every enabled occurrence is contracted after finitely many further steps. A finite fair schedule ends in normal form.

On the constructive path of Supply §3 the final launch gives G on the literal launch over the prepared sequence. Reflection provides self access. We explain why the successful reading of §§5–6 can then be realized. A self state need only expose the two intended unread choices as functions and in its argument, allowing extra choices. At a single positive use the second V branch twice, which adds the tail to this access without losing the other choice. At a pair use the positive's first branch and the O request, open the selected F and choose the indicated positive itself as partner. Marker §1 gives the same operations with the marked variant. At a nonfinal pair this places the positive sign on the actual wrapping of the negative tail. Its second branch supplies that tail as functions on a join containing both unread tails. The selected next sign in the negative tail can reflect if F, or use its own second branch if V, giving access to both tails again. At a physical join the intended whole packet is available in the exposed fields of the saved input. No help from its other fields is needed. The last pair puts Vₐ on the result of opening F(B₀), exactly the raw observation of Marker.

### 10. Checks

Run `python -B rails.py` in this folder. The script independently checks the lock factors, barrier inequalities and a run-length calculation through the extra cell and terminal. On 264 tables of growing row widths it checks 331,056 compared tokens and 160,644 joins across packet boundaries. A separate 38,113-sign example uses shorter locks and a small label test for exhaustive two-path reachability. The only successful common start is the beginning of the 2,182-sign launch padding. The same calculation rejects six inserted noise words, four label defects and eight single color changes. That small example tests the sign alignment, without claiming to encode a universal tape computation by the shortened locks.

<a id="appendix-g"></a>

## Appendix G. From any matching S history to one synchronized reading

The point to prove is that the readings of [Rails](#appendix-f) have the **same stored packet list**. In particular it would be incorrect to cut a path at an arbitrary call of a compiler, take two independent menu fields and apply the single-source argument to them. We prove a stronger restriction on the entrances that can lead to a hit.

### 1. Conventions and statement

Use [Supply](#appendix-c) and its names for S values. A sign means V or Vₐ for P and F for N. A grant is the length c positive run before N^L in a B token or terminal dummy of Rails, with L=ℓ=k−1. The symbol L in Supply itself denotes the compiler choice. Write **launch** for the full word including P^p, so that the I of Supply is the part of the launch following this padding. A **body** here is a whole packet Y, the terminal packet, or the part I just specified. A body in this sense can contain several token bodies in the terminology of Rails. The cuts between fixed packets inside I are literal concatenations. They may be viewed as singleton entries for the purpose of following signs.

A saved base x determines a finite list. If it exposes a true block, read that particular packet, then follow that block's own saved base. Stop at the terminal packet or at a base with no true block. Supply §5 gives uniqueness at every step. Each further base is strictly contained in the preceding tree, since it is under the intervening signed word. Repetition of a reference to x, including a copy of x in the unshared S tree, gives the same list. No claim is made that this list agrees with the list of a different compiler call.

**Trace lemma.** Every finite innermost history with the match of [Marker](#appendix-d) gives a successful sign reading of one launch followed by the list of its own saved base. The two paths can start within the padding. They end with the marked positive and the last negative of the terminal packet paired together. Conversely a successful reading of a launch and list prepared by the constructive route of Supply, with those last two signs as its final pair, can be realized by a finite innermost history with the match.

We will use only the following easy numerical checks on the layout. The launch after its padding contains more than p negatives. A nonterminal body ends with N^a and every actual grant is followed by N^L and a remainder b beginning P N. For the dummy b is P N N. Otherwise the next signs are bar(J) or bar(Z), and the first three negatives of b occur within its first seven signs. All runs outside padding and grants have length less than a if positive. In particular m₀+1<a. Every marked sign occurs in an A header. The terminal packet has no mark. A residual B or dummy in a variable packet cannot contain a later A in that packet. In the fixed I there are further A positions, all unmarked.

### 2. Following two descendants through the signed steps

Use the continuing calls in Supply §2. A step through a join or a wrapping selects actual fields. Positions in equal-looking copies may be distinguished by their ancestry. In a portion with only signs, their passive tags and reflections, mark the **two required descendants** at its later end. Trace back along the finite chain of calls giving these descendants. This is a chain even in a large reduction tree. The continuing child of a split has definite operands. A second failing child can be explored separately, but the parent cannot combine its results with those of the first one. Returning helpers are exactly the local cases used in the call table.

Number the contractions of the given finite history from 1 to N.
At a call retain the occurrence of the child followed, the time
of the split that produced it, and its address within the
unfolded operand. Copying carries the record with both copies.
The backward measure is the pair (time, remaining depth of the
current selection) in lexicographic order. At fixed time a
descent through a join or wrapping removes one edge of a
specified finite selection. Crossing a creation, restart,
exposure or opening goes to the strictly earlier call before
that contraction. Start the measure at time N + 1 for the
observed node. Unrelated steps can be skipped. Stopping at a
common ancestor ends this search for the pair. Any subsequent
search across a packet boundary starts before the opening
just accounted for. Thus arbitrarily many copies or abandoned
attempts cannot introduce a cycle in the traceback.

Here is the ancestry calculation in more detail.

* Copying or reflecting a mixture gives each field its original position. A request on that mixture makes no change to its signs. Descending to a field used as a function remembers the copy selected.
* An ordinary positive step can expose the tail and retain old fields. Trace an exposed tail to the positive it consumed, counting one single P. If two descendants need that same tail copy, stop the backward tracing of the pair there and take that suffix as their common start. If one needs the tail and the other the original positive, the common start can be taken just before the deletion. A positive on a bracket restarts on its own tail, losing other data.
* At an opening the new side comes from a single negative with its continuation. The old data are trapped under the bracket. To pass one descendant on each side through this operation, the selected old partner must supply a positive tail. Count the opening and that positive together as an opposite pair. If both descendants use the opened side alone, or both use the one contributed tail alone, they have a common source on that side whenever it is a single signed word. The same observation applies if an old negative acting as partner only reflects the newly opened data.
* For the last opening stop just before its positive partner acts. Marker identifies the two literal signs. Count this as the final opposite pair. In particular one may not stop at some other positive in the large grant.

Throughout this calculation a positive may have added **several** suffixes at different times. Tracing the actual ancestors counts exactly the deletions used by the selected descendants. When an ancestor is shared, use the last common single position and follow its two copies from there. Except at a base, the tail of a sign in an interior is again a single position or the passive terminal B. The latter has no further signed descendants of its own. These rules prove by backward induction that in a signed interval there is either a common start, or one path from each of its two indicated incoming positions. All steps on the two surviving paths are single P or opposite pairs. This argument does not assign the same chosen path to two branches simply because their operands are equal.

### 3. Which intervals can be joined

By the menu theorem, the matching opening cannot take place in an ordinary menu. The marked sign and the terminal sign are interior positions. A private ordinary site, even one containing a mark, has no terminal negative before reaching its base. The private launch has neither stopping sign before its base. A reserve site has neither one. Sterile branches are excluded by Marker and the local formulas. Thus start the backward calculation at the matching pair in a live interior. Apply the same calculation again at any earlier live interior requested by the following rules.

The table of Supply §5.2 gives every possible entrance with two surviving signed positions. An entrance with just one such position is a common source. A terminal exit before the hit contributes only a passive field. It cannot supply one of the two descendants in a later hit. The two cases of a double entrance are as follows.

**The b entrance.** Here the other field is at most S₂, meaning P^i N^L b′ with i≤2. While both origins survive, b can spend at most two negatives before that N^L must be paid. For a real b its first three negatives lie within the first seven signs. Hence **at most four positives in total precede its third negative**, with no mark in this prefix. In particular fewer than L positives are available even if separated by deletions or negative payments. Before the third negative the companion cannot finish N^L, and until that run is finished the companion has at most two positives to pay b. This excludes both possible first passages. In the dummy case b = P N N can end with its two negatives paid, but the paying positives are unmarked. The dummy can pay at most one of the L negatives, and the passive endpoint contributes nothing further. No mark, full nonterminal exit or matching pair is reachable from this entrance with both origins intact. An interior descended from it with only one remaining origin falls under the common-source case. This covers in particular a discounted S⁻ offered by another compiler call.

**The A entrance.** Keep the record of Supply §5.5 all the
way to the first moment at which the true block has paid its k
leading negatives. If one of the two required descendants has
been lost, §2 instead starts both at a single later cursor. If
both survive, h = 0 forces n = 0. All k of these payments came
from a single Sₖ occurrence through its actual copies, without
a deletion. No intact Sₖ carried in a free stored input could
have joined this descent on the way.

Here is the exact operation of attaching the previous comparison.
Write z for the input restored by the preceding nonterminal exit,
p for the base of the paying cursor and b for the remainder
of its grant after N^L. Write u for the rest of the true block
after its k leading negatives, y for its base, and τ(z) here
for the list assigned to z. At an available block the list
assignment satisfies τ(z) = N^k u τ(y). In chronological order
the successive cuts are

    payer                         exiting side
    P^(a+k) N^L b τ(p)            N^a N^k u τ(y)
    P^k     N^L b τ(p)                N^k u τ(y)
            N^L b τ(p)                    u τ(y).

The first a pairs come from the final run at the recorded exit.
The next k pairs come from the protected descent. These are
opposite pairs of one and the same comparison. Ordinary steps
which retained a copy off the two chosen paths have no sign
effect on them. A successful continuation from the bottom line
can therefore be prefixed by those pairs, in either orientation.
In particular there is no permission to replace u by a block
that merely passes the slot tests.

There are just three sources for the middle line.

* For a private ordinary writer W, p = z. Both paths start on
  one suffix of W. The consumed prefixes are t and t v, where
  t ends in the paying positive and v = P^k N^L b. Indeed one
  cursor has just finished that suffix and the other has v
  remaining. Append the same τ(z) to both. Prefixing those
  consumed words to a successful reading of v τ(z) and τ(z)
  gives a common start on that suffix of W τ(z).
* For the private launch use the same calculation with W
  equal to the padded launch, again with p = z. In either
  private case a spare starting on a proper suffix is allowed.
  A spare on z itself adds no signed field.
* For a live interior, p and z need not be equal. Take the
  two **specific** cursors just before the exit, one immediately
  before its paying positive and one at its last negative. By
  §2 and Supply §5.3 they have a comparison from the two
  incoming positions or a common suffix of one incoming
  position. Append the exit pair to it. The two remaining
  words, completed with their own lists, are exactly v τ(p)
  and τ(z). Prefix that comparison to the proposed success.
  This gives either a common source or an earlier double
  entrance to be analysed by this section. A terminal grant
  may supply the paying positive, in which case τ(p) is empty.

Tracing backward from the restored menu goes to the contraction
opening the last negative of the earlier body. That contraction
precedes formation of the restored menu. Each passage to an
earlier entrance thus strictly decreases the time coordinate of
§2, even if the next selection path is longer. This proves
termination. A reset to a different compiler input starts
a fresh private interval. It cannot bring a second active
origin through the reset. Only the just-proved return cases
can attach an earlier interval.

**What Lean checks at this cut.** The machine proof can use a
uniform completion of the lists. A stored block is either bare
or the right child of its stored wrapping. These two shapes
cannot coincide. Stripping k negative constructors from that
child is injective, so the residual field is unique. A field
might admit more than one decomposition into a word and a
base. [Direct.unique and follow](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/Future.lean)
need only uniqueness of the field. They choose one spelling
for that input, use it every time, and recurse on a strictly
smaller base. For a missing successor they supply a terminal
word as an upper bound. For the actual terminal base the
continuation is empty. This prevents switching lists at
a repeated visit. It does not assert unique parsing of
arbitrary raw S trees.

To see the logical direction, assume no completed writer or
launch has a successful common suffix. At a live entrance
keep the same exclusion for each single incoming suffix
and exclude a successful reading in either orientation from
the two incoming cursors with their respective completions.
The rules of §2 preserve this for each pair of actual descendants
by prefixing the paid comparison. This is
[Group.avoid](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/Live.lean). At a short entrance
the two-origin exclusion is [b_excludes](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/ShortGrant.lean).
At a full entrance [ExitPair](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/FullPayment.lean)
requires one of the three sources above. Its theorem
`ExitPair.avoid` rules out success at the middle line.
`ExitPair.cross` uses the particular direct block of z and
prefixes the k pairs to rule out success at the bottom line.
In [restore](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/Boundary.lean) that conclusion
supplies the paired entrance demanded by the menu invariant.
[Program.trace](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/Sound.lean) concludes by
contradiction that a hit gives a successful common suffix of a
writer or launch. Section 4 eliminates the unwanted starts.
This implication establishes existence of the required sign
reading without having to recover a unique ancestry from
the shape of a raw occurrence.

The stronger result retains the left hole of the specified hit. A continuation is backed if its chosen successors end at the actual terminal base. A missing successor fails this condition. [ExactJoint](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/ExactJoint.lean) transfers this evidence from the terminal side to the marked side in a successful comparison. [ExactExit](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/ExactExit.lean) carries the implication through a full payment. Thus [raw_word](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/ExactSound.lean) preserves the bits read from that very hole. The [main paper](#top) gives this argument in §5.

### 4. The source of the resulting reading

The recorded segments in chronological order now follow actual
signs. A passage through a stored input follows its unique
designated packet. A branch with no such packet cannot continue
through that input. For an upper bound one may append a terminal
packet at an absent continuation. This never removes an actual
reading that terminates at a real B. At equal inputs use the same
completion. In the formal argument the continuation is a function
of the stored data. Recursion follows a proper subtree and stops
at B or at the first absent continuation. In particular, the two
copies of an input use one common list.

**Cut at the first packet exit.** Suppose the two readers start
together in the same suffix of W, followed by a common continuation
v. Here W ends in a negative and v begins with k negatives with
a nonempty remainder. If the common start is already in v, drop W.
Otherwise at least the reader going to the final negative must
exit W. Cut immediately when either reader first consumes the last
sign of W. Until this point the other reader stays in that same
suffix, possibly stopping earlier at the mark. The last consumed
negative must have been paid by an opposite positive. The consumed
prefix of the other reader therefore ends in a positive. Write the
common suffix as p P r, where p P is that consumed prefix. The
comparison has read p P against p P r, in one order or the other.
The remaining comparison is between r v and v. This is precisely
the return relation of Supply §4. No independence of the two
starts was used. In particular a mark in W does not require an
extra case permitting a negative to be deleted. The cut argument
is `Packets.first_cut`, `Cut.paid` and `suffix_step` in
`G3/FirstCut.lean`.

We use the following elementary payment test at that cut. If r
starts with j unmarked positives and then a negative with j ≤ k,
the first k negatives of v must all be paid from that run. Neither
reader can stop at an observed sign in those initial strings.
In the j = 0 case both readers face negatives. At j > 0 either a
positive is deleted, leaving one less credit, or an opposite pair
is taken, leaving one less credit and one less debt. Induction
excludes j < k and leaves exactly the two post-payment suffixes
at equality. This argument is valid in either orientation. It
does not require all later voluntary deletions to be known.

**Ordinary writer.** Put W = P^(n+d+2) N Y with n the number
of negatives in Y. The common start can be in the padding, at
the extra N, or in Y. If at the cut the partner still lies in
the padding or just at the extra N, it has traversed only
padding positives. It had to supply all n + 1 negatives, including
the extra one. At most d + 1 < k positives remain. If the partner
has passed that N, the last a payments on the exiting path come
from a run in Y. The extra N separates this run from padding.
A common start in the final all-negative suffix is impossible,
since its first two signs coincide and are negative. The final
run calculation of Supply §4 therefore gives j ≤ k. At equality
the run is a full grant and the residual b is in Y itself. Its
opposite continuation is exactly the list immediately following
Y. Rails §7 applies to that particular pair, excluding success.
The extra N is never treated as an ordinary packet. Starting at
it with two readers already fails on the first pair.

**Variable packets and the fixed portion of the launch.**
Split the unpadded launch into its initial N^a, its consecutive
ordinary initial-row packets, and the closing packet comprising
the last A,B pair **together with** the following fixed D header.
The trailing run of the closing packet is the header's trailing
run. Each nonterminal piece after the initial run has the form
N^k followed by its packet text, ends with N^a and is followed
by another N^k entry. These are cuts in one literal word.
Introducing a cut neither supplies a choice nor creates a
compiler call.

* A common start in the initial N^a cannot move. A start in a
  terminal packet cannot supply a mark.
* For a common start in a variable packet the first-exit test
  just proved applies without padding. Only equality can survive.
  At equality the nonlast, D-last and Q-last cases of Rails §7
  exhaust the two grants of a B. A grant in an appended D header
  uses the nonlast case.
* In a nonclosing fixed packet every B is nonlast. The next
  A,B pair has a single prescribed spelling, with both tokens of
  the same kind and a mark allowed only at a header. These are
  exactly the facts used by the nonlast exclusion. In particular
  the next pair can be the closing pair. No assumption about a
  variable menu there is made.
* In the closing fixed packet the last B has the Q-last form
  followed by the actual extra D header. The header grant uses
  the nonlast case. Only at this closing packet is the following
  continuation the first variable choice or terminal. Applying
  the Q-last case to the entire launch as if every earlier B
  ended at that same choice would be incorrect.

If a chosen start is beyond a piece, delete that piece and
repeat on the shorter list. This is finite induction on the
number of pieces, implementing Rails §§7–8 for all the fixed
cuts as well as the variable ones. The Lean proofs are
`Program.Strip.reject`, `Program.Checks.no_writer`,
`Encoding.fixed_inside`, `Encoding.fixed_last` and
`Encoding.localChecks`.

**Launch padding.** Only a common start among the initial
positive signs remains. Prepend the omitted padding to both
readings and delete those extra positives singly. The whole
launch now has an accepting reading. Rails §6 forces its two
starting headers. All later variable entries belong to this
one list. Equal-looking fields reached in independent compiler
calls were never combined.

### 5. Realization

Use the reserves and deliveries of Supply §3 to prepare the desired finite list, then its launch with G. At self access to the two current positions, realize a single deletion by the two ordinary second branches of the selected V or Vₐ. They expose its tail and leave the old choices available. For an opposite pair, request by the positive's first branch through O, using the passive tag first if marked. Open the negative and select the very same positive as partner. Its second branch puts the opened tail as functions on a mixture offering both next positions. Reflection by an F of that tail, or a second branch by one of its positives, restores access to both positions. If the tail is a saved base choose its true block, which begins with F. These operations use only required choices, so extra choices left behind do not interfere. A passive endpoint is needed only for the final pair.

For that pair stop at Vₐ(t) applied to P(B,[w]), with w the requesting mixture including any extra choices. This is precisely the raw detector. Every step on the specified route is a finite sequence of individual innermost contractions. The persistence argument of Marker gives the fair-schedule assertion.

<a id="appendix-h"></a>

## Appendix H. Exact computation in pure S · Lean 4.36.0

**Main theorem.** [G3.TapeSource.emulation](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/Emulation.lean) proves that a deterministic two-way tape machine T on x halts with configuration y exactly when some parallel innermost tick of the compiled S term returns y under the fixed readout. The same equivalence holds along each fair sequential innermost run. On every finite innermost history, any hit yields an answer and every returned answer is correct. The result includes the entire recorded tape on both sides of the head and the terminal control.

The term has only S and binary application, with exactly one initial redex at the root even among unrestricted redexes. The reader takes only the current term and the two fixed machine dimensions. It has no transition table, input, width or time. The definitions are `start`, `readout` and `Computes`. See also `computes_individual`, `readout_at`, `readout_total_at_hit`, `initial_redex`, `input_linear` and `every_configuration` in the same file.

[The source convention](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/TapeSource.lean) has m+1 states, absorbing state m, n+1 letters and blank symbol 0. The control may write and move left, right or stay. `step_spec` verifies the tape update at every integer coordinate. The compiler implements one instruction with one to three two-stack transitions. [G3.Encoding.fixed_pattern](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/Halting.lean) gives the two-stack halting equivalence for all finite control and alphabet bounds. A stack rule can replace a present top by at most two letters or an empty top by at most one.

The test `pattern` in [Halting.lean](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/Halting.lean) quantifies two independent arbitrary subtrees. With [x] = S x, P(x,y) = S x y and the fixed constants from the manuscript, the application being sought is

    P([A],[u]) · P(B,[w])       A = P(O,T₁₀)       B = P(O,T₉).

[Detector.lean](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/Detector.lean) gives the executable Boolean test. [Compiler.lean](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/Compiler.lean) defines the encoding `seed`. Only S and binary application occur in the term type. The sign language, row descriptions and proof invariants are used to prove facts about this term.

### Check it

Use the exact toolchain in `lean-toolchain`. Lean and Lake must be on PATH. The package uses Lean's bundled libraries and five local STape modules. No external Lean packages are required. From this folder run

    python -B verify.py

The script checks sources, builds with Lake, checks the dependencies of the 237 named results against [audit.txt](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/audit.txt) and reruns the finite certificate generator's checks. For a fresh kernel replay as well, run

    python -B verify.py --replay

For direct inspection use

    lake build
    lake env lean Audit.lean
    lake env lean RunLocks.lean
    lake env leanchecker --fresh --verbose G3

One Lean thread was used for the replay. On Windows PowerShell set `$env:LEAN_NUM_THREADS='1'` before that last command. The root imports every proof module. The build log is in [verification.txt](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/verification.txt) and the separate replay log is in [replay.txt](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/replay.txt). The generated file [Decoder.lean](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/Decoder.lean) is already included. Its producer is [make_decoder.py](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/make_decoder.py).

### The mixed-origin test in review item 12

[FullPayment.lean](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/FullPayment.lean) gives an artificial sign reading in `mixed_start` for every k, L, tag and trailing word. Its companion theorem `mixed_price` shows that this reading to the specified mark needs at least k positives. A fresh K₀ opening has an additional negative. In [MenuSteps](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/MenuSteps.lean), `Coin.after_partner` and `Token.short` prove that a positive partner surviving that opening has fewer than k left. The free and waiting cases both use this bound.

The new type `Program.ExitPair` restricts the input to `Program.restore` to a return on a launch, a return on an ordinary writer, or a live pair with a joint comparison before the last opening. The two base labels may differ in the live case. `ExitPair.cross` uses the specific stored wrapper and its unique residual data to continue the exclusion argument across the next k negatives. This step is used in the main proof. `Program.trace` applies the invariant under the assumption that every possible source fails. A raw hit then implies the existence of a successful common source.

[Existence](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/Existence.lean) rules out finite normalization of these seeds and proves existence of a fair run. Thus the universal observation over infinite fair schedules is nonvacuous.

### Where the proof closes

| Obligation | Lean result or file |
| --- | --- |
| Effective machine, compiler, literal contraction and first redex | [Orbit](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/Orbit.lean), [Compiler](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/Compiler.lean), [Redex](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/Redex.lean) |
| Raw matches are enabled, and the terminal bracket has a genuine source | [Observation](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/Observation.lean), [Origin](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/Origin.lean), [Initial](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/Initial.lean) |
| All individual histories, including failed siblings | [EveryBranch](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/EveryBranch.lean), [Rules](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/Rules.lean) |
| Payments and switches between protected descents | [Menu](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/Menu.lean), [MenuSteps](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/MenuSteps.lean) |
| Two surviving paths, site spares, final-run bounds | [Lineage](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/Lineage.lean), [Private](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/Private.lean) |
| One stored continuation and the closed all-branch invariant | [Future](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/Future.lean), [Boundary](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/Boundary.lean), [Sound](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/Sound.lean) |
| Common starts, writer padding, fixed and variable packets | [FirstCut](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/FirstCut.lean), [Eliminate](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/Eliminate.lean), [InitialStrip](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/InitialStrip.lean), [SeamsOwn](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/SeamsOwn.lean) |
| Literal seed iff a reading on one full spelling | [SeedReading](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/SeedReading.lean), `Encoding.seed_iff` |
| Finite lock certificate within the logic | [Finite](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/Finite.lean), `Certificate.checked_true` |
| From arbitrary possible cuts to the initial two headers | [LaunchCatalog](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/LaunchCatalog.lean), [LaunchRead](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/LaunchRead.lean) |
| Canonical row splits, including malformed proposals | [Parse](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/Parse.lean), [ParseWords](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/ParseWords.lean), [SeamsCross](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/SeamsCross.lean), [SeamsPass](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/SeamsPass.lean) |
| Repeated visits and descent on the number of remaining packets | [RouteRows](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/RouteRows.lean), [RouteStart](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/RouteStart.lean) |
| True orbit despite reverse comparisons | [Orbit](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/Orbit.lean), [Physical](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/Physical.lean), [CheckedRows](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/CheckedRows.lean) |
| Constructive proposal for every real step | [PacketHistory](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/PacketHistory.lean), [PrintBack](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/PrintBack.lean), [Propose](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/Propose.lean) |
| Unconditional sign-level equivalence, observed tags, three schedules | [Halting](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/Halting.lean), `sign_halting`, `tag_iff`, `fixed_pattern` |
| Walk on the particular matched subtree, even through inert wrappers | [ExactWalk](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/ExactWalk.lean), [ExactLow](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/ExactLow.lean), [ExactDefs](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/ExactDefs.lean), [ExactStep](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/ExactStep.lean) |
| Backed continuations, both orientations, controlled restoration | [ExactJoint](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/ExactJoint.lean), [ExactCatalog](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/ExactCatalog.lean), [ExactExit](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/ExactExit.lean) |
| A real post-mark suffix for every individual match | [ExactSound](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/ExactSound.lean), [Track](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/Track.lean), [TrackRows](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/TrackRows.lean) |
| Decoding the signs into the final row, then four stacks | [TrackDecode](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/TrackDecode.lean), [Payload](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/Payload.lean) |
| A fixed pair of holes exists for each requested step | [TimeWitness](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/TimeWitness.lean), [ExactPositive](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/ExactPositive.lean), [RunOutput](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/RunOutput.lean) |
| First-hit search and independence from the input width | [Collect](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/Collect.lean), [WithOutput](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/WithOutput.lean) |
| Size, whole-tree detection and selected-hole work | [SizeBound](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/SizeBound.lean), [DecoderBound](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/DecoderBound.lean) |
| Simulation, converse at arbitrary halts and the exact input-output graph | [TapeSource](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/TapeSource.lean), [Emulation](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/Emulation.lean) |

The finite window computation is discharged in Lean. Running the extra evaluation is a reproducibility check. The axiom set of the main theorem consists of `propext`, `Classical.choice` and `Quot.sound`. Classical choice in the proof includes a hypothetical continuation at a missing entry. This function does not participate in building the input term.

### Scope

* `decode_each` in [RunOutput](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/RunOutput.lean) handles both actual hole contents at every matching address. The executable reader follows the left hole. It strips inert wrappers by inspecting their shape. The proof needs no universal claim about a prescribed sequence of child addresses.
* `decode_every_time` finds an event for each requested stack time. The time is recoverable given the initial width. At stack times `clock T x s`, `every_configuration` recovers the exact configuration after s tape instructions, even for a nonhalting run. Intermediate control modes may have pending writes. The events may be duplicated or discovered out of order. First-match selection is sufficient for the absorbing halt. To inspect all events one must examine all matching addresses.
* The [structural bounds](#appendix-i) are formal. [Construction time](#appendix-j) is a separate algorithmic proof for fixed finite tables. No bound on the time or space of the simulated S evolution is claimed.
* The Lean theorem covers arbitrary deterministic tape machines. Specialization to a universal machine uses the standard external universality theorem for the source model. The project does not formalize an interpreter for that theorem or a simulation of a nondeterministic branching graph.
* The Lean compiler enumerates a finite palette and can retain unreachable locally legal packets. The small Python replays use a different enumeration. The Lean statements concern the formal compiler and its observations.

<a id="appendix-i"></a>

## Appendix I. Input size and detector cost

[SizeBound.lean](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/SizeBound.lean) works with the actual closed term `G3.Encoding.seed M x` and ordinary unshared binary trees. All named results below are in `G3.SizeBound`.

### Encoding

For a fixed machine M, let n count the symbols in the two input stacks, including neither the finite control nor any subsequently generated history. The theorems `seed_linear` and `seed_nodes` give

    leaves(seed M x)    ≤ intercept M + n · slope M
    nodes(seed M x) + 1 ≤ 2 · (intercept M + n · slope M).

Here `nodes` counts every S and every binary application. These are exactly the characters of a prefix encoding with one symbol for S and one for application.

The coefficients are executable finite expressions. They may be very large.

* `fixed M` counts the entire seed with only the launch list replaced by the empty list. This includes the variable packet palette, the terminal and the reserve.
* `weight w` sums the leaf counts of the instructions for w, with six additional S leaves per Push. A plain positive therefore costs 23. The cost `charged w` adds 23 for every negative, accounting for its corresponding launch-padding positive.
* `seed_exact` gives an equality. The leaf count is `fixed M` plus `charged` of the first launch part and `weight` of the second. In particular, the menu includes the launch once.
* `slope M` is the maximum charged cost of a packet with its leading negatives over the complete finite packet table, including entries the actual machine may never use. Each opening position emits at most one such packet. The launch width is at most n + 13.
* `intercept M` includes the fixed seed, the charged cost of the initial negative run, maximum costs for the closing pair and second header, and 13 times the slope. Each maximum uses a finite enumeration with a proof of coverage.

### Literal scans

`scan i t` returns a Boolean and a count. It compares the constructor at each visited position of each concrete tag, charges all 13 outer pattern constructors even for an early mismatch, and charges one case distinction per tree node. It traverses the whole tree even after a match. Neither hole is compared to anything.

`scan_eq` proves that this Boolean equals `G3.detects i t`. The comparison bound in `scan_linear` is `(2*i + 102) * t.size`. Thus `detect_halt` gives both exact agreement with the literal occurrence predicate `G3.Raw 10 t` and a bound of 122 times the number of tree nodes.

The counts cover output size and the specified comparison model. They do not bound the encoder's running time, the number of S contractions, or the size of intermediate reducts. For the separate construction-time argument see [Encoder](#appendix-j).

### Recheck

From the Lean project root after building the imported modules, run

```sh
lake env lean G3/SizeBound.lean
```

The axiom reports for `seed_linear`, `seed_nodes` and `detect_halt` contain only `propext` and `Quot.sound`.

### Decoder work on arbitrary trees

[DecoderBound.lean](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/DecoderBound.lean) considers exactly

```lean
Payload.report m n d (extract m n (WithTail.walk u))
```

Here d is the initial width. No well-formedness, reachability, successful lookup or other condition on u is required. For N S leaves in u, `G3.DecoderBound.decoder_linear` gives

    work m n d F u ≤ (31 + 5F) · N
    output symbols ≤ 4N.

The output count is the combined length of all four stacks in the two reported configurations. It is zero on failure. F is any extra fixed charge per table operation. For fixed alphabet bounds m and n one can, for example, charge the fixed work of preparing the key table at each call, or use an already prepared table.

The count is a structural budget, with no wall-clock or integer bit-cost interpretation. `work` charges the following quantities.

* The actual `WithTail.visit` count, plus one unit per emitted bit. Each visit descends to at most one child direction through a fixed pattern and an equality test against the constant G.
* A scan probe charges three control tests, every list cell traversed by the initial lock drop and slot sampler, the full length of the slot word submitted to `Payload.read`, and every cell of the stride drop if it continues. The empty probe costs one. The proof bounds the truncated field walk by the shorter of the stride and remaining input. Consequently even the final partial token on malformed input is covered.
* Retained slot bits and row tags. The report is charged in full even if its header fails. This includes the header word, one pass to count rows, four passes dispatching cells, the full slot lists for those lookups, four projections, four filters and the emitted stack symbols.
* The allowance F times an upper bound on the number of table calls. `lookup_bound` gives at most 5N calls, including the potential final probe and all four projections.

The functions defining these charges are mathematical counters. In particular, their use of list lengths does not add repeated length computations to the decoder. The result concerns decoding one selected subtree. It does not multiply the claim across all candidate subtrees of a tree.

<a id="appendix-j"></a>

## Appendix J. Time to construct the actual seed

Fix a finite transition table M, its state and symbol bounds m and n, and the literal S encoding in [Compiler.lean](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/Compiler.lean). Let x be an initial control and two stacks, given as lists with the top first. Put

    N = length(x.left) + length(x.right).

**Claim.** There are constants depending only on M such that the following upper bounds hold, including the time to print the entire unshared tree `G3.Encoding.seed M x` in prefix notation.

| Evaluation | Time |
|---|---|
| Direct evaluation of the list definitions, allowing repeated prefix scans | O_M((N+1)³) elementary operations |
| Sequential construction of the identical prefix expression | O_M(N+1) steps on a fixed deterministic multitape machine |

The second bound also gives an explicit polynomial time construction without unit-cost arithmetic on unbounded indices. These are manual algorithmic bounds. [SizeBound.lean](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/SizeBound.lean) proves the related output-size estimate in Lean. The argument here counts the work needed to obtain the output, including computations that emit no symbol.

### 1. Data and evaluation model

The input consists of one finite control symbol and two strings over a fixed finite alphabet with separators. A transition table gives `select` for each control and `rule` for each control and optional top symbol. [Orbit.Machine](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/Orbit.lean) uses functions on those finite domains. For this claim they are represented by the finite lists of their values. A linear search of such a table is already a constant in N. Each replacement has length at most two and at most one on empty input. This convention excludes charging an arbitrary user program implementing a table lookup as a unit-cost oracle.

In the direct bound, count constructor inspection, pointer access, allocation of a bounded record or one list or tree node, a finite table operation, and arithmetic on word-sized counters as elementary operations. The word size can hold a pointer or counter of O_M(log(N+2)) bits. Input-dependent arithmetic consists of index increments, bounded offsets, addition, truncated subtraction, comparisons, maxima, and parity or phase modulo a fixed number. List spines are linked. Indexing, counting or obtaining the length of a list may take time proportional to its length. A constructor can retain a pointer to its argument. Printing still visits every occurrence even if some subterms are shared.

Use ordinary strict evaluation with locally bound values computed once per invocation, in particular the recursive result bound by `let t` in `trace`. A closure can be applied repeatedly. No memoization of past calls to a position function is assumed for the direct bound. We count the operations of the executable definitions after proof erasure. The cost of checking the Lean development, kernel normalization of an expanded example and any subsequent S reduction are outside the construction.

### 2. Work independent of the stacks

[JoinSlots.lean](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/JoinSlots.lean) and [Palette.lean](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/Palette.lean) give explicit finite enumerations. The control state of a row automaton has a counter in Fin 10, parity in Fin 2, a blank flag and two finite cursors. A pair of color guesses is represented by its two possible values. No row-length counter or complete input tape is in a key, a port or an enumerated token. The packet enumeration is a finite product of two token sets and one optional token set. Its `Allowed` filter uses the fixed table, finite automaton checks, equality of finite data, and comparisons at the two Boolean colors.

Write K for the length of `Table.entries` at `Vertical.Key m n`. The encoder takes

    b = 6000 + 6001 · (K+1)
    k = 100 · (b+100)
    g = k−7,   d = g+2,   r = 3043+b.

These are the constants of the Lean encoder. Its three locks, all slot tables, the variable palette, each ordinary packet, the terminal, their writer padding lengths and all event towers depend only on M and its alphabet bounds. In particular `Machine.tag` uses only a finite control and optional symbol. The three variable packet forms and separate terminal form have fixed repetition counts once the labels are supplied. Enumerating, filtering and expanding these fixed lists is a finite cost C_M. It can be paid afresh on each input. Even recomputing a fixed table a bounded number of times per token is covered below. These constants can be very large.

### 3. Which physical rows are computed

Let h be the larger stack length. [CheckedRows.lean](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/CheckedRows.lean) defines

    v = max(12, 7+h),    W = v + v mod 2.

Thus W is even and 12 ≤ W ≤ N+13. The two stack lengths cost O(N+1). The only input rows needed by [Physical.lean](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/Physical.lean) are `SlotHistory.first M x` and `SlotHistory.second M x`. They are obtained by [SlotHistory.lean](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/SlotHistory.lean) and [MachineRow.lean](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/MachineRow.lean) from the initial row and one `later` operation.

The first row has kind I, phase 1 and its initial flag set. The second has kind S, phase 2 and its initial flag clear. In `Orbit.advance`, the condition for advancing the configuration is phase 1 with the initial flag clear. The first row, the move to the second row and that row's prediction all retain x. Evaluating the top-symbol claims involves only the finite side selection and a stack head. Even a general call to `Machine.step` would prepend at most two symbols to an existing tail. There is no simulation up to a stopping time in this part of the encoder.

For row width w, `Raw.emit` builds tracks of length w−3 for old and predicted data. [Horizontal.pad](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/Horizontal.lean) maps the stack to present symbols, measures its length and appends the required number of blanks. Both stacks fit since w is W or W+1 and h ≤ W−7. There are four such tracks per row. Each call to `emit` costs O_M(W+1). Recomputing `Raw.count`, forming `Raw.row`, or decoding its projected tapes by `filterMap` also costs at most O_M(W+1) per call. `PacketRows.make` records this width and a function `atPos` for tokens. The cost of evaluating that function remains to be counted.

### 4. Direct evaluation of the position functions

[Ports.lean](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/Ports.lean) is the potentially expensive part. `sample` reads four entries by `Vertical.column`, which uses list indexing with a default blank. One index lookup can be performed by a walk down the list, including any length check, in O(W+1). [Automaton.lean](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/Automaton.lean) has a finite deterministic step. The initial state uses a bounded number of table accesses.

For any prefix length i used here, let T(i) bound the cost of `scanAt` on already formed tracks. Its underlying `trace` binds the previous state once, samples one column and either takes the finite transition or returns that previous state. For a constant A_M,

    T(0) ≤ A_M
    T(i+1) ≤ T(i) + A_M · (W+1).

All queries have i ≤ W+1, including the suffix positions. Hence T(i) ≤ A_M · (1+i(W+1)). In particular, each invocation takes O_M((W+1)²). The fallback of `Option.getD` reuses that previous state. There is only one recursive call at each level.

[DecodePackets.token](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/DecodePackets.lean) tests the shape against the count, reads `cellAt` and obtains two states at i−1 and i, with truncated subtraction. The function `SlotHistory.single` can request the opposite row's `outgoing` link at i or i−1. `outgoing` consults `after`, which either uses one `scanAt` or returns a fixed suffix port. There is no call from this scan back to another token. The second header `firstD` uses `outgoingB` at index zero, with no further guess chain.

A token may retain a guess function. Applying that function need not be constant time under direct evaluation. Each map over the K keys in `slotsA` or `slotsB` makes a bounded number of calls per key. Each call reaches at most one further prefix scan by the preceding paragraph. Thus evaluating a bounded number of tokens **including every use of their guesses during packet formation** costs O_M((W+1)²). The cost includes any repeated counts and direct cell lookups. Once the label data and guesses have been evaluated, expanding the signed packet uses a fixed number of signs bounded solely in terms of M.

### 5. Assembly and serialization

[PacketHistory.items](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/PacketHistory.lean) performs a `filterMap` over `List.range W`. At each index it tests the next-position bound, the role of the token and the final-pair exclusion. If retained, the index emits one packet using two adjacent tokens. The predicate and result together call `atPos` only a bounded number of times. Even if each occurrence is recomputed, the W candidates and the packet expansions of `opening` take at most O_M(W(W+1)²) time. The final two positions used in `firstEnd` and the one `firstD` header add only O_M((W+1)²).

Each retained packet contributes a bounded word including its k initial negatives. The length of the opening is therefore O_M(W+1). A right-associated concatenation copies each short left operand once. Even copying a growing prefix on every concatenation would cost at most O_M((W+1)²). The other appends around the opening are a fixed number of operations on lists of length O_M(W+1).

The program's launch count is the number of negatives in `firstPart`. The unpadded launch is exactly `firstPart ++ secondPart` by `Encoding.rest_eq`. Computing the count is one traversal, and writing that many plain positives is linear in W+1. Evaluating both the counted first part and the separately spelled `rest` can duplicate the opening computation a fixed number of times. The predicates `ordinary` and `final` in the program record are logical fields. No search through their existential witnesses occurs in `seed`.

[Launch.start](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/Launch.lean) and [Build.lean](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/Build.lean) finish the task. Coding one sign has bounded cost, including every possible tower. `Build` is a left fold in which `Push(u,b) = G3.E(G3.M(u,b))` wraps u once and adds a bounded number of constructors for an ordinary instruction. The launch writer is included once as the initial value of the menu's right fold. Each fixed site adds one pair and one fixed writer. The reserve includes the bracketed menu once. Its other instructions, the terminal expansion, the base and the initial application are fixed. No call in these folds reduces the tree being constructed.

The term-building phase uses O_M(W+1) operations. Printing in prefix order visits each tree occurrence once. Its length is O_M(N+1) by `G3.SizeBound.seed_nodes`, or by counting the single use of the growing argument at each wrap. Combining the phases gives the direct cubic upper bound, including for empty input stacks.

### 6. A sequential construction with the same output

A separate deterministic multitape implementation can avoid the repeated linked-list queries. The following argument specifies how to produce exactly the same signs in the same order. Each tape cell stores a letter of a fixed finite alphabet.

1. Copy the two input words onto separate tapes with their heads first. Traverse them together, writing one tally per position until both end. This gives h. Append seven tallies, extend to twelve if necessary, and add one more if the result is odd. This gives a tape of W tallies. The minimum and parity tests use finite control. The tracks for widths W and W+1 can now be written in order, inserting the absent-symbol value for blanks. The header and two implicit suffix positions are distinguishable by fixed boundary markers.
2. Traverse the four tracks of each row together. Record the initial scan state, then for every column record the same update with fallback as `trace`. At the right edge supply blank columns as needed for the last two token queries. Induction on i gives exactly `scanAt M row i` before update i. The initial cell for a header uses index zero because subtraction saturates. Record each port using the count boundary and the same finite cases as `after`. Each record has fixed size. A constant amount of lookahead or a separate marking pass distinguishes the last few positions.
3. Traverse the rows' records in tandem. Current and previous records supply all the state and cell arguments used by `token`, including the opposite row's link for the two possible colors. The role parity is a single bit. A neighboring pair of records determines each `items` decision and the exact packet to emit. Retain the last pair for `firstEnd`, and the second row's header for `secondPart`. All slot and packet calculations on these records are finite functions. Use the original enumeration order, including duplicate entries. This gives the words of the definitions by the prefix-state identity in step 2.
4. Write `firstPart` and `secondPart` in order to a tape, tallying one mark for each negative through the end of the first part only. Emit the plain positive padding from this tally and then copy both parts. This gives the precise launch even when the number of padding signs depends on the input.
5. For fixed M the rest of the tree is a fixed one-hole context around `Build (codes launch)`. In prefix notation the expression for `Push(u,b)` has a fixed prefix L before u and a suffix R(b) after it. There is just one occurrence of u, and b is after u. For instructions b₁,…,bⱼ the printed fold is therefore

       Lʲ  print(G)  R(b₁) … R(bⱼ).

   This identity follows by induction on the fold. Emit one L per launch instruction on a first pass, then print G and emit the suffixes on a second pass in the same instruction order. Print the fixed context on the two sides. This writes every symbol of the unshared output.

There are a fixed number of scans and rewinds over tapes of length O_M(N+1). Fixed finite functions can be tabulated before processing the input, or evaluated with a fixed worst-case cost on their finite domains. Thus the sequential bound is linear in N+1, including all tally operations and output symbols. It is an alternative evaluation of the specified encoding. The direct list bound makes no assumption that the Lean compiler performs these transformations.

### 7. Fixed tape-machine source

For the additional interface in [TapeSource.lean](https://github.com/Boris-Tumarkin/s-combinator-tape/blob/f7decfaa4f837b590557a36237ed08ac1db4d5e4/supplement-2/lean-g3/G3/TapeSource.lean), fix the tape machine first. Its compiled control modes are enumerated over finite states and symbols. Even the list searches in `code` and `mode` then have a constant bound. `encode (input m w)` uses the ready control, an empty left stack and the word w as the right stack. The Lean theorem `input_size` gives N = length(w). Both bounds above therefore apply to this input convention. They make no uniform efficiency claim as the transition table grows and impose no bound on the represented machine's running time.

