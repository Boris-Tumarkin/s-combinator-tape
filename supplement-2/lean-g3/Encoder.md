# Time to construct the actual seed

Fix a finite transition table M, its state and symbol bounds m and n, and the literal S encoding in [Compiler.lean](G3/Compiler.lean). Let x be an initial control and two stacks, given as lists with the top first. Put

    N = length(x.left) + length(x.right).

**Claim.** There are constants depending only on M such that the following upper bounds hold, including the time to print the entire unshared tree `G3.Encoding.seed M x` in prefix notation.

| Evaluation | Time |
|---|---|
| Direct evaluation of the list definitions, allowing repeated prefix scans | O_M((N+1)³) elementary operations |
| Sequential construction of the identical prefix expression | O_M(N+1) steps on a fixed deterministic multitape machine |

The second bound also gives an explicit polynomial time construction without unit-cost arithmetic on unbounded indices. These are manual algorithmic bounds. [SizeBound.lean](G3/SizeBound.lean) proves the related output-size estimate in Lean. The argument here counts the work needed to obtain the output, including computations that emit no symbol.

## 1. Data and evaluation model

The input consists of one finite control symbol and two strings over a fixed finite alphabet with separators. A transition table gives `select` for each control and `rule` for each control and optional top symbol. [Orbit.Machine](G3/Orbit.lean) uses functions on those finite domains. For this claim they are represented by the finite lists of their values. A linear search of such a table is already a constant in N. Each replacement has length at most two and at most one on empty input. This convention excludes charging an arbitrary user program implementing a table lookup as a unit-cost oracle.

In the direct bound, count constructor inspection, pointer access, allocation of a bounded record or one list or tree node, a finite table operation, and arithmetic on word-sized counters as elementary operations. The word size can hold a pointer or counter of O_M(log(N+2)) bits. Input-dependent arithmetic consists of index increments, bounded offsets, addition, truncated subtraction, comparisons, maxima, and parity or phase modulo a fixed number. List spines are linked. Indexing, counting or obtaining the length of a list may take time proportional to its length. A constructor can retain a pointer to its argument. Printing still visits every occurrence even if some subterms are shared.

Use ordinary strict evaluation with locally bound values computed once per invocation, in particular the recursive result bound by `let t` in `trace`. A closure can be applied repeatedly. No memoization of past calls to a position function is assumed for the direct bound. We count the operations of the executable definitions after proof erasure. The cost of checking the Lean development, kernel normalization of an expanded example and any subsequent S reduction are outside the construction.

## 2. Work independent of the stacks

[JoinSlots.lean](G3/JoinSlots.lean) and [Palette.lean](G3/Palette.lean) give explicit finite enumerations. The control state of a row automaton has a counter in Fin 10, parity in Fin 2, a blank flag and two finite cursors. A pair of color guesses is represented by its two possible values. No row-length counter or complete input tape is in a key, a port or an enumerated token. The packet enumeration is a finite product of two token sets and one optional token set. Its `Allowed` filter uses the fixed table, finite automaton checks, equality of finite data, and comparisons at the two Boolean colors.

Write K for the length of `Table.entries` at `Vertical.Key m n`. The encoder takes

    b = 6000 + 6001 · (K+1)
    k = 100 · (b+100)
    g = k−7,   d = g+2,   r = 3043+b.

These are the constants of the Lean encoder. Its three locks, all slot tables, the variable palette, each ordinary packet, the terminal, their writer padding lengths and all event towers depend only on M and its alphabet bounds. In particular `Machine.tag` uses only a finite control and optional symbol. The three variable packet forms and separate terminal form have fixed repetition counts once the labels are supplied. Enumerating, filtering and expanding these fixed lists is a finite cost C_M. It can be paid afresh on each input. Even recomputing a fixed table a bounded number of times per token is covered below. These constants can be very large.

## 3. Which physical rows are computed

Let h be the larger stack length. [CheckedRows.lean](G3/CheckedRows.lean) defines

    v = max(12, 7+h),    W = v + v mod 2.

Thus W is even and 12 ≤ W ≤ N+13. The two stack lengths cost O(N+1). The only input rows needed by [Physical.lean](G3/Physical.lean) are `SlotHistory.first M x` and `SlotHistory.second M x`. They are obtained by [SlotHistory.lean](G3/SlotHistory.lean) and [MachineRow.lean](G3/MachineRow.lean) from the initial row and one `later` operation.

The first row has kind I, phase 1 and its initial flag set. The second has kind S, phase 2 and its initial flag clear. In `Orbit.advance`, the condition for advancing the configuration is phase 1 with the initial flag clear. The first row, the move to the second row and that row's prediction all retain x. Evaluating the top-symbol claims involves only the finite side selection and a stack head. Even a general call to `Machine.step` would prepend at most two symbols to an existing tail. There is no simulation up to a stopping time in this part of the encoder.

For row width w, `Raw.emit` builds tracks of length w−3 for old and predicted data. [Horizontal.pad](G3/Horizontal.lean) maps the stack to present symbols, measures its length and appends the required number of blanks. Both stacks fit since w is W or W+1 and h ≤ W−7. There are four such tracks per row. Each call to `emit` costs O_M(W+1). Recomputing `Raw.count`, forming `Raw.row`, or decoding its projected tapes by `filterMap` also costs at most O_M(W+1) per call. `PacketRows.make` records this width and a function `atPos` for tokens. The cost of evaluating that function remains to be counted.

## 4. Direct evaluation of the position functions

[Ports.lean](G3/Ports.lean) is the potentially expensive part. `sample` reads four entries by `Vertical.column`, which uses list indexing with a default blank. One index lookup can be performed by a walk down the list, including any length check, in O(W+1). [Automaton.lean](G3/Automaton.lean) has a finite deterministic step. The initial state uses a bounded number of table accesses.

For any prefix length i used here, let T(i) bound the cost of `scanAt` on already formed tracks. Its underlying `trace` binds the previous state once, samples one column and either takes the finite transition or returns that previous state. For a constant A_M,

    T(0) ≤ A_M
    T(i+1) ≤ T(i) + A_M · (W+1).

All queries have i ≤ W+1, including the suffix positions. Hence T(i) ≤ A_M · (1+i(W+1)). In particular, each invocation takes O_M((W+1)²). The fallback of `Option.getD` reuses that previous state. There is only one recursive call at each level.

[DecodePackets.token](G3/DecodePackets.lean) tests the shape against the count, reads `cellAt` and obtains two states at i−1 and i, with truncated subtraction. The function `SlotHistory.single` can request the opposite row's `outgoing` link at i or i−1. `outgoing` consults `after`, which either uses one `scanAt` or returns a fixed suffix port. There is no call from this scan back to another token. The second header `firstD` uses `outgoingB` at index zero, with no further guess chain.

A token may retain a guess function. Applying that function need not be constant time under direct evaluation. Each map over the K keys in `slotsA` or `slotsB` makes a bounded number of calls per key. Each call reaches at most one further prefix scan by the preceding paragraph. Thus evaluating a bounded number of tokens **including every use of their guesses during packet formation** costs O_M((W+1)²). The cost includes any repeated counts and direct cell lookups. Once the label data and guesses have been evaluated, expanding the signed packet uses a fixed number of signs bounded solely in terms of M.

## 5. Assembly and serialization

[PacketHistory.items](G3/PacketHistory.lean) performs a `filterMap` over `List.range W`. At each index it tests the next-position bound, the role of the token and the final-pair exclusion. If retained, the index emits one packet using two adjacent tokens. The predicate and result together call `atPos` only a bounded number of times. Even if each occurrence is recomputed, the W candidates and the packet expansions of `opening` take at most O_M(W(W+1)²) time. The final two positions used in `firstEnd` and the one `firstD` header add only O_M((W+1)²).

Each retained packet contributes a bounded word including its k initial negatives. The length of the opening is therefore O_M(W+1). A right-associated concatenation copies each short left operand once. Even copying a growing prefix on every concatenation would cost at most O_M((W+1)²). The other appends around the opening are a fixed number of operations on lists of length O_M(W+1).

The program's launch count is the number of negatives in `firstPart`. The unpadded launch is exactly `firstPart ++ secondPart` by `Encoding.rest_eq`. Computing the count is one traversal, and writing that many plain positives is linear in W+1. Evaluating both the counted first part and the separately spelled `rest` can duplicate the opening computation a fixed number of times. The predicates `ordinary` and `final` in the program record are logical fields. No search through their existential witnesses occurs in `seed`.

[Launch.start](G3/Launch.lean) and [Build.lean](G3/Build.lean) finish the task. Coding one sign has bounded cost, including every possible tower. `Build` is a left fold in which `Push(u,b) = G3.E(G3.M(u,b))` wraps u once and adds a bounded number of constructors for an ordinary instruction. The launch writer is included once as the initial value of the menu's right fold. Each fixed site adds one pair and one fixed writer. The reserve includes the bracketed menu once. Its other instructions, the terminal expansion, the base and the initial application are fixed. No call in these folds reduces the tree being constructed.

The term-building phase uses O_M(W+1) operations. Printing in prefix order visits each tree occurrence once. Its length is O_M(N+1) by `G3.SizeBound.seed_nodes`, or by counting the single use of the growing argument at each wrap. Combining the phases gives the direct cubic upper bound, including for empty input stacks.

## 6. A sequential construction with the same output

A separate deterministic multitape implementation can avoid the repeated linked-list queries. The following argument specifies how to produce exactly the same signs in the same order. Each tape cell stores a letter of a fixed finite alphabet.

1. Copy the two input words onto separate tapes with their heads first. Traverse them together, writing one tally per position until both end. This gives h. Append seven tallies, extend to twelve if necessary, and add one more if the result is odd. This gives a tape of W tallies. The minimum and parity tests use finite control. The tracks for widths W and W+1 can now be written in order, inserting the absent-symbol value for blanks. The header and two implicit suffix positions are distinguishable by fixed boundary markers.
2. Traverse the four tracks of each row together. Record the initial scan state, then for every column record the same update with fallback as `trace`. At the right edge supply blank columns as needed for the last two token queries. Induction on i gives exactly `scanAt M row i` before update i. The initial cell for a header uses index zero because subtraction saturates. Record each port using the count boundary and the same finite cases as `after`. Each record has fixed size. A constant amount of lookahead or a separate marking pass distinguishes the last few positions.
3. Traverse the rows' records in tandem. Current and previous records supply all the state and cell arguments used by `token`, including the opposite row's link for the two possible colors. The role parity is a single bit. A neighboring pair of records determines each `items` decision and the exact packet to emit. Retain the last pair for `firstEnd`, and the second row's header for `secondPart`. All slot and packet calculations on these records are finite functions. Use the original enumeration order, including duplicate entries. This gives the words of the definitions by the prefix-state identity in step 2.
4. Write `firstPart` and `secondPart` in order to a tape, tallying one mark for each negative through the end of the first part only. Emit the plain positive padding from this tally and then copy both parts. This gives the precise launch even when the number of padding signs depends on the input.
5. For fixed M the rest of the tree is a fixed one-hole context around `Build (codes launch)`. In prefix notation the expression for `Push(u,b)` has a fixed prefix L before u and a suffix R(b) after it. There is just one occurrence of u, and b is after u. For instructions b₁,…,bⱼ the printed fold is therefore

       Lʲ  print(G)  R(b₁) … R(bⱼ).

   This identity follows by induction on the fold. Emit one L per launch instruction on a first pass, then print G and emit the suffixes on a second pass in the same instruction order. Print the fixed context on the two sides. This writes every symbol of the unshared output.

There are a fixed number of scans and rewinds over tapes of length O_M(N+1). Fixed finite functions can be tabulated before processing the input, or evaluated with a fixed worst-case cost on their finite domains. Thus the sequential bound is linear in N+1, including all tally operations and output symbols. It is an alternative evaluation of the specified encoding. The direct list bound makes no assumption that the Lean compiler performs these transformations.

## 7. Fixed tape-machine source

For the additional interface in [TapeSource.lean](G3/TapeSource.lean), fix the tape machine first. Its compiled control modes are enumerated over finite states and symbols. Even the list searches in `code` and `mode` then have a constant bound. `encode (input m w)` uses the ready control, an empty left stack and the word w as the right stack. The Lean theorem `input_size` gives N = length(w). Both bounds above therefore apply to this input convention. They make no uniform efficiency claim as the transition table grows and impose no bound on the represented machine's running time.

