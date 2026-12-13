# G3 · A local observation of halting in pure S

The [main paper](../Paper.md) gives the deterministic emulation theorem. [Emulation.lean](../lean-g3/G3/Emulation.lean) proves exact output for two-way tape machines. This chapter introduces the underlying stack reduction and lists the construction appendices.

**Fixed-pattern halting.** The theorem
`G3.Encoding.fixed_pattern` in [Halting.lean](../lean-g3/G3/Halting.lean)
quantifies the machine and its input. It proves that the initial
pure S tree has just one redex and that halting is equivalent to
a hit on some individual innermost history, on every fair
innermost schedule and on some parallel tick. The usual undecidability
of two-stack halting gives the undecidability consequence.

[Verification report](../lean-g3/README.md) · [Changes by review item](../CHANGES.md) · [Small literal run](../small-run/README.md) · [One transition to halt](../one-step/README.md)

**Review item 12.** Two independently selected fields can give a false success at the sign level. [Supply §5.5](../paired/Supply.md) records exactly which field survives a payment. [Trace §3](Trace.md) shows how that record forces the earlier comparison. [FullPayment.lean](../lean-g3/G3/FullPayment.lean) proves the artificial success and enforces the three possible sources of a paired exit. The [targeted test](../origin_test.py) reproduces the issue at three sizes.

[RunOutput](../lean-g3/G3/RunOutput.lean) recovers the old and next stack configurations from the actual left hole of each matching subtree. The executable [walk](../lean-g3/G3/ExactWalk.lean) handles inert wrappers. The final reader is independent of the input width. The timestamps for the separate full trace use that width.

Use the single rule S x y z → (x z)(y z) on normal operands. Write P(x,y)=S x y, [x]=S x and Tᵢ for S with i brackets. The halt test is just a search for this subtree.

    G = P([S],[S])       O = P([P([G],[G])],S)
    A = P(O,T₁₀)         B = P(O,T₉)
    P([A],[*]) · P(B,[*])

No other part of the tree is inspected to decide a hit. The two holes have no relation to one another.

## How the construction works

One seed can propose arbitrarily long finite lists of records. Two readings of the same list check successive rows of a computation. Reaching a marked sign opposite the terminal sign creates a literal S redex. The main difficulty is excluding a different origin for either reading. The proof covers the compiler's unused branches, accidental starts in a partially written word, and the raw intermediate syntax visible between any two contractions.

At a cut between packets, an internal pair in the opposite row has two candidate positive runs. The length of the payment and the intervening lock force exactly which one is used. This forces adjacent cells to agree about which horizontal state they are checking. Without the two choices being tied in this way, the two cells could use different phase guesses.

The result implements correct event selection through internal verification of candidate histories. Wrong proposals can exist inside the construction. A designated event can only report a true transition. Discovery order is unrestricted and a call need not generate the next call directly. The note makes no assertion about arbitrary outermost contractions or persistent matches.

## Reading the proof

1. [Theorem](Theorem.md) states the result, specifies the stack-machine reduction and proves the event and decoding claims.
2. [Local](../paired/Local.md) derives the exact reduction table and proves when unused branches cannot return.
3. [Supply](../paired/Supply.md) gives the seed, construction routes, all-branches invariant, provenance of a full payment and the output address.
4. [Marker](Marker.md) rules out a counterfeit observation even in a partially reduced parent application.
5. [Locks](Locks.md) gives the finite certificate and proves synchronization through a token.
6. [Rails](../arithmetic/Rails.md) specifies the sign words, validates the row comparisons and excludes starts at a packet's own continuation.
7. [Trace](Trace.md) joins the S calculation to the two readings for arbitrary histories. This is the central soundness argument.

## Compiler and checks

The [implementation guide](Guide.md) explains how to run the code, what the finite checks establish, and the scale of the trees. From this folder run the following with Python 3.10 or later and assertions enabled.

    python -B reproduce.py

The six original tests use the standard library. Their rerun is
recorded in [retest.txt](retest.txt). The [small instance](../small-run/README.md)
adds a replayable path to a literal halt match using a specialized
table and shorter locks. The large universal encoding is checked
by proof. The full-scale Python fixtures remain compressed.

This is a separate emulation edition. The earlier archive and Revision 4
are unchanged.
