# G3 · A local observation of halting in pure S

This separate research note gives a proposed proof, a compiler and reproducible checks. The earlier manuscripts and Revision 4 are unchanged.

**Claim.** For one fixed binary pattern with two unrestricted holes, it is undecidable whether any innermost history of a closed S tree ever contains the pattern. When the encoded machine halts, every fair innermost schedule encounters the pattern, including parallel ticks. A fixed walk from that occurrence recovers the output. A stronger version reports top-of-stack transitions, with the old and new stacks, by designated tagged calls.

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

All programs use the standard library. The folder contains both Markdown sources and a linked HTML edition. The proof of the unbounded result is mathematical. It has not been formalized in a proof assistant. The literal reduction tests use smaller words. The full-size machine checks use compressed representations and do not reduce an entire universal seed to a halt.
