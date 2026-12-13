# Compiler and verification guide

Use Python 3.10 or later from the crossing folder. To repeat the finite checks with assertions enabled, run the command below. The six programs take no input.

    python -B reproduce.py

The original standard output is in results.txt. The review rerun is in
[retest.txt](retest.txt). No previous package or third-party module is
needed. The separate [Lean proofs](../lean-g3/README.md) and
[small-run replay](../small-run/README.md) have their own entry points.

From the **parent** of this folder, run the additional review checks with

    python -B origin_test.py
    python -B raw_walk.py small-run
    python -B raw_walk.py one-step

The first command checks artificial mixed pairs without an ancestry restriction. The next two replay the small S schedules and check the address walk on the resulting trees. The [nine-row example](../one-step/README.md) includes a real control transition to halt. The scripts use the short locks supplied with these examples. None of the three tests is a substitute for the all-branch argument in [Trace](Trace.md).

## 1. One machine

The compiler uses 0-based stack numbers. Symbols are integers from 1 to the specified alphabet size. The first branch is for the empty case and the others are for successive symbols. A branch is the target state and the tuple replacing the top. The first state is 0 and the halt state is the number of nonhalting states. An input is the triple of state, left stack and right stack. The first element of a stack is its top.

    from compiler import Compiler
    from signs import detector
    from read import occurrences, output, table

    C = Compiler(2, [
        (0, [(1, ()), (0, ()), (0, ())]),
        (1, [(2, (1,)), (2, (2,1)), (2, (1,2))]),
    ])
    initial = (0, (1,2), (1,))
    words, terminal, launch, d = C.components(initial)
    print(C.rails.slots, C.rails.k, d)
    print(next(words).length, terminal.length, launch.length)
    print(detector())

This machine pops stack 0 until empty, moves to state 1 and pushes on stack 1. It stops in state 2 with stacks () and (2,1). The event tags are 12, 13, 11, 15, 10 in machine order. Reduction may discover the corresponding certificates in another order.

## 2. Representation and cost

[compiler.py](compiler.py) constructs the finite automaton and slot table, the literal start and the terminal. The method palette() enumerates legal packet templates with both guesses. No future configuration is supplied. The helpers step() and row() are also useful to build test fixtures. The encoder uses row() only for the two initial holds and never calls step() to find the length of a halting computation.

The vertical test uses rectangles of forbidden pairs as in [Theorem](Theorem.md) §3. Data slots identify the A transition's row kind, position, control or column data and mark. They exclude incompatible B transitions by the phase, position and prediction rules. A link slot requires the guess inside B's pair to equal the incoming state of A for A's color. A guess slot tests the guess inside A's pair against the outgoing state of B for B's color. End is a distinct possible guess. Separate B data slots carry no negative on A. They make both sides independently readable.

[signs.py](signs.py) implements the exact words of [Rails](../arithmetic/Rails.md) and the pure S constructors of [Supply](../paired/Supply.md). For a compact representation use C.components(initial). The ordinary packet family is a generator, the other two words are reusable and every word exposes its exact length and negative count. The field d is the reserve depth. These objects specify one finite tree. No list of chosen packets is an input.

The prefix syntax uses an uppercase S for a leaf and the backtick character for binary application. The detector adds * for one arbitrary subtree. C.tree(initial) streams the prefix encoding as text chunks. C.compressed(initial) yields a stream of (unit, repetition count) pairs with the same expansion. Avoid joining these streams into a string. Even a single launch in the example is 115,290,373,947 signs. The complete instruction list can be much larger. The examples verify exact compressed sizes and structure. They do not claim a practical run time for the universal simulation.

## 3. Observation and output

[read.py](read.py) takes a function children returning None for S or a pair of child nodes for application. The only halting query on a finite tree root is

    any(True for hit in occurrences(root, children))

For a matching subtree, the following returns its header and the successive old and predicted columns on a reached tree.

    for hit in occurrences(root, children):
        for row_kind, position, old, predicted, mark in output(hit, children, table(C)):
            print(position, old, predicted)

The raw match needs no machine data. The decoder table is fixed at compilation. A decoder only walks LRR from the root of the hit, RR per sign, and RLR at a nonterminal saved base. Sign classification uses bounded inspection of the left field. For compressed test representations the optional advance function implements a repeated RR walk. Production decoding on ordinary trees needs no such argument.

## 4. What the six programs check

| Program | Scope |
|---|---|
| [locks.py](locks.py) | Exhaustive finite lock certificate and 349,313 local reading states. |
| [rails.py](../arithmetic/rails.py) | Row positions and joins, full-scale inequalities and a 38,113-sign scaled example with deliberately broken variants. |
| [supply.py](../paired/supply.py) | Individual innermost reductions for reserves, deliveries, writing, launch and a shortened marker test. |
| [double.py](../paired/double.py) | Literal reduction through two visits to one marked block and the two-grant variant, with shortened verification words. |
| [signs.py](signs.py) | Equality with a direct small S construction, compressed word layouts and prefix arity. |
| [events.py](events.py) | Raw matcher on an actual small S reduct, direct comparisons of 675 stack updates, wrong-top and join checks, and decoding compressed fixtures for five successive event rows. |

The event fixtures use reference rows to exercise the decoder at
full word lengths. The additional small run replays a specialized
halting instance in pure S. Neither experiment substitutes for
the unbounded proof. In Lean the finite lock property is a theorem
with a checked proof term. Its auxiliary evaluation is optional.
The formal compiler enumerates the finite legal packet alphabet
directly. The Python compiler can filter unreachable entries.
The project contains no formal assertion equating the two
implementations.
