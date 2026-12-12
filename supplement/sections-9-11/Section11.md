# 11. Two control systems

**Proposition A.** Leaf splitting has decidable regular reachability under either of the orders below for deterministic bottom-up automata on finite ordered binary trees with one leaf symbol, including the initial tree at time zero. Wen's controller and a passive observer have different powers.

## 11.1 Leaf splitting

Write n for the number of nodes of the input tree, m for the number of states of a total deterministic automaton, d for its binary transition, q for its leaf state and F for the accepting set. Costs below assume unit-cost explicit table lookups.

Under a single-site split, one leaf becomes two sibling leaves. The finite reducts are exactly all independent substitutions of finite trees at the original leaves. Each split preserves that description. Conversely the root split followed by the two independent subtree constructions builds every desired replacement.

Compute the least set R containing q and closed under d. It is exact by structural induction in one direction, and by attaching two witness trees for each new state in the other. Assign R at each input leaf. At an internal node take all d(p,r) with p and r ranging over its children's sets. The root set meets F exactly when a reduct is accepted. A work list processes each ordered pair of newly available states at most twice. This gives O(m²) for the closure and O(nm²) overall. A straightforward repeated scan is polynomial as well.

For parallel splitting the common tree substituted into every leaf after j ticks is the complete tree of depth j. Its state c starts at q and updates to d(c,c). The input with this one replacement state can be evaluated in O(n) time. Among the first m+1 values of c two coincide, and the sequence then cycles. Thus testing j=0 through m−1 suffices, in O(nm) time. The bound is sharp for a single starting leaf if the diagonal transition walks through m distinct states before settling, with only the last accepting.

These algorithms also prove the proposed corollary for any total computable encoding. The polynomial bounds concern the encoded tree, not the time or output size of an arbitrary encoder.

I reran the supplied control_experiment.py with its defaults. It reported 428 automata, 5,564 comparisons and zero mismatches. Its cap of 12 leaves suffices for that finite test. The closure can acquire new states for at most m−1 stages, with witness sizes at most doubling at each stage, so three starting leaves need at most 3·2² leaves for m≤3.

## 11.2 A rule that copies, rotates and retains nested data

Here is a second control with exactly the S left-hand side. Use ordinary binary application and abbreviate S a b c by R(a,b,c). The comparison rule is

    R(a,b,c) → R(a,b,c) R(b,c,a).

It copies each operand, moves their positions and allows arbitrarily nested interactions with work in their descendants. For this rule the set of states reachable by arbitrary rewriting is computable in polynomial time. Reachability under parallel innermost ticks is also decidable.

**Arbitrary order.** Count arguments along the left spine. A root is a redex exactly at count three. At a non-redex application, descendant steps off the spine preserve the count. A contraction on the spine increases it by one, and is possible strictly below that root only when the root already has at least four arguments. So a non-redex root can never become a redex. It suffices there to combine the independently reachable child states.

At an initial redex let A,B,C be the reachable state sets of a,b,c, computed recursively on smaller inputs. Let D(X,Y) be the pointwise set image under d. For rotations i=0,1,2 let Bᵢ be the set of states of the uncontracted redex obtained by combining the three rotated sets with the leaf state of S. In particular B₀=D(D(D({q},A),B),C). Solve the simultaneous least fixed point

    Vᵢ = Bᵢ ∪ D(Vᵢ,V_(i+1 mod 3)).

Return V₀. To justify the second summand, if the first root step was delayed, do it immediately instead. Repeat the earlier work separately inside both copies of each operand. This yields the same first contractum. After that step the parent has four arguments and can never fire again. Thus the two copies can develop independently. Conversely each finite derivation in the least fixed point unfolds into just such a reduction. Induction on the number of root splits and their descendants proves equality. At most 3m states are inserted per redex. Even repeated pair scans give O(nm³) time when the base sets are computed once per position.

**Parallel innermost.** Mark the initial innermost redexes. Each is replaced by a permanent application of two innermost redexes on the same normal operands in different orders. This prevents every waiting ancestor from becoming innermost. Each marked site therefore evolves independently. An original site has a triple of states for its three rotations. If that triple is (x,y,z) at time j, it becomes

    (d(x,y), d(y,z), d(z,x))

at j+1. Starting at the original rotations' states is correct by induction on j. For k marked sites the joint orbit has at most m^(3k) states. Evaluate the unchanged outer tree for each joint state until repetition. The time bound may be exponential. For k=0 the input is unchanged.

The executable rotation.py compares eight explicit parallel snapshots and checks inclusion of the states reached by up to four individual steps for 360 automaton/input combinations. These bounded checks illustrate the proof. They do not establish completeness of the asynchronous algorithm.

## 11.3 Scope of the comparison

[Wen's public description](https://community.wolfram.com/t/pure-s-combinator-challenge-constructive-lean-4-proofs-package-open-questions-5-7-10-31-and-catalan-phase-transitions/28682) reports universality of leaf splitting with a finite controller that restarts at the root to select the next rewrite. A controller that chooses positions can keep a computation on one prescribed path even when unconstrained existence admits shortcuts. Our experiments ask about existential reachability with no such selection and about a fixed synchronous order. Thus they neither refute Wen's claim nor show that a particular controller performs every part of its computation. I verified the public description, not the precise theorem number in the brief's archival reference.

These controls rule out replacing pure S by either comparison system while preserving an undecidable fixed regular reachability test with a computable input map. They do not rule out replacing S by a branching two-stack store, which already has unbounded memory. Theorem 3 addresses that issue by changing the observer and the encoding.
