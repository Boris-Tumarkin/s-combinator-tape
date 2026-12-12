# A tape in pure S reduction

**A proposed solution to the Wolfram S Combinator Challenge**  
Boris Tumarkin · atikot@gmail.com · 12 December 2026 · version 1.3  
Prepared with two AI systems. Section 8 states who did what.  
I thank my father, Dr. Yuri Tumarkin, an applied mathematician (PhD, Institute of Chemical Physics, Moscow), for reading the paper.  
Theorem 2 is machine-checked in Lean 4. Theorem 1 is machine-checked except for two properties: that the tree test is effectively constructible, and that the output reading as a whole is finite-state. Its output part is checked for the reader defined in Appendix A. Section 8 states the limits of that check.  
Paper, programs, Wolfram Language package and Lean files: <https://github.com/Boris-Tumarkin/s-combinator-tape>  
The same repository holds a supplement with further results, which are not machine-checked. Section 8 lists them.

## Abstract

There is a fixed regular tree language H and a linear-size encoding E of words into closed S terms such that

    { w | some parallel-innermost iterate of E(w) belongs to H }

is recursively enumerable complete under many-one reductions. Moreover every deterministic Turing transducer admits a finite-state reading of its successive transitions and output from these trees. Each finite prefix eventually appears. A single snapshot suffices and the reading never reports a spurious step. No readout is fed back into reduction. The same theorem holds for every fair sequential innermost evaluation, and false positives are impossible even on unfair innermost prefixes.

The construction grows a tree of possible tape operations. Two components of a stored value point to older versions of the tape. A pop follows one of those components. A push uses the copy of the argument made by S. In particular, a read after arbitrarily many intervening operations recovers the written symbol. A finite automaton selects a history consistent with the finite transition table of a machine. Fixing a universal machine fixes the automaton once and for all.

**A second result concerns unrestricted rewriting.** With the same encoding and a second fixed regular tree language, existence of an accepting reduct under arbitrary S contractions is also recursively enumerable complete. Soundness holds for every finite reduction. Completeness here is existential. The two tests serve different purposes.

## 1. Model and theorem

Terms are binary trees over one leaf S. Juxtaposition associates to the left. The only rewrite is

    S a b c  →  (a c)(b c).

A redex is innermost if its proper subterms are normal. A parallel tick contracts all currently innermost redexes. A sequential innermost schedule is fair if every enabled innermost redex eventually fires.

**Theorem 1.** For each finite tape alphabet with a blank there is an encoding E depending only on the alphabet. For every deterministic Turing machine over that alphabet with output on transitions there is an effectively constructible regular tree test for reaching its halt state and a finite-state path reading for its output. On any finite innermost reduct of E(w) the decoded trace is a prefix of the machine's trace on w. On any fair innermost evolution every finite machine prefix is eventually decoded and stays decoded. The entire output on halting is then available. In particular these statements hold for the deterministic parallel ticks.

Only raw S syntax is observable. A constant number of Boolean flags per node for a fixed machine suffices. Neither the tick number nor any earlier tree nor any pointer equality is available. There is no program-specific redex order.

### Related work and the decision problem

Waldmann proved decidability of normalization in [Normalization of S-Terms is Decidable (1998)](https://doi.org/10.1007/BFb0052367). [The Combinator S (2000)](https://doi.org/10.1006/inco.2000.2874) gives a regular tree grammar for the normalizing terms. Waldmann's top-termination theorem for finite S terms, from his 1998 thesis of the same title, rules out infinitely many contractions at the root of one reduction. Barendregt, Endrullis, Klop and Waldmann state this theorem (Theorem 29), the unique possibly infinite normal form under fair general reduction (Appendix A.5) and the open word problem (Question 30) in [Dance of the Starlings (2017)](https://www.cs.ru.nl/~henk/BEKW.pdf). These numbers are those of the linked preprint. Fairness among innermost redexes alone can leave an outer redex permanently blocked. Our observations take place in finite trees at progressively deeper positions. Each initial P·X already fails by Lemma 1, so even a perfect normalization test gives the same answer for every input here.

[Vatan (2022)](https://arxiv.org/abs/2210.12893), On Universality of the S Combinator, proves that no S term acts as the identity, hence that K is not expressible from S, and presents this as a negative answer. That statement is about combinatory completeness. It is compatible with the present result, which expresses neither K nor the identity. Our construction has no operation for erasing an arbitrary argument. An arm skipped by the reader is still present in the term. The notion of universality used here is the detection-and-output one of the announcement, discussed in Section 6. [Nakano and Iwami (2024)](https://arxiv.org/abs/2406.14305) use tree automata to establish nontermination for non-erasing single-combinator calculi. Here an automaton recognizes a tape history in an individual reduct. The undecidable quantifier is whether that regular test ever succeeds.

**Concurrent claims.** Three recent preprints claim universality of S when a designed finite controller chooses the reduction path. None is peer reviewed, and we have not verified them. Filin, [Pure S Is Computationally Universal Under a Fixed Root-Restarted Finite Controller](https://github.com/cstrawberry/predictive-universe/blob/85a867988442fc423279341200f81634a1e65582/docs/paper/related/pure_s_universality/output/pdf/pure_s_universality.pdf) (14 September 2026), states a theorem of this kind, reported as checked in Lean, with one fixed regular tree language as the halting test on the selected path. Its Theorem 5 concerns unrestricted reduction. In its terminal consequence, a branch of a nondeterministic source machine halts if and only if some reduct contains a record that a polynomial-time checker accepts. Correctness under every fair strategy is listed there as not claimed, and its Appendix F gives obstructions to a regular test that is exact on every run for certain encoder shapes. Jofré Asenjo, [Weak-Path Computational Universality of the S Combinator](https://zenodo.org/records/23019058) (28 September 2026), and Wen, [Computational Universality, Finite Tree Algebras, and Asymptotic Phase Transitions of the Pure S Combinator](https://zenodo.org/records/24614476) (November 2026), also use a controller that selects every redex. Wen proves in addition that a controller of that kind is already universal for a rule that only splits leaves.

The present results differ in two ways. Theorem 1 has no controller. Its order is the parallel innermost one, or any fair innermost schedule, and it depends on neither the machine nor the input. Theorem 2 has the form of the terminal consequence of Filin's Theorem 5, existential reachability under all reductions, with a regular tree language as the target, so that the test is finite-state. Neither theorem asks for a test that is exact on every run, so the obstructions do not apply. We claim no priority for the selected-path formulation.

**Finite targets.** Directed reachability from a given closed S term to one specified finite term is decidable. This fact is known. Filin's preprint attributes it to Zachos, Kombinatorische Logik und S-Terme (ETH Zürich, 1978), which we have not consulted. The argument is short. Let |t| count S leaves. A contraction increases the count by |c|−1, which is nonnegative. For a target with N leaves, search the finite graph of trees with at most N leaves, recording visited trees even when the count stays fixed. Every successful path stays in that graph. The same proof works for a finite list of targets. Theorem 2 gives one infinite regular target for which directed reachability is undecidable. This comparison does not classify intermediate target classes. Convertibility, which allows reverse steps, is a different question, listed as Problem 4 in Manzonetto's [A Lambda Calculus Satellite (2023)](https://drops.dagstuhl.de/storage/00lipics/lipics-vol260-fscd2023/LIPIcs.FSCD.2023.3/LIPIcs.FSCD.2023.3.pdf). We draw no conclusion about it.

### Tape convention

Place a gap immediately before the scanned square. Each side of the gap is a stack with its nearest symbol on top and infinitely many blank squares beyond its finite part. A crossing chooses the side to pop in finite control, reads its symbol, writes a symbol by pushing it on the opposite side, and changes finite control. Popping an empty stack returns blank and leaves it empty. Writing a blank pushes a real blank.

An ordinary right move is one crossing to the right with the prescribed write. For a left move first do the same written crossing to the right, then two crossings to the left, each writing back exactly the symbol read. The first undoes the motion while retaining the write, and the second places the gap before the preceding square. Store the two extra phases in finite control. Issue the transition's output only on its first crossing. Enter a halting control only after any extra phases. If a trace of whole configurations is wanted, report a machine step at the completion of its last crossing.

## 2. Why some splits are permanent

A normal value is S, [a] = S a, or ⟨a,b⟩ = S a b, with normal children. Put D(a)=⟨S,a⟩. Write f·z for application of values. A term **returns** if some finite innermost reduction takes it to a normal value. Otherwise it **fails**. A failed term remains nonnormal after every finite innermost prefix, since a return from a reduct would extend to a return from the original term.

### Lemma 0. Independence of innermost steps

Two different enabled redex occurrences persist through one another's contractions and the two orders give the same tree. If a term returns in n individual contractions, every maximal innermost reduction of that term returns to the same value in exactly n contractions.

**Proof.** Identify an occurrence by its address, a word of left and right child choices from the root. If one enabled address strictly extended another, the upper redex would have a nonnormal proper subterm. Thus distinct enabled addresses are incomparable. Contracting one replaces only its own subtree. The other retains its address, contents and enabled status. Replacing the two disjoint subtrees in either order gives the identical tree. This applies even when the two subtrees have identical contents. By iteration each parallel tick can be serialized in any order on its original list. Concatenating these lists is fair because any newly enabled redex still present at the next tick is on that tick's list.

For the return claim, induct on the length n of a given reduction to a normal value v. The zero case is immediate. Write the given first step as T → A. By induction every maximal reduction from A ends in v after n−1 steps. Consider another first step T → B at a different address. The disjointness argument gives A → C and B → C. In particular n ≥ 2. Extending the step from A to a maximal reduction gives a path from C to v of length n−2. Thus B has a path of length n−1 to v, and the induction hypothesis for B finishes the proof. If the address was the same, the contractum was A. ∎

**Consequence for calls.** In an application l r, before the first root contraction all steps project to independent innermost prefixes in l and r. Conversely any interleaving of such prefixes is possible up to that root step. If both children return, their values f and z are fixed by Lemma 0. The application is then normal if f is S or a single bracket. Otherwise it has exactly one root contraction with those operands. If either child fails, no root contraction is ever possible there. This gives the finite return derivation for ⟨a,b⟩·z by projecting the reduction after the first contraction onto a·z and b·z and then considering the application of their results. Conversely those three finite returns suffice. Inside a permanently nonnormal subtree no ancestor can contract. Fairness of the whole run therefore supplies each enabled local step there, even with infinitely much activity elsewhere.

Here is a sufficient divergence test. Let Q mean that a value contains a pair. Mark ⟨a,b⟩ **sealed** if a is in Q or b is sealed. Call S, all [a], and D(g) for good g **good**, inductively. All other values are bad. Sealed implies bad by induction.

**Lemma 1.** A sealed function cannot return on any argument in Q. A bad function cannot return on any sealed argument.

**Proof.** A returned value contains the original argument. This follows by induction on a finite return derivation, including the final application of the two child results. Thus an initial argument in Q keeps all arguments in Q. A returned call by any function other than S produces a pair. For a pair function, if its first child is S the result is ⟨z,r⟩ where z is the argument and r the second child's result. Otherwise the first result is a pair and the final application is itself a smaller returning pair call. This proves the assertion by induction and also proves that a returning pair call on Q produces a sealed value. A returning [a] in Q on z gives ⟨a,z⟩ with a in Q. Consequently a returning call between two members of Q produces a sealed value.

In a smallest returning sealed call on Q, a sealed second child gives an immediate smaller counterexample. If the first child belongs to Q its result is sealed and must return on the other result in Q, again impossible. Finally, on a sealed argument a bad pair with a bad child fails by structural induction. Otherwise its first child is different from S, so that child's result is either a pair with sealed second child or a sealed result of a pair call. The final application fails by the first assertion. ∎

A node of a raw snapshot gets one of four labels according to the normality of its two children.

| Label | Left | Right |
|---|---|---|
| F | nonnormal | nonnormal |
| R | normal | nonnormal |
| L | nonnormal | normal |
| – | normal | normal |

Give a leaf the last label. The automaton computes normality by keeping 0, 1 or 2 arguments for a normal head S, and a fourth state for nonnormal. In a path instruction F₀ and F₁ mean require F and enter its left or right child. R and L mean require that label and enter the nonnormal child. Require every indicated label. A missing label makes that attempt fail on the current snapshot.

If a nonnormal child in such a pattern is a call that cannot return, its status persists. When both children cannot return an F fork persists and both paths remain available. Descending in a snapshot is a reading operation only. Both branches evolve under the same S rule.

## 3. Library of closed values

Fix an enumeration of the triples

    (symbol, tail, other) ∈ alphabet × {L,R} × {E,L,R}.

Use indices i starting at zero. The letters in a triple describe stack pointers, with E for empty. Define the following ordinary values. Superscripts on D denote iteration, with zero iterations the identity.

    G       = ⟨[S],[S]⟩
    B       = ⟨[S],S⟩
    Iᵢ      = Dⁱ(⟨G,G⟩)
    Mᵢ(X)   = ⟨[Iᵢ],[X]⟩
    Jᵢ      = ⟨B,[[Iᵢ]]⟩
    Kᵢ      = ⟨[Jᵢ],S⟩
    P       = ⟨G, menu(K₀,…,Kₘ₋₁)⟩.

A singleton menu is its entry. Otherwise split the list into two nonempty halves, the left of size floor(m/2), recursively pair their menus. P is a finite value, without self-reference. It depends on the alphabet alone.

Environments are generated by

    X = P   or   D(A),     A = ⟨U, Dᵉ(Mᵢ(V))⟩,

with U,V older environments and e either 0 or 1. P, Kᵢ, all nontrivial menus, Mᵢ(V), Iᵢ, A and X are sealed by Lemma 1's tests. G is bad. In particular every environment fails on every Q input. A reference to an older environment always denotes an ordinary, fully expanded copy in the mathematical tree.

### Lemma 2. Reading the local calls

The following paths are sound as soon as their labels are present and are eventually present under fairness. At an endpoint further tests apply to the current reduct of the indicated call.

1. A pair of two functions which both fail on z gives a persistent F on z after one contraction. The children are their respective calls. In particular P·z on sealed z has a left exit to G·z and a right exit into the menu. Each chosen menu branch reaches Kᵢ·z.
2. D(f)·z gives R to f·z when f fails on z, since the other child is [z]. Also G·z gives R to z·D(z) for sealed z. In fact G·z first becomes D(z)·D(z), a redex on normal values, then [D(z)] applied to z·D(z).
3. On an environment X, the path F₀ R L from Kᵢ·X reaches X·Mᵢ(X).
4. For sealed W, Mᵢ(U)·W gives F₀ to Iᵢ·⟨U,W⟩, then exactly i R steps and F₀ to G·⟨U,W⟩. If the cell has one extra D around it, consume one additional R **before** the first fork.

**Proof of 1.** At ⟨a,b⟩·z both operands are normal, so the label is –. Its only first step is

    ⟨a,b⟩·z → (a·z) (b·z).

If both calls fail, every reduct on either side remains nonnormal. By Lemma 0 the root has permanent label F and the two children follow exactly their respective local reductions. For P·z the left child fails because G is bad and z is sealed. The right child fails because a menu is sealed, including a singleton Kᵢ, and z belongs to Q. At each internal menu node both submenus are sealed, so the same reasoning applies. Induction on the chosen leaf's depth gives the prescribed sequence of forks down to a reduct of Kᵢ·z. Each required split is one enabled contraction at a permanent position and hence eventually appears under fairness.

**Proof of 2.** The complete root developments are

    D(f)·z → [z] (f·z)
    G·z    → D(z)·D(z) → [D(z)] (z·D(z)).

The first line starts at –. Its left result is normal and its right child fails by hypothesis. Thus R is permanent and selects the indicated call. In the second line both initial applications are redexes with normal operands, each labelled –. Because z is sealed, D(z) is sealed and belongs to Q. Hence z·D(z) fails by Lemma 1. The left result [D(z)] is normal, giving permanent R. In each line the successive root contractions are forced locally and fairness supplies them. This also establishes the claimed paths when the children have already taken further steps.

**Proof of 3.** The first two contractions give

    Kᵢ·X → ⟨Jᵢ,X⟩·[X] → (Jᵢ·[X]) (X·[X]).

The right child fails since X is sealed and [X] belongs to Q. With W=Mᵢ(X), the left child develops as follows.

    Jᵢ·[X] → (B·[X]) W
            → (D([X])·[[X]]) W
            → ⟨[[X]],⟨X,[[X]]⟩⟩·W
            → ( [[X]]·W ) ( ⟨X,[[X]]⟩·W ).

The last left operand is normal. The right operand contracts to

    (X·W) ( [[X]]·W ).

Here X·W fails and the right operand is normal. This proves the path and permanence, including failure of Jᵢ·[X]. Before the R in this path the left call was a redex on values or had only its left child active. Neither case can be mistaken for R.

**Proof of 4.** With Z=⟨U,W⟩,

    Mᵢ(U)·W → ⟨Iᵢ,W⟩·Z → (Iᵢ·Z) (W·Z).

Both calls fail. The left call strips the D's as in part 2, then ⟨G,G⟩ gives the indicated fork since Z is sealed. Neither of the two initial redexes has an active child. In particular a cell with e=0 never starts with R, and one with e=1 must start with R once its first redex has fired. The first F after the tag's unary steps terminates the count uniquely. An unfinished tag gives no competing count. ∎

### Lemma 2a. The full label histories

At each position the reader tests, every permitted label occurs only in the last stage and persists there. Its selected child, or both children at a fork, is a reduct of the indicated call or calls.

A **stage** starts at the birth of a position or immediately after a contraction at that position. It ends with the next contraction at that same position, if any. In the table, › separates stages. The stage immediately before a contraction includes the instant at which both operands have become normal. Braces list the possible labels within a single stage. Delays and repetitions are suppressed. An unfair run can stop advancing at any stage. A dash means both operands normal and is never a successful instruction.

Use X,Y,U,V for environments, W=Mᵢ(X) for the cell offered by the chosen menu entry, C=Dᵉ(Mⱼ(V)) for a stored cell, and A=⟨U,C⟩. In a cell test T is its sealed argument, either W or D(W). For a bare cell Mⱼ(V)·T put Z=⟨V,T⟩. At restart Z is this same value, including the case ⟨X,D(W)⟩. The last column gives the action at the permanent label. A selected call may already have progressed in the snapshot.

| Reader position | Stages | Action at the final label |
|---|---|---|
| Boundary P·X | – › F | Take the right menu or recognize halt |
| Internal menu on X | – › F | Take the child containing the index |
| Kᵢ·X | – › – › F | Left to Jᵢ·[X] |
| Jᵢ·[X] | – › {L, –} › R | Right to ⟨X,[[X]]⟩·W |
| ⟨X,[[X]]⟩·W | – › L | Left to X·W |
| Seek at P·W | – › F | Left to G·W for an empty pop |
| Seek at D(A)·W | – › R | Right to A·W |
| Seek fork A·W | – › F | Left U·W and right C·W |
| Bare cell Mⱼ(V)·T, including W·D(W) | – › – › F | Left to Iⱼ·Z |
| Wrapped cell D(Mⱼ(V))·W | – › R | Right to the bare cell |
| Bare cell under that D | – › – › F | Left to Iⱼ·⟨V,W⟩ |
| Tag Iₖ·Z, k positive | – › R | Right to Iₖ₋₁·Z |
| Tag I₀·Z | – › F | Left to G·Z or finish the side test |
| Empty pop G·W | – › – › R | Right to W·D(W) |
| Restart G·Z | – › – › R | Right to Z·D(Z) |
| Restart fork Z·D(Z) | – › F | Left to V·D(Z) |
| Restart at D(A)·D(Z) | – › R | Right to A·D(Z) |
| Restart fork A·D(Z) | – › F | Left to U·D(Z) |
| Restart at P·D(Z) | – › F | Reuse this fork as the next boundary |

**Proof.** Lemma 0 projects every interleaving at a position onto its two child reductions until a root step occurs. At the initial stage in every row the two operands are values. For P, the menu, D, G, Kᵢ, the cell and the tag rows the root steps in Lemma 2 give exactly the stages shown. In particular a positive tag is D applied as a constructor to the preceding tag. Its inner function is sealed. At zero the two copies of G both fail on sealed Z. The cell's optional D and the tag's D's occur on opposite sides of the first F, so their counts cannot be confused.

For Jᵢ·[X], the middle stage starts at (B·[X]) W. Only the left child can contract. Its two steps give first D([X])·[[X]], still a redex, then the normal pair ⟨[[X]],⟨X,[[X]]⟩⟩. The labels in that stage are therefore L, L, – in local order. The next root step gives R forever. Only **after entering its right child** is the reader allowed to ask for L. That child starts as ⟨X,[[X]]⟩·W and contracts to (X·W) ( [[X]]·W ). Its left child fails and its right child is normal. This is the separate – › L row.

For the seek and restart forks let T temporarily denote W or D(Z), both sealed. Each environment Y is P or D(A). The first case gives the P fork by part 1. The second gives [T] (A·T) by part 2, with A sealed, followed in the right child by

    A·T → (U·T) (C·T).

Both U and C are sealed. Thus these are genuine permanent R and F at distinct positions. On an empty pop, part 2 gives W·D(W) in the right child of G·W. Since W=Mᵢ(X), this uses the bare-cell row with V=X and T=D(W). At either restart, Z=⟨V,T⟩ has both components sealed. The fork after G·Z is justified explicitly by

    Z·D(Z) → (V·D(Z)) (T·D(Z)).

Both children fail on D(Z). The left environment descent then uses the preceding two environment cases with the same argument D(Z) throughout. In particular the last P fork is tested at its own position, without consuming a further edge before the next boundary test.

These cases exhaust the reader. The menu ends at the three positions of part 3. The resulting seek either descends left with a possible right tag test, opens a cell on the right, or uses the empty exit. Each opened cell ends at a tag fork. A continuing route takes its G child into restart, whose only loop is the left environment descent. The halt test uses the boundary row. At every final stage each active child fails and every inactive child is already normal. No ancestor on an entered route can contract, since each earlier instruction was likewise taken at a permanent label. Induction on the number of instructions therefore validates the table even for branches that have evolved before the reader reaches them. ∎

## 4. What a stored environment means

Define two stacks X.L and X.R of finite words, top first. For P both are empty. For every X put X.E empty. If X=D(⟨U,Dᵉ(Mᵢ(V))⟩) and i codes (s,t,a), define

    X.L = U.a
    X.R = s followed by V.t.

These definitions terminate by structural descent. The optional D on the right does not affect the meanings. The physical side represented by R is a single orientation bit in the finite control. Initially physical right is R. The input word is encoded from right to left starting with P, replacing the previous value V for each symbol s by

    D(⟨P, M_(s,R,E)(V)⟩).

This puts the word on R and leaves L empty. The initial term is P·X. Its size is linear in the word length for the fixed alphabet. The encoder is a fixed one-hole context per letter, with V occurring once.

### One crossing

Suppose the next physical pop corresponds to d in {L,R}. Let t be the opposite logical side. From P·X try a menu entry i=(w,t,a). Lemma 2 gives

    X·W,   W=Mᵢ(X).

The following finite path instructions seek the old top on d, keeping W as the unchanged argument until a cell is opened.

* At P·W the label once ready is F. This is an empty pop.
* At D(⟨U,C⟩)·W the label once ready is R, followed by the fork of ⟨U,C⟩·W. Its children are U·W and C·W. Here C=Dᵉ(Mⱼ(V)).
* For d=R read j=(s,b,c) in the right child by Lemma 2. Take its path to G·⟨V,W⟩. The symbol read is s and the remaining stack is V.b.
* For d=L inspect the tag j of the right child and continue in the **left** child with d=c. For d=E continue left with d=E regardless of the tag. Repetition terminates at a right choice or at P. The right inspection is a bounded side test. It retains no path or stack.
* For the empty pop, at P·W take F₀ to G·W, then R to W·D(W). Open W=Mᵢ(X) by Lemma 2, reaching G·⟨X,D(W)⟩. The symbol read is blank and the remaining stack is X.E. This is where the construction obtains more tape without requiring a recursive constant.

In the nonempty case set A'=⟨V,W⟩ and require a=b. In the empty case set A'=⟨X,D(W)⟩ and require a=E. In both cases require that the machine's transition on the symbol read writes w. A failed requirement discards that path from the observation. It has no effect on the S tree.

In either case we have reached G·A'. Take R to A'·D(A'), then F₀ to its left child's call on D(A'). Follow older left environments by R F₀ until the environment is P, recognized by its F instead of R. At this point the call is

    P·X',   X'=D(A').

Require the restart fork before reporting the crossing. Set the orientation so logical R now represents the physical side just pushed onto. Update the machine's finite control.

**Lemma 3.** This operation removes exactly the old top, returning blank when necessary, and pushes exactly the written symbol on the opposite stack.

**Proof.** At each left descent the requested word is unchanged by the equation X.L=U.a. For E it stays empty. At a right choice its top is s and its tail is V.b. Otherwise the search ends at P with empty word. After the restart, X'.L is V.b or X.E respectively by the check on a. In both cases X'.R is w followed by X.t because W=Mᵢ(X). This is precisely the required pair of stacks. The search and restart descend through finite values. ∎

In particular a written symbol can be recovered after arbitrarily many intervening operations. All new environments are built by S contractions. The reader knows only a side, a finite tag and finite machine information.

### Worked example

Start with the gap before the word ab. Let V be the one-letter environment for b. The first two written crossings go physically right, the next two physically left. The physical stacks are shown top first. In the table the three entries of a tag are the write, the tail pointer and the other pointer.

| Pop side in the world | Logical pop | Read | Tag | Physical left after | Physical right after |
|---|---|---|---|---|---|
| right | R | a | (p,L,R) | p | b |
| right | L | b | (q,R,R) | qp | empty |
| left | R | q | (r,L,R) | p | r |
| left | L | p | (s,R,L) | empty | sr |

To see where p survives, write X₀ for the input. The first three restarts produce

    X₁ = D(⟨V, M_(p,L,R)(X₀)⟩)
    X₂ = D(⟨P, M_(q,R,R)(X₁)⟩)
    X₃ = D(⟨X₁, M_(r,L,R)(X₂)⟩).

On crossing four, the tag on the right of X₃ directs the left search into X₁.R. There the cell for p is opened. Its tail is X₀.L, hence the L in the last tag. The transition emits p as its read even if the control that requested the crossing has forgotten the first write.

## 5. Correctness and regularity

### From local labels to a unique trace

First fix the original X, the physical direction and a proposed index i. Keep W=Mᵢ(X) fixed. For any environment Y and pointer d define the search result recursively as a symbol and a remaining pointer, together with the identity of the base or stored cell reached. At P the result is blank and E at the base. At D(⟨U,Dᵉ(Mⱼ(V))⟩) with j=(s,b,c), the R result is s and b at that cell. The L result is the result for U,c. The E result is the result for U,E. This recursion terminates on the proper subenvironment U. It contains no reference to i. The identity of the reached cell is used in the proof only.

Induct on Y to verify the search at a finite snapshot. At P the only possible successful start is F. The empty exit opens the offered cell and forces the blank and E result. At a constructed environment the only successful start is R and the fork below it has the two children in Lemma 2a. A complete right tag test has the unique count j, since stopping early requires F at a positive tag and continuing too far requires R at zero. For R this determines the answer. For L the same tag test fixes the pointer for the induction hypothesis on the left child. For E the induction hypothesis applies there directly. A missing required label blocks the test. The sibling inspection and left descent may be at different stages of progress, but each successful test is permanent. Thus all completed searches for this pointer return the same result for every i, including indices that will later fail the write check.

At restart the table forces the G step, the Z fork and then the first older environment. Induction on that environment forces R followed by F₀ at every D case and stops precisely at the F of P. This proves uniqueness of the next boundary as well as its persistence. Both inductions also prove eventual success under fairness for a compatible entry, since each required last stage takes finitely many enabled local steps and each side test has bounded length.

At a nonhalting boundary the original orientation forces t. The search fixes the read symbol and the remaining pointer a. The deterministic transition fixes the write w. Hence exactly one triple (w,t,a) can certify a crossing and the menu contains it once. By Lemma 3 its restart represents the correct new stacks. Starting with the input boundary, induction on crossings gives a unique prefix on every finite snapshot. Every certified prefix survives further innermost steps. Under fairness every finite machine prefix is eventually certified. At a halt the detector requires the boundary F, including when the initial state already halts. This guard prevents a partial last crossing from reporting a halt.

Under parallel ticks, for fixed alphabet a crossing after k others takes at most O(1+|w|+k) additional ticks, since the greatest environment depth increases by at most one per crossing, and each local route has bounded length. This bounds parallel time, not the much larger tree size.

### The two finite-state detectors

Here is a complete definition of both target languages. Fix the alphabet, enumeration, blank □, crossing controls Qc, initial control q₀ and halt subset. For each nonhalting q let p(q) be the physical pop side. Let δ(q,s)=(w,q′) give the write and successor on read s. Output labels, when used, are additional finite transition data. The orientation o is the physical side currently represented by logical R.

**Local state.** At a leaf the arity status is 0. At an application with child statuses l,r it is l+1 if l is 0 or 1 and r is normal, and ⊥ otherwise. Here normal means status in {0,1,2}. Also retain the status of the first argument of a normal bracket or pair. For a bracket take r, for a pair copy the left child's first-argument status, and otherwise use ⊥. The label F, R, L or – is computed from l,r as in Section 2.

Every node carries a vector of Boolean flags. The constant ⊤ is always true. IR is true exactly at an application with l=2 and r normal. IR+ further requires r=2, the left child's first-argument status in {0,1}, and the right child's first-argument status equal to 2. Both are false at leaves. For the plain detector H put u=v=⊤. For the guarded detector H⁺ put u=IR and v=IR+. Section 7 explains the stronger predicates.

**Clause notation.** F(P,Q) requires label F, flag P at the left child and Q at the right. R(P) requires label R and P at the right child. L(P) requires label L and P at the left child. Define f₀(P)=F(P,u) and f₁(P)=F(u,P). An exponent denotes repeated nesting with exponent zero the identity. A clause contributes true when its expression holds. Take the disjunction over all clauses with the same left side. Empty disjunctions are false. A leaf has no successful label clause. These definitions are local tests on the two child vectors.

In the expressions below P denotes a continuation flag, distinct from the closed term P in Section 3. For such a flag, a cell with index j and the path for menu leaf i are tested by

    Bareⱼ(P) = F(Rʲ(F(P,u)), v)
    Cellⱼ(P) = Bareⱼ(P) ∨ R(Bareⱼ(P))
    Menuᵢ(P) = f₁(f_b₁( … f_bₕ(f₀(R(L(P)))) … ))

Here b₁…bₕ is the sequence of left (0) and right (1) choices from the menu root to i in Section 3. The outer f₁ enters the menu at P·X. The final f₀, R and L implement Kᵢ. The terminating tag fork of a side inspection has both flags u, since the continuation there is u.

**Boundary and restart.** Let Go(q,o) test a machine boundary and Back(q,o) search for the next one through older environments. The latter includes the possibility that it is already at that boundary.

    Back(q,o) = Go(q,o) ∨ R(f₀(Back(q,o)))
    Go(q,o)   = F(u,u)                                      if q halts
    Go(q,o)   = ORᵢ Menuᵢ(Seekᵢ(d₀))                       otherwise

In the last line d₀ is R if p(q)=o and L otherwise. Use exactly the entries i=(w,t,a) with t opposite d₀. Each Seek and Fork flag is indexed also by q,o,i, which stay fixed through its search. Below, let o′ be the side opposite p(q). For a possible read s, use the continuation

    Next(s) = R(f₀(Back(q′,o′)))     if δ(q,s)=(w,q′).

If the write disagrees, omit the whole clause using that continuation. The R here is the exit from G, followed by the new environment fork.

**Search.** For each d in {E,L,R} include the first clause, and include the second only for a=E and a matching write on blank.

    Seekᵢ(d) ← R(Forkᵢ(d))
    Seekᵢ(d) ← f₀(R(Cellᵢ(Next(□))))

Use the following fork clauses. In the last two lines range over j=(s,b,c).

    Forkᵢ(E) ← f₀(Seekᵢ(E))
    Forkᵢ(L) ← F(Seekᵢ(c), Cellⱼ(u))
    Forkᵢ(R) ← f₁(Cellⱼ(Next(s)))     only for b=a and matching write

The blank clause opens the newly offered cell of known index i. The stored-cell clauses read j independently. Thus the two uses of a cell agree with the search induction.

**Compilation and acceptance.** Inline the same-node Go disjunct in Back. Expand the finite menu and cell expressions and give each intermediate child test one flag. After this expansion every recursive dependency goes to a strict child. The parameters range over finite sets, so these equations determine a unique Boolean vector by induction on tree height. The state set can be taken to be the product of the two four-valued statuses and the Boolean vectors. Accept exactly when Go(q₀,R) holds at the root. This defines H and H⁺ without any execution history. The clauses implement the cases in Section 4, and every successful clause at a boundary selects the corresponding menu, search and restart or the terminal fork. This proves that the plain detector recognizes the halting condition of Theorem 1.

**Output.** For the one-crossing version terminate Back at the next F instead of recursively asking for further controls. Keep a separate flag for each permissible entry and transition. From these flags a top-down reader follows a successful path and emits the finite transition output at the next boundary. The right inspection at a left turn needs only its already computed flag. On encoded innermost snapshots all successful alternatives give the same crossing by Section 5. No previous output is consulted. This proves the output assertion of Theorem 1.

## 6. Why the observation does not supply a universal machine

Fix a universal deterministic Turing machine U with a recursively enumerable complete halting language. Its alphabet, finite control, input contexts, P and the automaton H are now constants. By the theorem

    U halts on w   iff   ∃n ≥ 0,  parallelⁿ(E(w)) ∈ H
                   iff   some innermost reduct of E(w) belongs to H.

Membership of either reachability problem in the recursively enumerable sets follows by simulation or enumeration. Hardness holds even on this linear input family. The same reduction works if the target must occur on every fair innermost run. Section 7 gives a different test for unrestricted reachability.

Suppose a generator with decidable regular snapshot reachability reproduced the same answer to this one fixed test under a computable translation of every input. Such a replacement would decide the halting language of U. Here the detector has a finite state set and a single bottom-up pass. The S computation supplies the unbounded tape, including the association between a write and its subsequent read. The entire tree of possible operations grows in parallel. Only the observation of that tree uses the finite transition relation.

### Where the program and the memory reside

The strongest objection is that a generator for a branching two-stack store would also support a finite controller of this kind. That observation is correct. The intermediate model realized here is precisely such a store, with a transition for every possible crossing and write. The issue is whether pure S can implement its unbounded, consistent read and write behavior. The input trees contain a single leaf symbol and application. P, the two environment constructors and every tag expand into those symbols. Lemmas 2 and 3 derive the old top, the remaining tail and the newly stored version by the one S rule. There is no primitive pointer comparison, mutable store or deletion of a branch. The reader neither chooses a redex in the parallel evolution nor supplies a saved symbol on a later read. A proposed wrong symbol fails against the tag recovered from the tree.

There are two ways to instantiate the result. For an individual machine the finite transition table is compiled into the observation. For uniform universality choose once a universal deterministic transducer U that interprets a self-delimiting program followed by its input and copies its emulated output to an output stream. Give P the single fixed alphabet of U. For machine M and data x supply the word code(M) followed by code(x) to the input contexts of Section 4. For example, a finite table can be serialized in binary with lengths prefixed in unary and separators escaped. This requires no simulation. Only this initial word varies. The encoded program and data are both on the S tape, while the finite rules of the universal interpreter remain fixed in the detector. This is an existence argument using the standard universal-machine theorem. The example code compiles individual finite tables.

### Scope relative to the challenge

The [challenge announcement](https://writings.stephenwolfram.com/2021/06/1920-2020-and-a-20000-prize-announcing-the-s-combinator-challenge/) discusses several evaluation and observation criteria.

| Result | Operational meaning | Limit |
|---|---|---|
| Theorem 1 | One deterministic, program-independent parallel order, also every fair innermost schedule, exposes successive outputs to a fixed finite-state reader for U | No assertion for leftmost-only reduction |
| Theorem 2 | Existential reachability in the full reduction graph, with soundness on every finite path | An arbitrary infinite branch can omit a witness |
| Section 7.6 | The observable finite histories across that graph coincide with the legal finite histories of a nondeterministic machine | No isomorphism of the two reduction graphs or identification of individual steps |

These results use the announcement's detection-and-output interpretation. They leave the assessment of this criterion to the [prize committee](https://www.combinatorprize.org/).

## 7. Unrestricted S reachability

**Theorem 2.** For each deterministic machine there is a regular language H⁺ of raw trees such that, for the same linear input encoding,

    the machine halts on w  iff  E(w) →* t for some t in H⁺.

Here → permits the S rule at **any** address with arbitrary operands. For a universal machine this gives a single fixed regular target with recursively enumerable complete reachability. No schedule constraint is part of the decision problem.

The distinction between the tests matters. On input 1 with blank 0, consider a machine that halts only if the first right read is 0. One unrestricted reduction fools the plain detector. At a cell fork (I₉·Z) (W·Z) the left tag first exposes S Z (I₈ Z). Contracting the entire fork now gives (Z (W Z)) ((I₈ Z) (W Z)). The new left child can be read as a different tag. The reconstruction in certificates.py uses 27 innermost contractions and one other contraction. This motivates checking a small part of the unselected branch of each fork.

### 7.1 The additional tests

Use two predicates on the raw application tree.

* **IR** tests for an innermost redex, equivalently a normal pair applied to a normal value.
* **IR+** tests for an innermost redex ⟨a,b⟩·⟨u,v⟩ where a is S or a single bracket and u is a pair.

These are local arity checks on normal subterms. They require no equality check on subtrees.

Run the Section 5 detector with the following extra requirements on F clauses.

1. Require IR on every child on which the clause previously asked nothing. At halt require IR on both children. At the terminal tag fork of a side inspection also require IR on both.
2. At the first fork of a **bare cell**, including the one below an optional D, require the stronger IR+ on its right child. At a genuine cell opening this child is T·⟨V,T⟩. In an ordinary opening T=Mᵢ(X) and its first field is [Iᵢ]. In the empty case T=D(W) and its first field is S. In both cases V is a pair.
3. The seek fork for logical L inspects both children. Keep its two tests, including the stricter cell rule in its right child. This is the only fork where both children must be developed.

All tests are Boolean combinations of bottom-up states. In particular, H⁺ is regular. These guards are imposed on the final snapshot alone.

### 7.2 Decomposition at the first root step

Let Red(t) contain t and every finite unrestricted reduct. A head step contracts the unique prefix S x y z of the application spine S x y z r₁ … rₖ. Head reduction stops when the spine has fewer than three arguments. The operands at that point can still contain redexes.

**Lemma 3a.** For any application l r, the following is an equality of sets.

    Red(l r) = { l′ r′ | l′ ∈ Red(l), r′ ∈ Red(r) }
               ∪ Red((a r) (b r))   if head reduction of l stops at S a b.

Omit the second set unless the indicated head form exists. The two sets need not be disjoint.

**Proof.** We first show that if l reduces to S a′ b′ by any finite path, then its deterministic head reduction reaches S a b with a →* a′ and b →* b′.

Write t ⇒ u for contracting a finite set of disjoint redexes simultaneously, including the empty set. Suppose t ⇒ u and u takes h head steps to a form H with fewer than three arguments. We claim t head-reduces to a form H₀ with H₀ ⇒ H by steps inside corresponding arguments. Induct lexicographically on h and the number of selected redexes. If t already has fewer than three arguments, every selected redex is inside an argument, and h=0. Otherwise t has a head redex. If selected, perform it first. The other selected redexes are disjoint from it and fewer remain, giving the induction hypothesis with the same h. If unselected, all selected redexes lie in the operands of the head redex or the trailing spine arguments. Thus u has that same head redex and h is positive. Perform the head step in both trees. The results are related by a disjoint simultaneous step, copying every selected position in the third operand twice. Apply induction with h−1. This proves the claim even though the number of selected redexes may have increased.

Starting at S a′ b′, apply the claim backwards along the given finite path, using each single step as a simultaneous step of size one. The head forms keep two arguments, and the reductions inside those arguments compose. This proves the stated factorization.

A path without a root contraction projects onto independent reductions in l and r. Otherwise, just before its first root contraction it has form S a′ b′ r′. By factorization head-reduce l first to S a b and contract immediately on r. From (a r) (b r) develop a,b to a′,b′ and both copies of r to r′. This reaches the original first contractum, from which the rest of the path can be replayed. Conversely, both sets consist of reachable trees by construction. ∎

The equality is about finite reachability. Moving steps after a duplication can increase their number. In particular the lemma gives no exact finite bound on head search. For the proofs below we use it to split a final observation into two cases at a position, either independent reducts of its two children or a reduct of its earliest root contractum.

### 7.3 What arbitrary rewriting preserves

**Lemma 4.** Failure as defined in Section 2 is invariant in both directions under arbitrary S steps. Every term containing a failed subterm fails.

**Proof.** Assign to any term its partial innermost value, undefined on failure. By Lemma 0 this is well defined. Application is strict in both inputs. If either partial value is undefined then the application fails. Otherwise first take the two values, then use their call. Equal partial values, including two undefined ones, therefore remain equal in any context. For the root rule S a b c → (a c) (b c), if one operand fails then both sides fail by strictness. If all three return, substitute their values on both sides. The two resulting terms differ by an innermost root step and hence have equal partial values. Context closure proves the assertion. ∎

Call an application **right-failing** if its immediate right child fails. This is a proof property. The detector does not compute it.

**Lemma 5.** A right-failing application stays right-failing after arbitrary reductions. If the root of a right-failing application is contracted, both resulting children are right-failing, and this remains so at that position through any further reductions within the subtree.

**Proof.** Descendant steps preserve failure of the right child by Lemma 4. At a root step with failed last operand c the result is (a c) (b c). Each child has failed right child c and itself fails. Further descendant steps preserve the property in each child by the first assertion. Further root steps repeat the argument. In particular neither child can ever again be an innermost redex. ∎

Once a genuine F fork has appeared, its two children fail. Until a contraction at the fork they are independent reducts. After such a contraction Lemma 5 excludes any successful fork test requiring an innermost redex on either side. This covers every one-branch fork and both stopping tests. A separate argument is needed for the two-branch check.

### 7.3.1 The two-branch check

**Lemma 6.** At a genuine seek fork (U·W) (C₀·W), with U an environment, W=Mᵢ(X), and C₀ either Mⱼ(V) or D(Mⱼ(V)), the logical L test cannot succeed after a contraction at the fork.

**Proof.** First, if U·W reduces to S a b, then b fails. For U=P the first step produces (G·W) (menu·W), which is right-failing. For U=D(A) the first step produces [W] (A·W), also right-failing. Lemma 5 carries this property through all subsequent steps. The initial U·W has three head arguments, so reaching S a b requires at least that first step.

Second, no reduct of C₀·W passes predicate IR+. A wrapped cell initially has first function field S but the first field of its argument W is a bracket and fails the required pair test. After one step it is right-failing. A bare cell starts with the same disqualifying argument W. Its only first step gives ⟨Iⱼ,W⟩·⟨V,W⟩. Now the first function field Iⱼ is a pair, which disqualifies it. Its only next step gives a right-failing fork. The forced steps here have normal operands. Lemma 5 excludes any later innermost redex at this root.

At the first contraction of the seek fork, write its current left side as S a b and its current right side as c. Both b and c fail by the first paragraph and Lemma 4. The resulting right subtree is b c. Its two children fail. Until a further contraction at the seek fork or at the root of b c, the right subtree has label F and its own right child is a reduct of c, hence fails predicate IR+. A step at the root of b c makes its own right child right-failing by Lemma 5. A further step at the seek fork replaces its right subtree by b′ c′ where c′ is the previous right subtree and is itself right-failing. Here b′ also fails, since the left side of the seek fork is right-failing after its first root step. Induction over further steps therefore keeps the right subtree at F with its own right child failing predicate IR+. It cannot be read as a wrapped cell, which starts with R, or as a bare cell, which needs IR+ on its right child. ∎

### 7.4 Audit of all reader positions

Apply Lemma 3a at a position from Lemma 2a. First carry out the forced local stages up to the indicated observation. For an initial redex on normal operands there are no proper steps before its contraction. At Jᵢ the two intervening left reductions are forced because the whole application has four spine arguments, the right operand is normal and the left redex has normal operands. A premature label at those forced stages cannot satisfy the requested test, as shown in Lemma 2a.

The table lists what can happen **at the root of the exposed position** after the forced stages. Use the notation of Lemma 2a. In a fork row, write its two children as l,r. If l has head form S a b, the earliest further contractum is (a r)(b r). Call this case **split** in the table. Both children then have a failed right child by Lemma 5. No further root step is possible if l never takes that head form. An IR or IR+ failure in the last column holds throughout the entire second set of Lemma 3a. A fixed R has normal left child S z and a failed right child, so its spine can never supply a third operand at this position.

| Reader position | Exposed label and possible extra root step | Reason a false exit cannot pass |
|---|---|---|
| Boundary P·X | F, split | IR fails on left for menu, on both for halt |
| Internal menu on X | F, split | IR fails on whichever arm is unused |
| Kᵢ·X | F, split | IR fails on right |
| Jᵢ·[X] | R, left pair ⟨[X],W⟩ can consume failed r | ([X] r)(W r) stays F by Lemma 5 |
| ⟨X,[[X]]⟩·W | L, if X·W reaches S a b then (a c)(b c), c=[[X]]·W | b fails by Lemma 6, so b c fails and L is lost |
| Seek at P·W | F, split | F persists, IR fails on right |
| Seek at D(A)·W | Fixed R, none | Only A·W can develop |
| Seek fork A·W | F, split | IR fails on unused arm for E or R. For L see Lemma 6 |
| Bare cell Mⱼ(V)·T, including W·D(W) | F, split | IR+ fails on right, F cannot imitate R |
| Wrapped cell D(Mⱼ(V))·W | Fixed R, none | Only the bare cell call can develop |
| Bare cell under that D | F, split | IR+ fails on right |
| Tag Iₖ·Z, k positive | Fixed R, none | The remaining count is k−1 |
| Tag I₀·Z | F, split | IR fails on right, or on both for a side test |
| Empty pop G·W | Fixed R, none | Only W·D(W) can develop |
| Restart G·Z | Fixed R, none | Only Z·D(Z) can develop |
| Restart fork Z·D(Z) | F, split | IR fails on right |
| Restart at D(A)·D(Z) | Fixed R, none | Only A·D(Z) can develop |
| Restart fork A·D(Z) | F, split | IR fails on right |
| Restart at P·D(Z) | F, split | The boundary tests fail as in the first row |

In row four, r=⟨X,[[X]]⟩·W fails, so both children after the extra step fail permanently. In row five the first paragraph of Lemma 6 applies with U=X. After this extra step the failed right child persists by Lemma 5. At the two-branch seek fork Lemma 6 applies in particular to the earliest root contractum and all its reducts. These are the only rows requiring more than the fixed R or the single unused-arm argument.

Start at an accepting root and induct down the finite derivation of its flags. At each entered position the table excludes the second set of Lemma 3a after the required split or exit. Thus the tested children are reducts of the indicated arguments by the first set. This holds for both children at once when the left search uses a sibling tag. At the restart boundary the Go disjunct was inlined, so this reasoning consumes a strict child at each recursive test. The induction gives the same read, remaining pointer and restart as in Section 5. Each reported crossing is genuine. This proves soundness for every finite unrestricted reduct, regardless of which earlier snapshots passed any test.

### 7.5 Existence of witnesses

For a halting run, develop each compatible route by innermost contractions only. At a one-branch fork leave the unused call untouched. Each such call starts as a normal pair applied to a normal value, including X·[X] at the Kᵢ fork and the unselected call G·Z at a tag fork. At the bare-cell fork the untouched right child also passes IR+ by Section 7.1. For the logical L search, develop the right tag test just to its terminal fork, leaving both G calls there untouched. Independently develop the left search. At the last boundary contract P·X once and leave both arms unopened. Along this finite construction earlier required labels persist by Lemma 2a and no reserved arm is used again. At intermediate boundaries the accepted clause continues through the menu, so only its unused arm is reserved. This proves existence of an accepting reduct, including for a machine initially halted.

Enumerating all finite S reductions semidecides existence. Fixing the same universal machine proves completeness for recursively enumerable sets. Unlike the parallel detector, H⁺ need not keep accepting after more contractions, and no particular unrestricted run is promised to produce the witness. The input encoding is identical in the two theorems.

### 7.6 Finite nondeterministic histories

**Corollary.** Let a crossing machine have a finite relation of transitions τ=(q,p,s,w,q′), each with a distinct identifier, allowing several alternatives in the same control. There is a finite-state output relation R such that

    { h | ∃t, E(x) →* t and (t,h) ∈ R }
        = { finite legal transition histories on x }.

**Construction.** Use H⁺ with these changes. At any boundary allow a stop clause F(IR,IR) that emits the empty suffix. Otherwise choose an outgoing τ. Compute the logical side from its physical side p and the current orientation. Retain just menu entries with that opposite tail pointer and the write w. In the search, allow Next only on a read equal to s, with successor q′ and new orientation opposite p. In particular the empty clause is available only if s is blank. Carry the identifier of τ to the next verified boundary, then emit it before reading the suffix. A left side inspection emits nothing. The choices and the pending identifier range over finite sets. Formally take the output of a successful derivation along its continuing branch in root-to-leaf order. The side test is a Boolean flag, so it contributes no alternative output branch. Each fixed finite derivation uses only strict descents after inlining Back as in Section 5.

**Proof.** For soundness, induct on the number of continuing clauses of a successful derivation. A stop at the initial boundary gives the empty history. Otherwise Sections 7.3 and 7.4 force the selected read of τ to be the true symbol on side p. The write and the side are the choices of that same τ. By Lemma 3 the successor boundary represents exactly the two updated stacks, and its control is q′. The remaining derivation is shorter and gives a legal suffix by induction. The argument works from any represented pair of stacks. It never requires a unique outgoing transition.

For completeness start at P·X, expose its boundary and stop. For a legal one-step extension of a constructed history, the stop has left both boundary arms unopened. Develop its menu along the entry determined by the prescribed write, direction and remaining pointer. Section 7.5 supplies the guarded route to the next untouched boundary and preserves the earlier side tests. Replace the former stop by the continuing clause and stop at the new boundary. This induction constructs a witness for every finite legal history. The shorter history was observed on an earlier tree. Its stop need not persist on the extension. For an ordinary nondeterministic Turing machine, disallow stops in the two extra phases of a left move and emit its identifier only at the completion of the final crossing. This gives the same equality for complete machine steps. ∎

The constructed witnesses extend along each legal history. The result does not require different named transitions with the same physical effect to correspond to distinct S trees.

## 8. Costs, checks and provenance

### Representation costs

For fixed alphabet and input length n, the guarded witness of Section 7.5 for k crossings uses O(1+k(n+k)) individual contractions. At crossing j the greatest environment depth is at most n+j. At most two descents through that many environments are needed. Each level has a bounded cost, including any side inspection, and unused arms remain unopened. A contraction can copy a large tree. The contraction bound alone gives no comparable time bound for writing out the terms.

There is an exact size invariant. A single step on S a b c increases the leaf count by |c|−1. Since |c| is bounded by the size of the current tree, after m individual steps the leaf count is at most 2ᵐ times the initial count. Exponential growth in crossings is possible even for the sparse witnesses. Start at P with two empty stacks and repeatedly pop the same physical side, writing on the other. That side remains empty. The empty-pop recurrence is X′=D(⟨X,D(Mᵢ(X))⟩). It contains two disjoint copies of X, giving at least 2ᵏ copies of the initial P after k such crossings.

For fixed control and alphabet the **Boolean test** takes linear time in the given explicit tree, or linear time in the number of reachable nodes plus edges of a given acyclic shared representation using a bottom-up traversal with memoization. The latter representation shares identical subtrees. A contraction at one address must rebuild that address's ancestors, preserving the other occurrences. For the constructed witnesses even a simple persistent representation needs only polynomially many nodes. The initial tree has O(n+1) nodes. A contraction at depth h allocates at most h+3 new application nodes with immutable sharing. Tree height increases by at most one per step, as is seen by comparing the operand depths on the two sides of the rule. Thus m contractions allocate O(n+1+m(n+m+1)) nodes in total. This estimate concerns the sparse witness, not a complete simultaneous expansion of all branches. Listing every possible output history can cost much more than recognizing existence.

Measured sizes of guarded increment witnesses are below. Heights count edges. The DAG column counts distinct subtrees reachable from the final root, including S once. It excludes obsolete allocations and abandoned search alternatives.

| Binary input | Individual contractions | S leaves when expanded | Reachable DAG nodes | Height |
|---|---:|---:|---:|---:|
| 0 | 444 | 17,815,020 | 786 | 377 |
| 11 | 899 | 893,910,213 | 1,418 | 721 |
| 101 | 919 | 1,004,522,164 | 1,452 | 728 |
| 1111 | 1,335 | 28,149,588,377 | 2,042 | 1,057 |

### Checks and limits

**Machine check.** The following statements are machine-checked in Lean 4 (version 4.36.0, folder lean of the repository): Lemmas 0, 1, 2, 3, 3a, 4, 5 and 6, the nineteen rows of the table of Lemma 2a, the soundness of both detectors (Sections 5 and 7.4), the existence of an accepted innermost reduct for every halting computation (Section 7.5), the regularity of H and H⁺, the linear size of the encoding, Theorem 2 as stated, the halting part of Theorem 1, and the output part of Theorem 1 for the output reader defined in Appendix A. The halting part of Theorem 1 says the following. No finite innermost reduct of E(w) is in H unless the machine halts on w. If the machine halts on w, then every fair sequential innermost schedule from E(w), and the sequence of parallel ticks, is in H from some step on. The output part says the following. On every finite innermost reduct of E(w) the decoded trace is an initial segment of the machine's trace on w. Along innermost reduction from E(w) the decoded trace only grows. On every fair sequential innermost schedule from E(w), and on the sequence of parallel ticks, every finite initial segment of the machine's trace is decoded from some step on. If the machine halts on w, the decoded trace is the whole trace from some step on, and it is the whole trace on every finite innermost reduct of E(w) that is in H. The folder lean/STape has 33 Lean files. The command lake build compiles the proofs with no unproved step. The file lean/STape/Audit.lean shows that the 144 theorems listed there use only the standard axioms propext, Classical.choice and Quot.sound. The file lean/README.md gives, for each statement of this paper, the Lean theorem and every difference in wording.

The Lean definitions follow Sections 1 to 5 and 7.1: the single rule at any address, innermost steps, the parallel tick, returning and failing terms, the predicates Q, sealed and good, the four labels, the tests IR and IR⁺, the library values, environments with their two stacks, the input encoding, and the clauses of both detectors. A Turing machine has one tape, a total transition function and a set of halting states. It starts on the first input symbol, and its tape is held as two stacks, as in the tape convention. A regular tree language is one recognized by a deterministic bottom-up tree automaton whose state is a fixed number of Boolean flags. The regularity statements assume finitely many machine states and assert that such an automaton exists. That it can be constructed is not a Lean statement. It shows in the Lean detector being a function that can be run. The equivalences hold for any set of states. Lemma 2 is proved for each path without fair schedules: the path can be made present by innermost steps, and a present path stays present. Fairness enters once, in the statement that a fair schedule, and likewise the sequence of parallel ticks, overtakes every finite innermost reduct of its start term. That a fair schedule from E(w) exists is also a Lean theorem. The parallel ticks have their own theorems.

This check has the following limits. The paragraph Output of Section 5 describes the output reader in words and does not define it. The Lean files define a reader, Appendix A states that definition, and the output statements are proved for that reader. That it is the reader which the paragraph means is a reading of prose and not a Lean statement. Each claim of the paragraph holds for it. Back ends at the next F and there is a separate flag for each entry and each transition, by definition. On innermost reducts of E(w) all successful alternatives give the same crossing, which is a Lean theorem. The reader keeps the current control, the orientation and the node, and no earlier output. That the reader as a whole is a finite-state device is not formalized. What is proved is that each named flag Go, Back, Seek and Fork of Appendix A is a regular tree language, for finitely many controls. Also not formalized are the bound on parallel time in Section 5, the existence of a universal Turing machine, the equivalence of the two-stack tape with a tape indexed by integers, and Sections 6, 7.6 and 8. The Lean theorems hold for every machine, so the statements for a universal machine follow from the existence of one. The Lean detectors can be run. The build compares their numbers of flags and clauses for the increment machine with those of automaton.py and of the Wolfram Language package: 4276 and 9637 for H, 4278 and 9637 for H⁺. That the Lean, Python and Wolfram Language detectors agree on every tree is not proved, and the same holds for the three output readers. The build runs the Lean reader on parallel ticks of three machines with one transition each. It decodes nothing at tick 19 and the one transition at ticks 20 and 21. The Lean proof of soundness for H⁺ does not use Lemma 3a. It splits a reduct at the first root contraction and uses Lemmas 4, 5 and 6. Lemma 3a is proved separately.

**Other checks.** The supplied Python programs use only the standard library. The local derivations, stage check, full parallel tests and sparse tests are described in README.md. The Wolfram Language package is described after this list. The complete parallel tests cover a first crossing. Longer parallel observations use lazy access. The following tests address the unrestricted and nondeterministic cases.

* The explicit one-outer-step counterexample of Section 7 starts from a partly developed tree. In a separate stress test, certificates.py tries all 273 non-innermost positions on 15 completed witness trees. For each mutation it continues for 12 steps inside the changed subtree and separately for 12 steps in the whole tree. After each of 6,552 follow-up steps it tests three false histories. All 19,656 were rejected. These are sampled continuations.
* histories.py implements the Section 7.6 relation on crossing machines. On 170 finite trees, covering every direction and write script of length zero through three for two starting words over a binary alphabet, it compares sets of transition words against a reference using explicit stacks. All sets agreed, with 320 histories in total. This tests branching and rejection. It does not exhaust unrestricted reductions.
* A separate review checker used the split in Lemma 3a to search for a reduct with a requested flag. In the independent-child case a clause gives one simultaneous requirement per child. In the root case the same flag is requested of the earliest contractum. The reported binary two-crossing trial used 73 script machines and four words at depth budget 80. It reported no false accepts and reached every true script. The search also cut head reductions at a finite limit. A cut can omit witnesses, and moving a contraction across duplication need not preserve a numerical budget. We use these externally reported runs only as bounded evidence. The proof requires no search cutoff or termination oracle.
* review/paper_detector.py evaluates H and H⁺ directly from the equations of Section 5, without the compiled clause table, and compares the answers with automaton.py. The trees were 192 three-crossing witnesses with their true script and every single altered read, 1,200 reducts of 40 of these witnesses after random contractions at arbitrary addresses, the false halt of Section 7, 31 complete parallel ticks, and three increment witnesses with their start terms. All 11,212 comparisons agreed, in both modes.

### Wolfram Language implementation

The file wolfram/STape.wl is one self-contained Wolfram Language package for the whole pipeline. Terms are raw expressions in the single symbol s, application is f[x], and the rule is

    s[x_][y_][z_] :> x[z][y[z]].

| Part | Functions |
|---|---|
| The rule and the parallel innermost tick on raw expressions | SRule, SInnermostStep |
| A shared store for large terms, with the same tick | SFromExpression, SToExpression, STick, SLeafCount |
| The library value P and the input encoding E | SLibrary, SEncode |
| A Turing table compiled to crossing controls | STuringCompile, SIncrementMachine |
| The detectors H and H⁺ as clause tables with one bottom-up pass | SDetector, SDetect |
| The read-only path reader and the decoder | SReadTrace, SDecodeOutput |
| A directed innermost run and the guarded witness of Section 7.5 | SDirectedRun, SWitnessRun |
| The false halt of Section 7 | SOuterStepExample |

STapeSelfTest[] makes 68 checks. They cover the encoder sizes, the flag and clause counts of both detectors, five increment runs with output, crossings, contractions and leaf counts, a second reading of each snapshot that contracts nothing, four guarded witnesses for inputs 0, 1, 11 and 101 with their contraction and leaf counts, the false halt, which H accepts and H⁺ rejects, and the complete parallel ticks 0 to 30 of one start term, where H first accepts at tick 30. Ticks 0 to 8 are also computed on raw expressions. All 68 checks pass in Wolfram Language 15.0.0 (Wolfram Engine for Windows, 12 December 2026) in about one minute. The command is

    wolframscript -file wolfram/run_selftest.wls

The package was written as a function-by-function transliteration of wolfram/stape_ref.py. The clause tables of that Python file are identical to those of automaton.py.

### Supplement

The folder supplement of the repository holds further results. Theorems 1 and 2 do not depend on them. Their proofs are written out in the notes of that folder, in the notation of this paper. They are not machine-checked.

* **Theorem 3, the program in the term.** A compiler maps a deterministic one-tape machine M and an input w to one closed S term. Two fixed first-order tests on raw trees, Φ and Φ⁺, contain no machine table. M halts on w if and only if some parallel innermost iterate of that term passes Φ, if and only if some innermost reduct passes Φ, if and only if some unrestricted reduct passes Φ⁺. A fixed decoder, also without the table, reads the final tape from an accepting snapshot. In Section 6 a finite transition table is part of the detector. Here the table is part of the term. The tests still verify a path of unbounded length, and branches for wrong proposals still develop.
* **Theorem 4, no finite marker.** Given the decidability of normalization for S terms, it is decidable whether a tree from a finite list of exact finite trees ever occurs as a subtree under innermost reduction. No such list can therefore signal halting under innermost reduction. Patterns with holes of unbounded size are not covered.
* **Two control systems.** For leaf splitting, and for a rule with the left-hand side of S that copies and rotates its operands, reachability of a regular tree language is decidable.
* **An equality gate.** A closed S construction compares a stored bit with an offered bit under innermost reduction. On a mismatch the protected packet is never applied. On a match it is released. With three such gates at each crossing, the test of Theorem 3 compares nothing with stored data. The test must still check the route. Selecting the site of a comparison without a path is open.

The README of that folder states for each part what was tested, what was not tested, and the known errors. ChatGPT wrote these notes and their programs. Claude tested them in separate sessions, each with the instruction to break the result, and wrote that README.

### Provenance

This work was done with two AI systems, in sessions started and directed by the author. The statement below names every contributor.

* **Boris Tumarkin**, author and submitter, started the project, chose the problem and the direction at each stage, ran both systems, passed the output of each one to the other for checking, and takes responsibility for this submission. The mathematical content was produced by the two systems as follows.
* **ChatGPT** (OpenAI, model Astra 6.3) produced the innermost divergence test, the tape construction, both detectors, the proofs and the text of this paper, and the Python programs in the top folder.
* **Claude** (Anthropic, model Claude Fable 5.2) reviewed every draft in separate sessions. Its reviews motivated the criterion that the observer be a fixed regular tree test. It rebuilt the construction on literal S contractions, checked the innermost theorem on all schedules for short scripts, and found the single outer step that fools the plain detector. That counterexample led to the guarded detector and to Theorem 2. It proposed the decomposition of Lemma 3a and ran the exact search based on it, asked for the position audit of Section 7.4, compared the equations of Section 5 with the compiled automaton, checked the citations, wrote the Wolfram Language package and the programs in the review folder, wrote the Lean 4 formalization described under Checks and limits, and wrote Appendix A from the definitions of that formalization.

Every check reported in this section can be run again with the programs in the repository named on the first page, in Python, in Wolfram Language and in Lean 4.

**Acknowledgment.** I thank my father, Dr. Yuri Tumarkin, for reading this paper. Dr. Tumarkin holds a BSc and an MSc in mathematics from the University of Kharkiv, Ukraine, and a PhD from the Institute of Chemical Physics, Moscow. He worked for more than 30 years in applied mathematics and in algorithm development for electromagnetics and optics at a scientific institute near Moscow, and later as lead RF and radar engineer at Transtech.

## Appendix A. The output reader as a definition

The paragraph Output of Section 5 describes the output reader in words. This appendix states it as a definition, in the notation of Section 5. It is the definition used by the Lean files lean/STape/Reader.lean, lean/STape/Path.lean, lean/STape/Output.lean and lean/STape/Fuel.lean, and the statements of A.4 are machine-checked for it. Sections 1 to 7 are unchanged.

### A.1 The one-crossing detector

Fix the crossing controls Qc, the halt subset, p, δ and the blank □ of Section 5. The one-crossing version of this machine has the controls q and (q′,s), for q and q′ in Qc and a tape symbol s. The control (q′,s) records that the crossing just made read s and leads to q′. Every control (q′,s) halts. A control q halts if it halts in the given machine. From a nonhalting q the read s gives the write w and the successor (q′,s), where δ(q,s)=(w,q′). The pop side of q is p(q).

Take the plain flags of Section 5 for this machine, with u=v=⊤. A control (q′,s) halts, so Go((q′,s),o) is F(u,u) and Back ends at the next F. For a nonhalting q, an orientation o, the pointer d₀ of Section 5 and the entries i=(w,t,a) with t opposite d₀, the clauses are

    Go(q,o)          = ORᵢ Menuᵢ(Seekᵢ(d₀))
    Back((q′,s),o′)  = F(u,u) ∨ R(f₀(Back((q′,s),o′)))
    Next(s)          = R(f₀(Back((q′,s),o′)))       if δ(q,s)=(w′,q′)
    Seekᵢ(d)         ← R(Forkᵢ(d))
    Seekᵢ(d)         ← f₀(R(Cellᵢ(Next(□))))        only for a=E and δ(q,□) writing w
    Forkᵢ(E)         ← f₀(Seekᵢ(E))
    Forkᵢ(L)         ← F(Seekᵢ(c), Cellⱼ(u))        for every j=(x,b,c)
    Forkᵢ(R)         ← f₁(Cellⱼ(Next(x)))           for every j=(x,b,c) with b=a and δ(q,x) writing w

Here o′ is the side opposite p(q), and each Seek and Fork flag is indexed also by q and o. For a halting q the flag Go(q,o) is F(u,u), as in Section 5. There are flags Seekᵢ(d) and Forkᵢ(d) for every entry i and pointer d, and Go uses the permissible entries. There is a flag Back((q′,s),o′) for each successor, read symbol and side. The clauses of the flags Back((q′,s),o′) differ only in the flag's own name, so by induction on the tree these flags are true at the same nodes. This remark is not machine-checked. The symbol s is given by the name of the flag that the path reaches. It is not tested at the boundary.

### A.2 The walk

First compute all flags of A.1 on the given tree, bottom up, as in Section 5. The walk starts at a node x with an expression e and goes down. Its result is a pair of a named flag and a node, or nothing. The named flags are Go, Back, Seek and Fork.

* If e is a named flag n, take the first clause of n, in the fixed order of the clause list, whose expression holds at x. If there is none, there is no result. Otherwise continue with that expression at x. If this gives a result, it is the result. If it gives none, the result is (n,x).
* If e is F(p,q), the result is that of p at the left child of x if that walk has a result, and otherwise that of q at the right child.
* If e is R(p), the result is that of p at the right child. If e is L(p), the result is that of p at the left child.
* If e is p ∨ q, the result is that of p at x if p holds at x, and otherwise that of q at x.
* If e is u or v, there is no result. At a leaf, F(p,q), R(p) and L(p) have no result.

So the result is the last named flag on the path of first successful alternatives, with the node where that flag was evaluated. At a node the walk uses the label of the node and the values of tests at the node and at its two children, including the child that it does not enter. After the expansion of Section 5 these tests are flags. It uses nothing else.

### A.3 The reader and the decoded trace

Let q be a control of the given machine, o an orientation and x a node. The list read(q,o,x) is defined as follows. If q halts, it is empty. Otherwise walk from x with the flag Go(q,o) of A.1. If the result is a flag Back((q′,s),o′) at a node x′, then read(q,o,x) is the pair (q,s) followed by read(q′,o′,x′). In every other case it is empty. The node x′ is strictly smaller than x (Machine.walk_go_back_size), so this is a recursion on the size of the tree. In Lean the recursion carries a bound on the number of crossings, set to the size of the tree, and every bound of at least the size gives the same list (Machine.readFrom_fuel in lean/STape/Fuel.lean).

The crossing trace decoded from a tree t is read(q₀,R,t). The reader keeps the current control, the orientation and the node. It keeps no earlier output and no earlier tree.

For a Turing machine under the tape convention, a transition is one crossing for a right move and three crossings for a left move. The crossing machine has the controls (q,j), where q is a state and j in {0,1,2} counts the extra phases, and it starts in (q₀,0). The decoded trace of t keeps the pair (q,s) of the first crossing of each transition, which is the crossing from a control (q,0), and drops the two extra phases. It is a list of pairs of a state and a scanned symbol. The symbol written, the move, the next state and any output attached to the transition are functions of that pair.

### A.4 Statements

Let T be a Turing machine as described under Machine check in Section 8, with start state q₀, and let w be an input word. Write traceₙ for the list of the first n transitions of T on w, each as the pair of its state and scanned symbol. The list stops at a halting state. Write dec(t) for the decoded trace of a tree t. The following statements are Lean theorems (TM.output_assertions in lean/STape/Mono.lean, TM.trace_stable and TM.output_halting in lean/STape/Output.lean, and TM.output_at_halt in lean/STape/Whole.lean).

1. **Prefix.** If t is a finite innermost reduct of E(w), then dec(t) is traceₙ for some n.
2. **Monotonicity.** If t is a finite innermost reduct of E(w) and t′ is a finite innermost reduct of t, then dec(t) is an initial segment of dec(t′).
3. **Eventual visibility.** On every fair sequential innermost schedule from E(w), and on the sequence of parallel ticks, for every n the list traceₙ is an initial segment of dec from some step on.
4. **Output on halting.** Let T halt on w. Then the lists traceₙ have a longest member, the whole trace. On every fair sequential innermost schedule from E(w), and on the sequence of parallel ticks, dec is the whole trace from some step on. On every finite innermost reduct of E(w) that is in H, dec is the whole trace.

With a finite output word for each transition, the decoded output is the concatenation of the words of dec(t). Statements 2 and 4 are Lean theorems in this form as well. Statements 1 and 3 carry over, because concatenation preserves initial segments (flatMap_prefix in lean/STape/Mono.lean). Membership in H is sufficient for the whole trace. It is not necessary: a transition is emitted at its first crossing, and a left move has two more crossings before the next state is entered. One run in lean/STape/OutputCheck.lean shows this. That run is an evaluation, not a theorem.

Two properties are not machine-checked. The first is that the reader as a whole is a finite-state device. What is proved is that each named flag of A.1 is a regular tree language, for finitely many controls. The move of the walk at a node is by definition a function of the label and of finitely many tests at the node and at its two children. The second is the running time of the reader. The Python and Wolfram Language readers of the repository were written before this definition. That they agree with it on every tree is not proved.

