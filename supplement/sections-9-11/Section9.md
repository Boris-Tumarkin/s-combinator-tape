# 9. The program in the term

**Theorem 3.** A total compiler C maps a finite deterministic one-tape machine M and its finite input w to a closed S term. There are fixed first-order tests Φ and Φ⁺ on raw binary trees with child and ancestor such that the following four conditions are equivalent.

1. M halts on w.
2. Some parallel innermost iterate of C(M,w) passes Φ.
3. Some finite innermost reduct of C(M,w) passes Φ.
4. Some unrestricted reduct of C(M,w) passes Φ⁺.

On every fair innermost schedule for a halting input, Φ holds from some point on. Every accepting snapshot under its respective order admits a fixed decoder for the final tape in symbol codes. These tests have no machine table. They verify an unbounded path. They do not prevent development of incorrect branches. Theorem 3 concerns a deterministic simulated machine and does not assert that every unrestricted schedule produces a witness.

| Object | Sections 3–5 | Section 9 |
|---|---|---|
| Library and paths | G, B, D, F₀, F₁, R, L | Same values and exits. In path words write 0,1,r,l respectively. The new constant F★ denotes ⟨G,G⟩. |
| Cell | Tag ends at two G calls | Tag carries an action. Open the right branch of the old cell to execute the new action. |
| Control | Detector selects a transition | Fixed-width slots lead to compiled actions, stop or jump. The detector checks the crossing. |
| Tape | Symbols, current state in observer | Binary blocks with state and data fields |
| Links | A left link and the offered cell | Separate history H and data tail U. A left lookup also uses V. |
| Boundary | P is the menu source | P₀ is the menu source and P its double wrapper. Section 9 uses its own P, I, M, J and K throughout. |

## 9.1 Evaluation and a small library

Write [x]=S x, ⟨x,y⟩=S x y and D(x)=⟨S,x⟩. Application associates left. The values are S, brackets and pairs with value children. A call f·z applies two values. A pair call contracts as

    ⟨u,v⟩·z → (u·z) (v·z).

An innermost redex has normal operands. A parallel tick contracts all currently innermost redexes. Distinct enabled positions are disjoint, so these steps can be serialized. A fair schedule eventually contracts each enabled redex. We use finite return to mean reaching a normal form by innermost reduction. A call with no finite return stays nonnormal throughout its reduction. At a node whose one child never returns, no ancestor of that child can contract.

Let Q be the values containing a pair. A pair ⟨u,v⟩ is sealed if u belongs to Q or v is sealed. The good values are S, every [a], and D(g) with g good. Other values are bad.

**Return lemma (Lemma 1 and the good case).** Sealed functions fail on Q. On a sealed input exactly the good functions return.

**Proof.** In a finite return, the result contains the argument by induction on the return tree. Thus starting with an argument in Q keeps every argument in Q. Every returning non-S call produces a pair. For a pair function with first child S the result is ⟨z,r⟩ for the input z and second result r. Otherwise the first result is a pair and the final returning pair call has a smaller derivation. This induction also proves that every returning pair call on Q gives a sealed result. For [a] in Q the result ⟨a,z⟩ is sealed as well. In a least returning sealed call on Q, a sealed second child immediately contradicts minimality. A first child in Q must return a sealed result that itself returns on the other result in Q, again impossible. Good functions return by induction. For a bad pair on sealed z a bad child fails by induction. Otherwise the first child differs from S and gives either a pair with sealed second child or a sealed result of a pair call. The final application fails. ∎

At any application use F when both children are nonnormal, R when only the right child is nonnormal, L when only the left child is nonnormal, and a dash otherwise. Give the leaf a dash. Along a path write 0 or 1 for taking the left or right child at F, r for taking the right child at R and l for taking the left child at L. A missing required label blocks that attempt. The observer never selects a contraction.

Define

    G = ⟨[S],[S]⟩        B = ⟨[S],S⟩        F★ = ⟨G,G⟩.

For two functions failing on z the pair gives a permanent F after one contraction. For f failing on z, D(f)·z gives [z] (f·z), a permanent R. On sealed z,

    G·z → D(z)·D(z) → [D(z)] (z·D(z)).

This also gives a permanent R because z is sealed. In these developments all earlier root labels are dashes. These elementary cases justify nesting the tests even if a branch has progressed before the observer sees it.

## 9.2 A finite instruction inside a cell

Use the fixed lexicographic orders 0,1 for bits, L,R for sides and E,L,R for pointers. E means empty. Tags are the twelve triples (write bit, tail side, other pointer), indexed from zero. Slots are the 24 quadruples (logical pop side d, expected bit s, write bit w, remaining pointer a), padded by eight missing slots. The index of the associated tag is

    j = index(w, opposite(d), a).

There are three forms of action A. A menu is a perfect binary pairing tree of depth five over the slots. A stop is D(F★). A jump is D²(F★). At a populated slot whose next action is A put

    Iⱼ(A)     = Dʲ(⟨A,G⟩)
    Mⱼ(A,X)   = ⟨[Iⱼ(A)],[X]⟩
    J         = ⟨B,[[Iⱼ(A)]]⟩
    K         = ⟨[J],S⟩.

The slot contains K. Every missing slot contains D(G). Its R label prevents the required initial F of K. Each finite menu entry is a pair and bad. Every menu, jump, stop and Iⱼ(A) is sealed. No recursive equation for a value is needed. The compiler constructs a finite tree ending only in stop and jump actions. The jump reuses an earlier copy of the initial menu via a separate path.

Let A₀ be the first menu, P₀=⟨G,A₀⟩, and P=D²(P₀). The stored environments have the following grammar. Each metavariable H,U,V is an earlier environment. Each W is a cell Mⱼ(A,U).

    P                                      base
    ⟨H,⟨V,W⟩⟩                              ordinary environment
    ⟨H,D(W)⟩                              empty-pop environment
    D(Y)                                   Y is an unwrapped nonbase environment

Every environment is sealed by the return lemma's syntactic test. H is a link to an older environment. It need not agree with U. The distinction lets the encoder use its input tail only once.

### Launch

At a menu applied to X, five fork choices select a slot. Put W=Mⱼ(A,X) for its proposed fresh cell. The actual reductions from a populated slot are

    K·X → ⟨J,X⟩·[X] → (J·[X]) (X·[X])
    J·[X] → (B·[X]) W
           → (D([X])·[[X]]) W
           → ⟨[[X]],⟨X,[[X]]⟩⟩·W
           → ( [[X]]·W ) ( ⟨X,[[X]]⟩·W )
    ⟨X,[[X]]⟩·W → (X·W) ( [[X]]·W ).

The bracket application [[X]]·W is normal and X·W fails. The sibling X·[X] also fails because [X] belongs to Q. This proves the path 0 r l to X·W. In the middle line the temporary left-active label occurs before the required R. It cannot be read as the L at the next position. The launch reaches X·W after seven local contractions when work in siblings is excluded.

### The two cell projections

Opening an old cell Mₖ(C,U) on W gives, with Z=⟨U,W⟩,

    Mₖ(C,U)·W → ⟨Iₖ(C),W⟩·Z → (Iₖ(C)·Z) (W·Z).

Both fail. On the left, k unary R exits followed by a fork identify the old tag. The identity of C is ignored. On the right the fresh cell W opens with Y=⟨X,Z⟩,

    W·Z → ⟨Iⱼ(A),Z⟩·Y → (Iⱼ(A)·Y) (Z·Y).

Following the left arm, j unary exits and then the left arm of ⟨A,G⟩·Y reaches **A·Y**. The next action is the literal subterm A put into the chosen slot by the compiler. All tag counts terminate at their first F. An incomplete unary chain cannot signal an earlier end.

For an empty read descend to P·W, take r r to P₀·W and its left fork to G·W. Now

    G·W → D(W)·D(W) → [D(W)] (W·D(W))
    W·D(W) → ⟨Iⱼ(A),D(W)⟩·Y → (Iⱼ(A)·Y) (D(W)·Y)
    Y = ⟨X,D(W)⟩.

The same tag exit reaches A·Y. These formulas use only normal operands when a call contracts. Every indicated fork is permanent because its active children fail by the return lemma.

## 9.3 What the paths mean

Each environment X describes two finite bit stacks X.L and X.R, nearest bit first. X.E always means empty. The base has two empty stacks. The wrapper D on a nonbase environment preserves both stacks. With an old tag k=(s,b,c), the equations are

    X = ⟨H,⟨V,Mₖ(C,U)⟩⟩       X.R = s :: U.b       X.L = V.c
    X = ⟨H,D(Mₖ(C,U))⟩         X.R = s :: U.b       X.L = empty.

An empty stack supplies the implicit bit 0 and leaves the pointer E. The search starts at X·W with the slot's direction d. At a nonbase Y·W strip its optional wrapper by r. The next fork has H·W to the left and the rest applied to W to the right. Two successive r edges at the start instead signify P·W and the empty exit of Section 9.2.

* For E follow the left fork to H·W, continuing with E until the base.
* For R take the right fork. The ordinary rest gives (V·W) (Mₖ(C,U)·W). Take the right fork again. The empty-pop rest gives [W] (Mₖ(C,U)·W). Take r. At the cell fork read k from its left child, report s and b, and continue through the right child W·Z as above.
* For L with ordinary rest, inspect that same old tag on the sibling branch. Follow the two edges 1 0 to V·W and continue with c. For L with empty-pop rest, recognize R on the right sibling and follow 0 to H·W with E.

Each recursive search goes to an older environment. In particular E can run down the history links even if they bypass some data links. By induction on age the search reports exactly the requested top bit and the pointer to its remainder in the terminal U, or the empty result (0,E). Require that the report equal the proposed (s,a) and that the fresh tag equal (w,opposite(d),a). The new environment Y constructed in Section 9.2 now satisfies

    Y.R = w :: X.opposite(d)
    Y.L = remainder of X.d.

Indeed its history and the fresh cell's tail both point to the original X, and its ordinary V is the terminal U. If the search ended at the base its left stack is empty. Thus a crossing pops one side, writes and pushes onto the other, and names the pushed side R.

**Example with a wrong branch.** Use X=⟨P,⟨P,M₉(Jump,P)⟩⟩. Tag 9 is (1,R,E). A copy instruction popping R can propose both s=0 and s=1 with a=R. For a common continuation A write j₀=2, j₁=8, Wₛ=M_(jₛ)(A,X). These are the tags (s,L,R). After the seven launch contractions the following steps occur for *each* s. Write M=M₉(Jump,P), Zₛ=⟨P,Wₛ⟩ and Yₛ=⟨X,Zₛ⟩. Each indented line starting with a new call focuses on an indicated subterm.

    X·Wₛ → (P·Wₛ) (⟨P,M⟩·Wₛ)
    ⟨P,M⟩·Wₛ → (P·Wₛ) (M·Wₛ)
    M·Wₛ → ⟨I₉(Jump),Wₛ⟩·Zₛ → (I₉(Jump)·Zₛ) (Wₛ·Zₛ)
    Wₛ·Zₛ → ⟨I_(jₛ)(A),Zₛ⟩·Yₛ → (I_(jₛ)(A)·Yₛ) (Zₛ·Yₛ).

For any n>0 the literal tag step is Iₙ(A)·y → [y] (I_(n−1)(A)·y), followed at zero by ⟨A,G⟩·y → (A·y) (G·y). Nine such unary steps on the old arm force bit 1. The fresh arm gives two or eight unary steps, respectively. The first proposal fails the old-bit test. The second passes. Both can expose A. This is a consistency test, **not a physical gate**. Selecting a wrong continuation cannot repair an earlier failed test on its path.

### Stop, jump and the label check

A stop on Y gives r followed by an F node. A jump starts with two r edges to F★·Y, then takes 0 to G·Y and r to Y·D(Y). Here Y is the plain nonbase result of the last crossing. Take 0 to its history applied to D(Y). Follow zero or more optional-wrapper-then-left-fork steps until the base on D(Y), then r r 1 to A₀·D(Y). This preserves both stacks. The two initial r edges used by a jump cannot be read as a stop. The separate input root P₀·X starts with 1 to A₀·X.

For clarity these are all the root histories used in the proof. Repetitions and prefixes are allowed, including stalling if scheduling is unfair. Each row starts with the displayed call on values.

| Position | Successive labels | Reason |
|---|---|---|
| P₀, menu interior, F★, plain environment, ordinary rest, tag at zero | – F | both child calls fail |
| D on a failing child, including base layers, jumps, stops, missing slots, positive tags, wrappers and empty-pop rest | – R | left is a bracket |
| G on sealed input | – R | two steps in Section 9.1 |
| populated K | – F | two launch steps |
| J on [X] | – L – R | the B call returns before the root fires |
| ⟨X,[[X]]⟩ on W | – L | only X·W fails |
| old and fresh cells in Section 9.2 | – F | two steps to the projections |

The first row applies at the specified arguments. In particular D(Y) used on restart is sealed, and the two children of the plain environment on restart fail. A newly exposed root with normal children still has a dash until it contracts. No test looks through a dash. The temporary L in J occurs precisely where the path requires r. Its internals cannot be entered through that test while it is temporary. All successful choices and sibling tests therefore persist. For fair schedules each of the finitely many local steps needed at any given finite depth eventually occurs. This follows by induction along the displayed steps since an enabled innermost redex cannot overlap any other enabled redex.

## 9.4 Compiling an arbitrary table

Use a deterministic two-way infinite one-tape machine with a designated halt state and moves L,R. Multiple halts can be merged and a stay can be simulated by a move out and back with an intermediate state. Encode states in k bits and symbols in h bits using their list indices, starting with blank at index zero. Each width is the ceiling of the binary logarithm of the corresponding count with minimum one.

Represent one tape square by a block of k state bits then h data bits. All state fields are zero except that the head block contains the current state code, which may itself be zero. A gap before this block locates the head. The physical stacks hold the bits outward from the gap, with implicit zeros beyond their ends. The orientation o says which physical side is named R. At entry o=R. A physical pop p uses logical R if p=o and L otherwise. By Section 9.3 the next orientation is opposite(p). The compiler knows the orientation throughout a prescribed sequence of moves.

The initial payload consists of the input blocks with the start state in the first block. For empty input use one blank block. Starting with P and processing payload bits in reverse order, replace the current tail U for each bit x by

    ⟨P,⟨P,M_(index(x,R,E))(Dʰ(F★),U)⟩⟩.

The unused initial-cell action is a width header Dʰ(F★), the same value as Jump when h=2. This is the only change to the earlier side-track seed. For h>2 it is allowed as an extra inert action only in initial cells. It is sealed and its call fails on the sealed tag argument. The selected path only checks the old tag fork and never enters that action. The final X has exactly the payload on the right and an empty left stack. Output the single closed term P₀·X.

Compile each bit operation to a menu with one known logical pop side. For each allowed read bit s the operation specifies a written bit w and a continuation. Fill the three corresponding slots for a=E,L,R, using that same continuation, and leave everything else missing. Omit prefixes of unused codes. Copy writes s. A fixed overwrite writes the specified bit for either read. The operation tree A₀ is obtained by expanding the following finite procedure up to its next jump or stop.

1. Cross k bits to the right, branching on their code and writing zeros. A halt code leads to stop.
2. Cross h bits to the right, copying and branching on their code. The two codes now select exactly one table entry at compilation time.
3. Cross h left copying, then h right overwriting with the selected symbol in order. The gap is at the next block. For a left move cross another 2(k+h) left copying.
4. Cross k right writing the new state, then k left copying. Jump.

The gap, fields and orientation are restored at the new head. The last physical pop is L, hence the jump always reenters with o=R. One nonhalting step costs 3(k+h) crossings for R and 5(k+h) for L. Recognizing halt takes k more. All choices of next state, symbol, direction, code width and bit operations occur in the closed S action tree. No use of an unbounded register in the reader is required.

**Simulation proof.** At each reachable menu on a valid path, the actual top bit determines a unique allowed write and continuation, and the returned pointer determines exactly one populated variant. Conversely a successful crossing must use that variant by Section 9.3. A pending computation may hide it, but cannot validate another. Induction through the four stages and then on machine steps proves that every accepted finite path is a genuine halting computation. If the machine halts, its path requires only finitely many permanent labels. Fairness exposes them all. Parallel ticks are fair and serialize into innermost steps, proving the theorem subject to the promised first-order description below.

## 9.5 One first-order formula

The following is a formula specification by finite expansion. It also avoids assuming a general automaton-to-logic conversion in the wrong direction. Use the two child relations and ancestor. Being normal is first-order here. It says there is no node in the subtree with three successive left edges ending at a leaf S. This is exactly the absence of a redex. Thus all four local labels are first-order.

Existentially choose a final F node. Its ancestors in order supply the word of edges taken from root to that node, excluding the node itself. Require the alphabet 0,1,r,l of Section 9.1, including the directions specified there. All sibling tests below are at bounded distances in this **labelled** tree. Computing a label from the raw tree may involve its entire subtree.

Require at least one l. The path starts with 1. The first l has zero-based index 8. At **every** l, the seven preceding edges together with this l form

    five binary edges for a nonpadding slot, then 0 r l.

Decode the slot (d,s,w,a) by a fixed disjunction over 24 alternatives, with j as in Section 9.2. For consecutive l positions, take the interval after the earlier l up to but excluding the start of the later eight-edge segment, requiring that the segments do not overlap. It must have the form Seek(d) followed by either nothing or Jump. After the last l require Seek(d) followed by one r to the final F. The parameters in each case belong solely to the earlier or last l whose suffix is being checked.

Here is the entire interval language. Juxtaposition concatenates, ε is empty and O is an optional r. In this display Bₑ is permitted only for (s,a)=(0,E). A superscript j on r means exactly j repetitions.

    O       = ε | r
    Bₑ      = r r 0 r 0 rʲ 0
    Seek(E) = (O 0)* Bₑ
    Seek(R) = Bₑ | O 1 (1 | r) 1_cell 0 rʲ 0
    Seek(L) = (O 1 0_L)* ( Bₑ | O 1 0_R Seek(R)
                              | O 1 0_E Seek(E) | O 0_wrap Seek(E) )
    Jump    = r r 0 r 0 (O 0)* r r 1

Subscripts are guards, with no extra edges. At 1_cell the left sibling of the chosen child must begin with k right-active edges to F for some k<12 whose tag has first two fields (s,a). At 0_c for c=L,R,E the right sibling must be F, and its left child must begin with k right-active edges to F for a tag whose third field is c. At 0_wrap the right sibling must be R. This exhausts the cases in Section 9.3. In particular a missing rest label cannot count as evidence of the empty form.

Only two unbounded repetitions occur. On its designated interval (O 0)* permits only r and 0, with every r immediately followed there by 0. For (O 1 0_L)* allow only r,1,0, require each r immediately followed by 1, each 1 immediately followed by a guarded 0, and each 0 immediately preceded by 1, all within the interval. These conditions include empty intervals. They are sufficient by scanning from the first edge. Concatenations quantify over a fixed number of split points, allowing the endpoint as a boundary. Consecutive l positions are defined by absence of an intervening l. All these quantifiers range over **nodes**, with their order on this path supplied by ancestor. There are no set variables or quantifiers over runs.

On encoded snapshots a path satisfying these conditions follows the simulation. At each slot the histories force its launch and search. The next action must start with a fork for another slot, r to F for stop, or r r for jump. These possibilities are disjoint once exposed. The guards force precisely the tests of Section 9.3, so induction over the ordered l positions gives soundness even on partially developed trees. Conversely the unique legal halting route has these intervals when sufficiently developed. The Python reader uses the forced choices directly. Its behavior on arbitrary unrelated trees need not implement existential search over ambiguous paths.

**Why this strengthens the observer restriction.** The formula checks an unbounded witness, but cannot carry an arbitrary finite automaton state along it. First-order logic with ancestor on these trees is a proper subclass of regular tests. To see inclusion, mark the nodes assigned to the finitely many variables by bits. A bottom-up automaton can check uniqueness and each atomic relation, including ancestry, by recording which marks occur below a node and whether the required relation has been witnessed. Use Boolean closure and projection for quantification. For strictness consider left combs with an even number of applications. This is regular by a parity toggle. Each comb is described by a finite linear order of its spine positions, with a right leaf at each application and a final bottom leaf. Child, ancestor and leaf are first-order definable by order, successor, endpoint and a finite case split on node type. A formula for comb parity would give one for parity of finite orders. For quantifier depth t, orders of lengths at least 2^t−1 agree on all such sentences. In the t-round comparison game maintain corresponding open gaps of equal size or both at least 2^r−1 when r rounds remain. Match a choice near an end by the same distance if that distance is below 2^(r−1)−1, and otherwise leave at least that many positions on both sides. Equal gaps can be matched exactly. Repeated choices match their mates. The resulting partial order isomorphism preserves atomic formulas, and induction on the remaining quantifiers gives the stated agreement. Consecutive sufficiently large lengths contradict parity.

The restriction is on allowed observers. No lower bound for the particular language of the frozen paper is claimed. More importantly, changing the simulated transition table changes the populated S instructions, with no change to the formula. The reader checks local consistency at each crossing. This still leaves a genuine objection if the desired criterion forbids checking long paths at all.

## 9.6 Costs and checks

For n payload bits and u crossings the height of the chain of previous environments is O(n+u), with at most a constant number of wrappers per crossing. Each search or restart follows such a chain and inspects bounded tags. Parallel innermost evaluation therefore exposes the corresponding valid prefix in O(1+u(n+u)) ticks. This is a depth bound. The machine-specific instruction tree is prebuilt and normal. Each level has at most six populated slots and constant additional syntax. Its expanded size is O(6^(5(k+h)+k)), a coarse polynomial in the explicit state and alphabet counts. Each input bit adds two base copies and a constant amount of syntax beyond the single previous tail. For fixed machine the expanded input is linear in n, with a potentially enormous constant. Neither the tick count nor the use of sharing bounds the total parallel work by a polynomial.

The programs take only Python's standard library. From this directory run **python test_inline.py** with assertions enabled. The encoder is inline.py. Its outputs use only the S leaf and ordered application. The file readout.py uses only the fixed slot and tag alphabets and a shape accessor. The optional events are for verification. No event feeds data back to the reader.

| Machine | Inputs | Tick queried | Accepted | Completed resets per input |
|---|---:|---:|---:|---:|
| Binary increment | 31 | 32,768 | 31 | 5–17 |
| Rightward drift | 31 | 4,096 | 0 | 9–10 |
| Halt on initial 1, loop otherwise | 31 | 4,096 | 15 | 1–5 |

Each suite used all binary words of lengths 0 through 4. Empty input for increment represents zero. The reference replay checked output with leading zeros preserved up to the original width, allowing overflow. At each reset it compared the two stacks, orientation, head and encoded tape to a separate machine simulation. In the drift machine every transition preserves the symbol and state and moves right, proving nonhalting independently of the budget.

The parallel query is lazy. For a subtree and a tick budget, star.py computes a returned value with exact latency or reports no return within budget. Two children run concurrently, giving maximum latency, then a pair application takes one tick and continues on the contractum. The negative shortcuts are precisely the failure cases of Section 9.1. While either child remains nonnormal the root cannot fire, so passing the unchanged budget down to such a child gives its exact snapshot. Induction on budget and subtree size justifies the accessor. The test then realizes the consulted part as a concrete single-step innermost reduct by doing the required contractions and leaving unrelated work pending. It repeats the readout there. For all 46 acceptances intervals.py also verifies the resulting path against Section 9.5. These sparse reducts are separate witnesses. The entire parallel snapshots were not materialized.

For input 1111 the following sizes count expanded S leaves, distinct reachable nodes including the leaf after sharing identical subtrees, and height in edges.

| Machine | Seed leaves | Seed nodes | Height | Sparse reduct nodes | Sparse height |
|---|---:|---:|---:|---:|---:|
| Increment | 20,916,577,857,937,352,203,842 | 5,253 | 691 | 70,951 | 14,445 |
| Drift | 8,499,967,618 | 1,030 | 262 | 15,280 | 4,174 |
| Initial bit test | 2,160,912,795,219,564,626 | 2,750 | 553 | 5,251 | 919 |

The command **python local_checks.py** realizes the two alternatives of Section 9.3 with A set to stop. It contracts individual redexes at explicit positions. Each branch exposes the stop fork, and only the proposal 1 passes. It also compares the lazy labels with directly reduced full parallel trees, using sharing, on all active paths through tick 16 for three inputs per machine. All 153 snapshots agreed.

These are regression tests of the construction. The general assertions rest on the proofs. Section 9.8 below treats unrestricted reachability with a different test.

## 9.7 A fixed final-tape decoder

The output convention is a tape indexed relative to the halting head, in the input alphabet's numeric codes, zero for blank. Return the halt state code, the data width, and all nonzero squares with their signed offsets. This representation does not require the transition table. Renaming symbols uses the original enumeration. The small addition to the initial cell in Section 9.4 makes the width available even when the initial control already halts.

**Recovering an argument.** In any accepted innermost snapshot the initial fork's left child is a reduct of G·X and the final stop fork's left child a reduct of G·Y. In either case, for argument z, the possible stages are

    G·z,      D(z)·D(z),      [D(z)] r,     r a reduct of z·D(z).

The first two have normal operands and are distinguished by the first field of the function, [S] or S. In the last the right child fails and the left bracket still contains D(z). These three bounded projections recover z exactly. In X the first payload cell always exists. Strip its bounded tag and count D layers on its header down to F★. This gives h. The decoder uses the recovered X only for this width.

**Reading the stacks.** The accepting path records each slot's five bits. Retain the expected read bits since the last jump, or since entry when there is no jump. At halt they are exactly the k state bits erased during the terminal scan. They give both k and the state code. Each of those last k operations was a physical right crossing with write zero. Thus Y.R is the physical left stack starting with k zeros and Y.L is the physical right stack starting at the scanned block's data. Compute these two words by the structural equations of Section 9.3, inspecting the cell tag and descending to just one older link per iteration. A wrapper before a plain environment has one D, the base two. A plain history starts with a pair. An empty-pop rest has first field S and an ordinary rest a pair. The tag count ends at the pair with first field an action. These tests use constructors of normal values.

Drop the k initial zeros on the left and reverse the rest. Prefix the recovered state bits to the right word. Pad the far ends with zeros to multiples of k+h and split at that length with the first right block numbered zero. Discard the first k bits per block for the tape output. By the stack invariant and the terminal scan, this restores the tape at the last machine boundary, including implicit blanks on both ends. Encoded accepting paths all describe this same computation. The guarded case follows from Section 9.8.

**Time.** On a raw N-node tree, compute normality and the finite sibling tests bottom up, then traverse from the root with the fixed path automaton, propagating the state to each possible child once and keeping a successful address. There is only one root path to any node. This costs O(N) for either set of tests. The remaining address scan and link descents each take O(N) time. Each stack follows strict subtree links, and the constant tag alphabet bounds its local work. A sequential block listing with a head mark therefore takes O(N) time on a word RAM. Writing signed offsets in binary costs at most O(N log(N+2)) bit output. The reference program uses a dictionary for nonblanks. An ordered list suffices for the bound. N counts **expanded** nodes. A compact DAG can require more than linear time in its compressed size. No simulation or earlier snapshot is an input to the decoder.

## 9.8 Unrestricted reductions

**Theorem 3, unrestricted part.** For the same encoder there is a fixed first-order test Φ⁺ on ordered application trees with ancestor such that the machine halts exactly when some unrestricted reduct passes Φ⁺. Every reduct passing it yields the correct final tape by Section 9.7. This is an existence statement. The guards need not persist, even under further innermost steps.

Use the same path segments as in Section 9.5. Refer to the *role* of each edge in those segments, keeping the same interval quantifiers. Require the following additional tests.

1. At each F with only one arm used, require IR on the other arm. At the stop fork and at the terminal fork of any old tag inspection require IR on both arms. Unary edges are unchanged.
2. At 0_wrap keep the right R and require IR on its active child. At 0_c inspect the right cell's left tag as before and require IR+ on that cell fork's right child.
3. At 1_cell develop both arms. On the left check the old tag, ending with the two IR tests. On the right require the fresh fork, with a stronger check **J★** on its right child. The ordinary IR guard suffices at the fresh fork after an empty pop.

J★ tests an innermost redex of form

    ⟨u,m⟩·y,    u and y pairs, first(y) a pair,
                m a pair with first(m) a bracket.

Here first means the first field of a pair. At the intended site this is Z·Y with Z=⟨U,W⟩ and Y=⟨X,Z⟩. The new field test matters. The right arm of the old fork is now developed, so Section 7's instruction to freeze that arm cannot be used verbatim. All tests use bounded constructor paths and normality, hence preserve first-order definability.

**Fork argument.** By Lemmas 4 and 5 a split at a genuine fork with two failing children leaves both children right-failing forever, excluding IR on either. Before any split the two arms are independent reducts. This settles all ordinary forks, including the root, menu, launch, history, base, jump, fresh and terminal forks whenever an arm is reserved. No assertion of confluence of the observations is needed.

For the other forks the following generalization of Lemma 6 is useful. Let the original children be l,c, both failed, with the property that whenever l reaches S a b, b fails. If no reduct of c passes a predicate J implying IR, a split makes it impossible to read the right subtree as F with its own right child satisfying J. It also makes an R reading of that subtree impossible. Indeed the first split gives right subtree b′ c′ with both operands failed and c′ a reduct of c. A step at that subtree's root makes its new right child right-failing. A later split at the parent puts the previous right subtree, itself right-failing, in that position. At a later parent split the left arm is right-failing, so its final argument again fails. Lemmas 4 and 5 preserve these facts throughout the intervening steps. Thus the right subtree stays F and the grandchild cannot pass J. For the exclusion of R alone no hypothesis on J is needed.

Apply this argument at the three branching inspections.

| Inspection | Original l and c | Why a false reading is excluded |
|---|---|---|
| 0_wrap | H·W and the rest applied to W | After a split the right subtree stays F. Without a split an ordinary rest has only – then F, remaining F even after its own split. |
| 0_c | V·W and Mₖ(C,U)·W | Use J=IR+. Initially W has first field a bracket. At the next redex the first function field is the pair Iₖ(C). Later the root is right-failing. |
| 1_cell | Iₖ(C)·Z and W·Z | Use J=J★. Initially W has first field a bracket. At the next redex ⟨Iⱼ(A),Z⟩·Y the second function field Z has first field U, a pair. Later the root is right-failing. |

For every l here the initial call on normal operands has three arguments. Its first contraction produces a right-failing application. For environments this follows from the wrapper or the two failing branches of a plain pair, and for tags from D or the G call on the right. Hence reaching S a b implies failure of b. The intermediate redexes cited in the table have normal operands and are forced. This also explains why the additional J★ condition examines the second function field.

**Remaining positions.** Every pre-exposure stage in Section 9.3 has forced local steps on normal operands, except the intervening left computation at J, where the enclosing application has four spine arguments until that computation finishes. The temporary L is never a legal exit there. Every exposed unary R of D or G has a single-bracket left child and a failed right child. No root step is possible. At the R of J the left operand is instead ⟨[X],W⟩. A further root contraction on failed r gives ([X] r)(W r), permanently F by Lemmas 4 and 5. At the launch L, if X·W reaches S a b, b fails as just proved. Contracting with the normal right child c therefore gives (a c)(b c) with failed right child. By Lemma 5 the L is lost permanently. No other position asks for L. A split at an F stays F and cannot counterfeit a unary exit. In particular a plain environment cannot impersonate a wrapper, nor a wrapper a base after just one unary step. The two r edges of the base lead to the forced P₀ fork. A jump's second r cannot be an F, and a stop's fork cannot turn into r.

Starting at the root of a successful derivation, project each tested child to independent reducts until the first extra root step at the position. The exclusions above show that such a step cannot have occurred at a successfully tested position. Induct on the remaining finite derivation, including the bounded sibling tests. The search, state fields and transitions are consequently those proved in Sections 9.3 and 9.4. At the initial and terminal forks the left calls G·X and G·Y are guarded by IR. Their first contraction can leave IR, as D(X)·D(X) or D(Y)·D(Y), respectively. In either of these two stages the argument extraction in Section 9.7 is exact. This proves soundness and correct decoding.

**Witness.** For a halting run expand the prescribed route by innermost steps only. At each one-arm fork leave the sibling at its original pair call. At an old tag inspection expand exactly to its terminal fork, leaving both calls unopened. At 0_wrap contract the wrapper once. At 0_c the reserved W·Z passes IR+, and at 1_cell the reserved Z·Y passes J★. At an empty exit reserve D(W)·Y. At stop leave the two G calls untouched. All these reservations are disjoint from subsequent required work. The finite construction witnesses Φ⁺. The code in paths.py constructs such a reduct from the original seed using only the path address as a guide.

## 9.9 Executable first-order check

Use a finite alphabet of twelve letters. The undecorated forms are r,l,0,1. Decorate 0 by W if its right sibling is R, or by the other pointer E,L,R if that sibling is F with a readable tag in its left child. Decorate 1 by the old bit and tail side if its left sibling is a readable tag. In either case a readable tag is a run of fewer than twelve r edges ending at the first F. Use a plain letter if no decoration applies. Tags always have a side as tail. The slot parameters are exactly the first five binary edges of a segment, so they need no external annotation. On unrelated trees with impossible paths reject edges outside the four allowed directions.

Here is the transition scheme of dfa.py. Each omitted transition goes to a rejecting sink which loops on every letter. Ignore decorations except when explicitly requested.

* Start reads 1 and enters an empty five-bit buffer. Fill it with binary edges, reject values 24 through 31 and retain the selected slot i. Consume 0 r l, then enter the seek state d for i.
* In a seek state one r sets a wrapper flag. A second r enters the empty suffix, allowed only on (s,a)=(0,E). Consume 0 r 0 there and start the fresh count. Otherwise use the next edge under the current pointer with wrapper flag cleared.
* E consumes 0 and repeats. L takes 0W to E or 1 followed by 0 decorated with c to seek c. R consumes 1, then either 1 or r, then 1 decorated by exactly (s,a), then 0, starting the fresh count.
* The count consumes j copies of r and a 0. At the resulting action boundary a binary edge starts the next five-bit buffer with that bit already stored. An r goes to the sole final state. A word ending there is tested at a final F node.
* From the final state a further r starts the remaining jump suffix 0 r 0 (O 0)* r r 1. After 0 r 0, loop on 0. On r remember one r, take 0 back to that loop or r then 1 to an empty five-bit buffer.

Thus the two wrappers and the start of a jump are disambiguated by a second r. Direct induction over buffer length, seek exits and countdown establishes the interval language of Section 9.5. The implementation in paths.py computes only decorations consulted at the current state. A missing required decoration rejects. For the guarded extension the indicated extra checks are imposed at the roles in Section 9.8. The monoid calculation below concerns the plain word language. First-order definability of the guarded extension follows separately by the interval construction.

**Finite certificate.** Enumerate reachable states starting at the initial state, including the sink. Refine final/nonfinal classes by successor classes until stable. Induction on distinguishing word length identifies this quotient with the minimal DFA. The program obtains 309 reachable states, 231 after minimization. Regard each letter as a map on the 231 states. Start with identity and close by postcomposition with each letter. This includes only word maps and includes every word map by induction on length. For each distinct map x iterate powers until equality of successive powers, rejecting the certificate if no equality occurs through the number of states. A map has eventual consecutive equality precisely when every directed cycle is a fixed point. Its longest transient chain is shorter than the number of states.

| Least positive n with xⁿ = xⁿ⁺¹ | 1 | 2 | 3 | 4 | 5 | 6 | 9 | 12 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Maps | 315 | 55,288 | 60 | 21 | 8 | 1 | 5 | 1 |

All **55,699** transformations satisfy x¹²=x¹³. The minimized transition monoid is the syntactic monoid, since two words induce different transformations exactly when some reachable left context and distinguishing right context separate them. By Schützenberger's theorem aperiodicity gives a star-free language. By McNaughton and Papert the star-free language is first-order definable over positions with order and letter predicates. See [Diekert and Gastin, First-order definable languages](https://lsv.ens-paris-saclay.fr/Publis/PAPERS/PDF/DG-WT08.pdf). The independent direct formula in Section 9.5 requires neither the computation nor these equivalences.

To lift a word formula to the tree, quantify one endpoint and restrict position variables to its strict ancestors. Each next edge is determined by which child contains or equals the endpoint. Normality excludes a descendant or self with exactly three successive left edges ending at the S leaf. Labels, bounded tag chains, IR, IR+ and J★ are consequently first-order over the raw tree with child and ancestor. Pull back each letter predicate by these definitions and require the endpoint test. No path set is quantified.

**Comparison.** On the 46 positive sparse trees, verify.py enumerates all DFA-accepted addresses and compares them with the reader's singleton address. On the other 47 it checks emptiness. It rebuilds a guarded reduct for every positive case from the original seed, checks its unique guarded address and compares both decoded tapes to an independent execution of the input machine. Six immediate-halt inputs additionally test one-bit and three-bit alphabets. The two local copy proposals in local_checks.py are embedded in actual menu expansions. Both expose a stop, while only the correct one is accepted by either path test. This is a program check of particular trees. The all-orders assertion is proved by the fork argument.
