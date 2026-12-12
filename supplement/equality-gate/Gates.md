# A two-way gate in pure S

**G1 and G2 at the selected call. G3 remains open.** This is a separate innermost construction. A local equality gate can be built from S. On either wrong offer there is no application of the protected packet anywhere in the gate's reduct, even if we inspect all branches, for every finite innermost schedule. Both right offers release that packet under fairness. Three such comparisons can be composed at a tape crossing. The old cell tag used for navigation now has only three values E,L,R. It contains neither the stored bit nor the tail pointer. The detector no longer compares either field.

There is an important quantifier here. The statement about nonrelease starts at **the selected discriminator applied to its offer**. The proof does not say that the entire menu entry, search tree or S universe is free of copies of the continuation. Other cells can also receive a copy. Section 8 gives an explicit bypass outside the selected call. Thus a requirement to sterilize the entire wrong slot would be stronger and is unresolved. Nothing here settles reachability of arbitrary patterns with unbounded holes.

## 1. Setting

An application has ordered left and right children. Use [x]=S x, ⟨x,y⟩=S x y, D(x)=⟨S,x⟩. Values are S and the bracket and pair constructors on values. Calls on values are written f·z. The only contraction is

    ⟨u,v⟩·z → (u·z) (v·z).

Throughout this note the operands of a contracting call must be normal. Fairness eventually performs every enabled innermost contraction. Parallel ticks contract the currently enabled redexes. Distinct innermost redexes are disjoint, so each tick serializes and that serialization is fair. A failure means there is no finite innermost return to a normal form. A failure stays nonnormal. If a child fails, the parent cannot contract. When both children return, their values are independent of order by the commuting-square induction of Lemma 0 of the frozen paper.

We use Lemma 1 of that paper. A value belongs to Q if it contains a pair. A pair is sealed if its first field is in Q or its second field is sealed. Good values are S, every bracket, and D(g) for good g. A sealed function fails on every Q input. A function outside the good class fails on sealed arguments. To recall the argument, any returned call retains its argument as a subterm. A returning non-S call gives a pair. For a returning pair call on Q, if the first field is S the result has the argument as its first field. Otherwise the final call is another returning pair call with a smaller derivation. The result is therefore sealed. A bracket belonging to Q also gives a sealed result on Q. In a smallest returning sealed call on Q the sealed second field would already contradict minimality, and a first field in Q would return a sealed function that must itself return on Q. Finally on sealed input a bad child fails by induction, and two good fields with the first different from S give a sealed left result, which fails on the right result. Good functions return by structural induction.

Labels F,R,L,– mean both children nonnormal, only right, only left, neither, respectively. A leaf has a dash. In path words 0 and 1 select the left and right children of F, r and l select the nonnormal child at R and L. Testing a path never schedules a step. A failed label test produces no answer on this snapshot.

## 2. The local equality gate

Define the following closed values or constructors. The packet T is an arbitrary normal pair ⟨C,X⟩ with C and X sealed. In particular T is sealed.

    G = ⟨[S],[S]⟩            B = ⟨[S],S⟩
    K = ⟨[G],[G]⟩
    O₀ = ⟨[K],S⟩             O₁ = ⟨G,G⟩
    W₀(T) = ⟨G,[T]⟩          W₁(T) = [T]
    J(t) = ⟨D([t]),⟨t,D([t])⟩⟩
    Y₀(T) = D(⟨T,[W₀(T)]⟩)   Y₁(T) = J(T)

O is the stored discriminator. W is the offer. Y is the new link after a match. Indices are meta-notation for syntax. No bit, equality test or other symbol has been added to S.

**Gate theorem.** In the innermost development of Oᵢ·Wⱼ(T), the following hold.

* If i≠j no reduct has the packet T applied to an argument, nor does it take a step inside T. In particular no C·Yⱼ(T) is launched by that packet.
* If i=j the development exposes T·Yⱼ(T) and its contraction gives (C·Yⱼ(T)) (X·Yⱼ(T)) under every fair schedule. The two child calls fail. Their fork is permanent.
* The single path test **1 r l l r l or r l**, ending at a packet call or its reduct, works without knowing i or j. Either successful route leads to a reduct of that indicated call, and no route passes on a mismatch. An unfinished computation can delay the route.

Here “exposes” at a parallel tick means a subterm present at a tick boundary. A packet call may be reduced before the entire path to it is readable. We prove both its actual occurrence and the later persistent access to its development. For a precise nonrelease statement mark the packet's occurrences before copying. In the mismatch formulas below every such occurrence stays inside a normal value and is never in function position as an applied packet. The tests in truth.py additionally use ordinary unmarked syntax with distinct concrete payloads.

### Two identities

For any value z,

    G·z → D(z)·D(z) → [D(z)] (z·D(z)).

If z=[t] the last term is exactly J(t), a normal value. If z is sealed then z·D(z) fails, so the second step gives permanent R. Whenever t and h are sealed,

    J(t)·h → (D([t])·h) (⟨t,D([t])⟩·h)
    D([t])·h → [h] ([t]·h) = ⟨h,⟨t,h⟩⟩
    ⟨t,D([t])⟩·h → (t·h) (D([t])·h).

Thus J(t) on h gives r l to t·h after the two returning siblings finish. The initial F labels at these two forks may be temporary. Only the final R then L are requested.

### The two mismatches

For i=0, j=1 put W=[T]. Then

    O₀·W → ⟨K,W⟩·[W] → (K·[W]) (W·[W]).

The right child is a normal pair. The left child is a trap. For any bracket b, with Z=⟨G,b⟩,

    K·b → ⟨G,b⟩·Z → (G·Z) (b·Z).

Z is sealed. For every n≥0, G·Dⁿ(Z) takes the two G steps above and requests Dⁿ(Z)·Dⁿ⁺¹(Z). Each D layer peels by D(f)·h → [h] (f·h). At the bottom,

    Z·Dⁿ⁺¹(Z) → (G·Dⁿ⁺¹(Z)) (b·Dⁿ⁺¹(Z)).

The second child is normal. The first starts the next round. All pending applications wait forever on their failing child. With b=[W], no step opens W's payload. This inductively exhausts the active positions of the trap. The gate itself has only dashes then L. Neither exit works.

For i=1, j=0 put W=⟨G,[T]⟩. Then

    O₁·W → (G·W) (G·W).

Both children follow exactly the preceding infinite recurrence with Z=W and b=[T]. At every bottom step the right child [T]·h is the normal pair ⟨T,h⟩, with the other child failing. Consequently this pair is never itself applied. No interleaving of the two independent recurrences opens T. The gate is F. After 1 r l the reader is at G·D(W), whose labels are dashes then R. The required second l cannot succeed. The r l alternative fails at the initial F.

These arguments cover *every* innermost prefix, including unfair ones. They do not infer absence merely from a long simulation.

### The two matches

For i=j=1 let W=[T]. Both children in

    O₁·W → (G·W) (G·W) →* J(T)·J(T)

return by exactly two contractions each. Now use the J identity with h=J(T). This gives r l to T·Y₁(T). Before the root contraction of J(T)·J(T), an early R or F can have only a G·[T] development on its active right. Those stages have label – throughout. Neither r l nor 1 r can finish there. After the contraction the initial F of J(T)·J(T) has right child ⟨T,D([T])⟩·J(T), with labels –, F or L, never R. Thus the alternative starting 1 r cannot pass there either.

For i=j=0 let W=⟨G,[T]⟩ and H=⟨T,[W]⟩. The two O₀ steps give

    (K·[W]) (W·[W]).

The trap on the left fails. On the right,

    W·[W] → (G·[W]) H →* J(W)·H
    J(W)·H → (D([W])·H) (⟨W,D([W])⟩·H)
    ⟨W,D([W])⟩·H → (W·H) (D([W])·H)
    W·H → (G·H) ([T]·H)
    G·H → D(H)·D(H) → [D(H)] (H·D(H))
    H·D(H) → (T·D(H)) ([W]·D(H)).

The two bracket calls in the last three lines are normal. T·D(H) fails. Thus the route is 1 r l l r l and its target is T·Y₀(T). The early left-active development (G·[W]) H cannot supply the required r. At the initial O₀ fork the right child fails, so the root stays F.

In both cases T·Y → (C·Y) (X·Y) is an actual contraction on normal operands. All required passing labels persist, because at the two temporary forks we wait for the returning sibling to become normal. Each required step on the selected route is eventually enabled and then taken under fairness. This proves the theorem.

**Why the earlier obstruction does not apply.** All four whole calls fail. The discriminating event occurs *inside* a divergent computation. The successful route uses the finite return of G on a bracket. The mismatch sends G onto a sealed argument in the infinite recurrence. The gate is not an equality matrix of whole-call returns. This is exactly where the finite and infinite computations meet.

## 3. Three local gates per crossing

A stack pop reports a bit s and remaining pointer a. An empty pop reports (0,E). The pointer codes are E=10, L=00 and R=01. Thus the response to be tested has three bits, s followed by the two bits of the code for a. For bits b₀b₁b₂ define a record with final component k by

    Rec(b₀b₁b₂,k) = ⟨O_b₀,⟨O_b₁,⟨O_b₂,k⟩⟩⟩.

Use the shorthand Rec(w,t,k) for the bit w followed by the code of t. On a Q argument the three exits to discriminators are 0, 10, 110, and the exit to k is 111 when k fails there. The machine stores a new record for the next read of the newly written bit.

### Projection of a link

Both return links in Section 2 have the same interface. On any argument z in Q,

    Y₀(T)·z → [z] (⟨T,[W₀]⟩·z)
    ⟨T,[W₀]⟩·z → (T·z) ([W₀]·z).

For Y₁(T) use the J identity. That identity needs only failure of t·h for the two requested labels, which holds for sealed t on every Q input. Each case gives r l to T·z, then 0 to C·z or 1 to X·z. The same is true of the inert initial box D(⟨T,[S]⟩). Write Box(C,X) for any of these representations. Its actual choice is retained in the term. A full link consists of three nested boxes. On a Q argument its path to the underlying X is

    U = (r l 1)³.

The outermost C of a full link used for new storage is a record. It is accessible by r l 0. The previous two C's are sealed instructions from earlier checks. Their presence does not modify the projection.

### Launch and commit terms

Use

    J_c = ⟨B,[c]⟩                 L_c = ⟨[J_c],S⟩
    Λ₀ = L_G                      Λ₁ = B
    Launch(b,C) = ⟨[Λ_b],[C]⟩.

For a sealed value x and Z=⟨c,[x]⟩ with c in Q, the literal development is

    L_c·x → ⟨J_c,x⟩·[x] → (J_c·[x]) (x·[x])
    J_c·[x] → (B·[x]) Z
             → (D([x])·[[x]]) Z
             → ⟨[[x]],⟨x,[[x]]⟩⟩·Z
             → ([[x]]·Z) (⟨x,[[x]]⟩·Z)
    ⟨x,[[x]]⟩·Z → (x·Z) ([[x]]·Z).

Both occurrences of [[x]]·Z are normal. The sibling x·[x] fails. Thus 0 r l reaches x·Z. The temporary L at J_c cannot satisfy the required r. For b=1 use B·x → D(x)·[x] → [[x]] (x·[x]), giving r. Finally for packet T=⟨C,X⟩,

    Launch(b,C)·X → ⟨Λ_b,X⟩·T → (Λ_b·T) (X·T).

The left call gives T·W_b(T) by the preceding two identities. One further contraction of T·W_b(T) has right child X·W_b(T). Hence a generic launch path is 0 (0 r l | r) 1. Its alternatives are disjoint by the F of L_G and R of B on sealed T. This path does not consult b. The two possible shape classes also allow a fixed gate exit without consulting b.

The only navigation tag still needed is c in E,L,R, in that order, numbered 0,1,2. Put

    I_c(A) = D^index(c)(⟨A,G⟩)
    M_c(A,V) = ⟨[I_c(A)],[V]⟩
    Commit(c,A) = L_[I_c(A)].

The commit call on the full link V therefore reaches V·M_c(A,V) by 0 r l. Notice that **neither a stored bit nor a tail side appears in I**. The field c names the other stack, as defined below.

### Compiling a slot

The same 24 slots are enumerated in lexicographic order (d,s,w,a) over LR × 01 × 01 × ELR, then padded to 32. A populated slot proposing pop d, read s, write w, remaining pointer a and next action A contains the following value, where b₀b₁b₂ is the proposed response.

    C₃ = Rec(w, opposite(d), Commit(a,A))
    C₂ = Launch(b₂,C₃)
    C₁ = Launch(b₁,C₂)
    C₀ = Launch(b₀,C₁).

Missing slots contain D(G). The menu is a depth-five perfect binary pairing tree. Stop is D(O₁). Jump is D²(O₁). Let A₀ be the initial menu and define

    P₀ = ⟨Rec(0,E,Stop),⟨G,A₀⟩⟩     P = D²(P₀).

There is no recursive S constant. Jumps end the finite action tree. Each Launch and each Commit is sealed. Records are sealed since the first field is a pair. Their final components in this construction are sealed. The two Λ cases fail on sealed packets. Stop, Jump, the menus, P₀ and P are sealed. The first field of a packet, a box core or a cell belongs to Q, and D preserves sealing. These facts justify the failure conditions in the routes. The G child of the base's right pair may return on a bracket offer. In that case the reader uses only the **left** base exit. The right pair as a whole still fails because A₀ is sealed.

## 4. Tape equations and the repeated search

Write bare environments as follows. H,V,U₀ below denote full links. The underlying environment of a link V is denoted val(V). The name U₀ here denotes a value, distinct from the path U.

    P                                  both stacks empty
    X = ⟨H,⟨V,M_c(A,U₀)⟩⟩             ordinary
    X = ⟨H,D(M_c(A,U₀))⟩               after an empty pop

A single D around a nonbase bare environment at restart preserves its meaning. The outer record of H stores a bit w and tail side t. Define

    X.R = w :: val(U₀).t
    X.L = val(V).c                  in the ordinary case
    X.L = empty                     after an empty pop
    X.E = empty                     for every X.

All links go to older environments. They are copies of ordinary syntax. No pointer identity test is performed.

**Initialization.** For an inert link Link(w,X) form three nested initial boxes with components Stop, Stop, Rec(w,R,Stop) from the innermost out, with X at the bottom. Starting with P, for each input payload bit w in reverse order put

    X ← ⟨Link(w,P),⟨Link(0,P),M_E(Dʰ(O₁),Link(0,X))⟩⟩.

The inert header stores the data width h. The input convention in Section 6 gives at least one bit. The original payload goes on the right, the left is empty, and the previous tail occurs once. Output the single initial term P₀·X. Its path 11 reaches A₀·X.

**Search with a fixed argument z.** During a query z is W₀ or W₁, and during a commit it is a fresh M. All are in Q. At the current environment on z strip an optional D by r. Two successive r edges instead identify P, with the path then at P₀·z. At a plain nonbase call on z there is one fork, to H·z and the rest on z. The ordinary rest forks to V·z and M·z. The empty-pop rest gives r to M·z. The first labels at these positions are dashes. Once present, these distinctions persist by failure of the indicated branches.

* For E follow 0 U to the history's environment and repeat E until the base.
* For L with ordinary rest go 1 and inspect the right sibling M·z at the next fork. Its navigation tag gives c. Continue by 0 U with pointer c. For L with an empty-pop rest test R on that rest, take 0 U from the plain environment, and continue with E.
* For R in query number i=0,1,2, take 0 r l 0 to the outer record of H, then 1ⁱ 0 to the discriminator O at index i. At the base use the left record of P₀ by 0 followed by 1ⁱ 0, for any pointer. This implements the implicit zero with empty tail.
* For R during commit use the data branch, taking 1 then 1 or r to the old cell. At the base instead take 1 0 from P₀ to G on the fresh cell.

For the sibling inspection, with Z=⟨U₀,z⟩,

    M_c(A,U₀)·z → ⟨I_c(A),z⟩·Z → (I_c(A)·Z) (z·Z).

Z is sealed. When z is a bracket the right call is normal, giving L. For a zero offer or a commit it fails, giving F. Thus l or 0, respectively, reaches the same tag. Strip r edges up to the first F to read c. Exactly index(c) edges are possible. In the original two redexes both children are normal, so the other label cannot arise prematurely. Only the navigation pointer is read this way. In particular the search for R during a query never opens the old data cell to read its symbol.

**Search lemma.** For any starting environment X and direction d the selected terminal environment or base is independent of the query number and of the offer. It is also the one used by commit. Indeed the only changes of pointer are the older-link descents specified for E and L. They preserve the requested word by the tape equations. Their tags are unique and independent of z, even though the cell exit can be L instead of F. Each descent decreases age. Thus induction on age gives precisely the top bit and tail side in the outer record of the terminal H, or the response (0,E) at the base. These are semantic data used to prove the induction. The implementation does not decode them to compare a proposal.

## 5. Correctness of the composed crossing

Start with E₀=X. Query i launches on Eᵢ with the remaining packet Tᵢ=⟨Cᵢ₊₁,Eᵢ⟩. Take the generic launch path, peel i boxes by (r l 1)ⁱ to X, and search using the same original d. At the selected gate use

    (1 r l l r l | r l) 0.

The final 0 selects Cᵢ₊₁ at the packet fork. By the gate theorem this reaches Cᵢ₊₁·Eᵢ₊₁ for Eᵢ₊₁=Y_bᵢ(Tᵢ) precisely on a matching query, subject to enough development. A mismatch at this gate cannot release its packet. Crucially the next query uses this newly built link to recover the original X. No data tail has to pass through the comparison as a separate return value.

After three successes E₃ is a full link, val(E₃)=X, whose outer record encodes the new w and opposite(d). In that record take 111 to Commit(a,A). By 0 r l U reach X·W with W=M_a(A,E₃). Repeat the search for d. The search lemma fixes precisely the same terminal location. In the ordinary case the old fork's right branch W·Z develops as

    Z = ⟨U₀,W⟩
    W·Z → ⟨I_a(A),Z⟩·X′ → (I_a(A)·X′) (Z·X′)
    X′ = ⟨E₃,Z⟩.

In the empty case G·W reaches W·D(W) by r, and the identical cell calculation uses Z=D(W). Then X′=⟨E₃,D(W)⟩. Take 0 to I_a and follow its unary count to the first F and then 0 to A·X′. The count is bounded by two and need not be compared with anything.

The two pointer gates enforce that a is the old tail side in the ordinary case or E in the empty case. The first gate enforces the correct top bit. Consequently

    X′.L = remainder of X.d
    X′.R = w :: X.opposite(d).

This proves the crossing. It uses the old lookup twice in distinct roles, first to operate the three gates and finally to obtain the data link. It does not require S to erase an argument.

**Nonvacuous example.** Suppose X.R begins with 1 and its tail in the terminal cell is R. The three stored gates are O₁,O₀,O₁. A proposal (0,R) reaches O₁·W₀ at the first gate and stays in the sealed recurrence. A proposal (1,L) passes the first two gates, then reaches O₁·W₀ at the third. A proposal (1,E) reaches O₀·W₁ at the second. The proposal (1,R) uses the three matches in order. Section 2 gives each contraction, and the two equations just above specify the result for either permitted write.

**Stops and restarts.** Stop on X′ gives r to a final F. Jump gives r r 0 r to X′·D(X′) by the G identity. Continue with 0 U through older history links, allowing a single D at a nonbase environment, until r r reaches P₀·D(X′). Take 11 to A₀·D(X′). The stacks are unchanged. Stop and jump have mutually exclusive labels at the second test. The restart history uses sealed arguments throughout.

## 6. The machine and its detector

**Theorem.** There is a computable compiler for deterministic one-tape machines and a fixed first-order test on finite ordered application trees with ancestor such that a compiled input reaches acceptance under parallel innermost reduction exactly when the simulated machine halts. No finite innermost reduct gives a false positive. Every fair innermost schedule for a halting input eventually gives permanent acceptance. A fixed decoder recovers the halted tape from any accepted innermost snapshot. The selected bit and tail tests have the nonrelease property of Section 2.

Use a two-way tape, a designated halt, and movements L,R. Order the states and alphabet, blank first in the alphabet, and assign binary indices of widths k and h respectively, each at least one. Encode each square by k state bits then h data bits. A gap immediately before the scanned block locates the head. Only the scanned block has the current state field, all others have zero fields. A zero state code causes no ambiguity. Initialize with the input blocks, or one blank block for empty input. Implicit bits at both ends are zero.

The two stacks point away from the gap. Orientation o records the physical side called R, initially right. To move physically toward p pop logical R if p=o and L otherwise. The new o is opposite(p). For each bit operation the compiler knows d. It fills a slot for each allowed read s and corresponding write w, for each of the three a's, with the specified successor. Thus the only populated variants are those generated by the following finite instruction tree.

1. Cross k right branching by state code and clearing these bits. At halt go to Stop.
2. Cross h right branching by data code, copying the bits. The codes select one table entry at compile time.
3. Cross h left copying and h right overwriting the symbol. For a left movement also cross 2(k+h) left copying.
4. Cross k right writing the target state, then k left copying. Jump.

Unused codes have missing slots. This is a finite syntax construction, not an interpreter in the detector. Step 3 leaves the gap at the target block and step 4 restores the required orientation at its start. A right movement costs 3(k+h) crossings, a left movement 5(k+h), and terminal recognition k. The constructor copies the payload tail once per input bit. Each finite menu has at most six populated slots with a single syntactic occurrence of their continuation per slot. Thus the expanded coefficient per input bit can be very large, but is polynomial in explicit state and alphabet counts since the unrolled depth is O(k+h). For a fixed machine the seed is linear in input length. The path depth for u crossings on n payload bits is O(1+u(n+u)), since every crossing adds a bounded number of link layers and uses four older-environment scans. This also bounds parallel latency up to a constant factor by the local histories. It does not bound total parallel work.

### A fixed path formula

The following is the updated test used by readout.py. Require an endpoint F and read the edge word of its strict ancestors from the root. Reuse the label directions of Section 1. All stars below are on fixed subexpressions. Let e denote the empty word, O=e|r, U=(r l 1)³, Z=(e|r|r r) 0. In expressions involving i use the fixed integers 0,1,2. The phase m is i for a query or * for a commit. The symbol * in a subscript names the phase. The other stars denote repetition.

    Base_i    = r r 0 1ⁱ 0
    Top_i     = O 0 r l 0 1ⁱ 0
    Base_*    = r r 1 0 r 0 Z
    Top_*     = O 1 (1 | r) 1 0 Z

    Seek_m(E) = (O 0 U)* Base_m
    Seek_m(R) = Base_m | Top_m
    Seek_m(L) = (O 1 0_L U)* ( Base_m
                  | O 1 0_R U Seek_m(R)
                  | O 1 0_E U Seek_m(E)
                  | O 0_wrap U Seek_m(E) )

    Query_i(d) = 0 (0 r l | r) 1 (r l 1)ⁱ Seek_i(d) (1 r l l r l | r l) 0
    Body(d)    = Query_0(d) Query_1(d) Query_2(d) 1 1 1 0 r l U Seek_*(d)
    Jump       = r r 0 r (O 0 U)* r r 1 1

At 0_c the right sibling supplies l or 0 to a tag with exactly index(c) r edges and then F. At 0_wrap the right sibling is R. No other old-tag field is consulted. In particular **there is no predicate comparing a bit, or a proposed remaining pointer, with data retrieved from an old tag**. Query number i chooses one of three fixed record addresses. The two gate exits are the same disjunction for both offers. This is why the earlier timing analysis includes both alternative paths in each case.

Require initial 11 and at least one segment. Each segment starts with five binary edges coding a number below 24, with d=L below 12 and R otherwise, followed by Body(d). Between bodies and the next segment allow either e or Jump. Require a single r after the last body to the endpoint F. The slot number is used only for direction and for recognizing padding. The optional printed trace records those numbers separately.

**First-order expansion.** A node is normal when no descendant or self has a chain of three left edges ending at a leaf S. Hence labels and the bounded sibling checks are first-order on raw trees. An existential endpoint determines both the set of its strict ancestors and their order. Child direction comes from which child contains or equals the endpoint.

To define the segment starts without quantifying over a set, mark each r preceded immediately by at least six binary edges and followed immediately by 1 or by l 1. In the first case go back six edges from r, in the second seven. These positions are exactly the five-bit slot starts on words of the displayed syntax.

Indeed the first launch of each segment has five binary edges then 0 r 1 or 0 0 r l 1. At the next two launches the preceding gate ends in l 0, so there are at most three binary edges before the offer's r. At the commit the run 0 1 1 1 0 precedes r l r, which cannot mark a slot. Inside a U or a shorter projection, a new r l 1 follows at most the previous final 1 and a descent 0 or 1 0, or a preceding l. Optional wrapper r before 1 is preceded by the end of a projection or an offer with at most one trailing binary edge. A second base r has a preceding r. The direct tag and gate r's either lead to 0, r, l 0 or l l, or are a single rest exit before 1 following at most two binary edges. The terminal r has no next edge, and jump begins r r. This exhausts the marked pattern, even when a previous tag's last binary edges run into the new slot.

Check the first start immediately after 11. For each consecutive pair of starts require precisely one segment and optional jump on the interval, and require one segment and the last r at the final start. These are first-order interval checks. Concatenation uses finitely many split points. For (O 0 U)* or (O 1 0_L U)* use the 0 positions in the interval. Permit the empty word. Otherwise require a first 0 preceded by exactly the corresponding prefix O or O 1 from the beginning, the proper guard at every 0 in the guarded case, U then the same allowed prefix between consecutive zeros, and exactly U after the last zero. This works since U has no 0. These are the only unbounded internal repetitions. The formula is fixed and uses no machine-specific state.

**Soundness and completeness.** Missing slots give R when the launch needs F. At populated slots the shape of the two launch alternatives is forced by Section 3. The link test r l is used even if an earlier temporary F is present. That F cannot shortcut this test. The two base wrappers are distinguished from the optional single restart wrapper by the following fork. The sibling and pointer routing is therefore forced by the search lemma. The gate theorem covers partial and out-of-order development of every queried arm. After the gate releases, the packet fork has both children failing. At a compatible slot all three gates and the commit eventually pass under fairness and thereafter persist. At any other populated slot at least one discriminator fails to release, since the response fixes s and a and the compiler fixes w and the successor from s. For a fixed d two physically different proposals cannot both qualify. Incompatible d's were omitted. Induct over the ordered segments using Section 5. The decoded crossings are exactly a prefix of the intended computation, with a unique next compatible slot and endpoint whenever ready. The jump reestablishes the boundary and only a genuine Stop can finish. This proves the asserted order and persistence claims, including parallel ticks by serialization. No assertion here is for arbitrary outer steps.

## 7. Final tape from one snapshot

The decoder in decode.py uses the same fixed path, with a list of its slot numbers and jump boundaries. It is not supplied a machine description.

* At the final F the left child is a reduct of G·x on the post-scan environment. The possibilities are G·x, D(x)·D(x), and [D(x)] r with r nonnormal. The first two are distinguished by the first function field [S] versus S. Each form gives x by bounded projections.
* At the input root the left child is a reduct of Rec(0,E,Stop)·X. Before it fires its right operand is X. Afterwards follow the left child O₀·X. Its first two stages are O₀·X and ⟨K,X⟩·[X]. Distinguish a bracket versus a pair as first function field. At its F take the left K·[X], then Z·Z for Z=⟨G,[X]⟩, then (G·Z) ([X]·Z). In the first two cases the right operand is respectively a bracket or a pair. In the last case the right child is the normal pair ⟨X,Z⟩. Thus X remains recoverable. In the first input cell count D's in the inert header down to O₁ for h.
* Decode either finite stack of x by Section 4. For all three box shapes the first field of the second field is the packet. Its first field gives the C, its second field the next link. Read the stored bit in an outer record by the first field of its discriminator, a bracket for O₀ and a pair for O₁. This operation is used only by the final-tape decoder. The remaining pointer is read similarly. Follow one strictly older link at each iteration.
* The slots after the last jump, or since entry if no jumps, read the k state bits erased by the halt scan. They identify k and restore those bits, using the read coordinate of each slot. The final crossing was physically right. The logical R word therefore contains k zeros then the physical left stack. Drop the zeros and reverse the rest. Prefix the state bits to the logical L word, which is the remainder of the physical right stack. Pad far ends with zeros to multiples of k+h. The first right block is at coordinate zero. Remove the state fields to recover all data blocks relative to the halted head.

These statements follow from the literal root and stop contractions and the stack equations, including the case of a halt at entry. Normality and all sibling tests use one bottom-up pass. A fixed word automaton for the displayed path expression can propagate states top down on the raw tree, keeping a successful address. Even the direct deterministic scan uses boundedly many attempts per menu, each following distinct child occurrences. The link walks descend proper subtrees. Thus a fixed decoder uses O(N) word operations on an N-node **expanded** tree, with O(N log(N+2)) bits sufficient for the output including numeric offsets. No assumption of linear complexity in compressed DAG size is made.

## 8. A counterexample to global suppression

**The local result cannot be promoted to G3 for this compiler.** The obstacle is stronger than a stray stop hidden in some unrelated copy. A wrong slot can reach the very next action through the wrong cell. The implementation bypass.py constructs such a tree by actual innermost reductions.

Use states (done, drift) coded 0,1, blank 0 and one other symbol. In drift every transition preserves the symbol and moves right in drift. Start in drift, so the first state bit is 1 and its tail side is R. The wrong first slot proposes (R,0,0,R). Its compiled action is Stop because the state code 0 would mean done. After the initial menu and launch, a copy of W₀(T) arrives at X. The prescribed route 0 r l 0 0 from X·W₀ reaches O₁·W₀, which cannot release T.

But the same search tree admits the physical descent

    0 U r r 0 0

to O₀·W₀. The first input history is Link(1,P), so following its underlying environment instead of its record visits P. The empty record has bit zero. This other site can release **the identical T with the identical Y₀(T)**. Use the proper pointer gates for R and the ordinary commit from there. The tree develops the actual stop fork on the wrong proposal. The detector rejects because a right query cannot follow that history detour. A second witness starts at state 0 and diverts only the last tail bit from the true code 01 to the last zero of the empty record. This also exposes Stop under a wrong proposal, again rejected. The program includes a positive control with no diversion.

More generally, for any search architecture that delivers the same offer to two reachable sites of different stored value and makes the matching link independent of the site, mere existence of an output from one of those sites cannot certify *which* site matched. Apply the local release law at the other site. This argument is conditional on those two structural properties and does not cover encodings that enforce reachability or bind the response to its source.

One further distinction is worth recording. The initial launch itself has unused arms. For example L_G·T has T·[T] as a sibling to the selected J_G call. No theorem about a selected discriminator sterilizes that sibling. What changed is that **at the selected site** there used to be an unconditional release of the fresh continuation for both proposals. There is now a genuine difference in what contractions occur. This is still a path detector. Neither unrestricted-hole decidability nor universality with a bounded local stop test follows.

## 9. Checks and limits

All scripts use the Python standard library. See results.txt for the actual output. Assertions must be enabled.

| Check | Observed result |
|---|---|
| truth.py | Independent tuple syntax, all distinct mismatch trees through 60 individual innermost steps. 61 trees for (0,1) and 1,831 for (1,0). No application of T or C and no successful exit. Both matches expose the prescribed packet. |
| bypass.py | Three explicit sparse reductions, with the legal one accepted and both deliberate diversions rejected despite a stop fork. |
| Indexed reader suite | All binary inputs of length 0–4, including empty, for three machines. Increment accepted 31/31 by tick 262,144. Drift accepted 0/31 and the initial-bit machine 15/31 at tick 8,192. |
| quick.py | Nine cases with the simplified reader, including four immediate halts, each compared with the indexed reader. All accepted final tapes agree with reference simulation. The slot-marker check passed on their accepted paths. Full trees and lazy labels were used for the first 13 snapshots per case. |

The tuple test stops an individual successful branch at packet exposure and truncates the other match branches at 32 steps. Even at a match an unfair scheduler can work indefinitely in the independent trap. The unbounded guarantees use the proof. The finite drift budget alone does not prove nonhalting. Its transition table does.

The 93-input run used the indexed version preserved in indexed.py. That version chooses the launch and gate route from the proposed bits. It never compares them with a stored bit or tail. The subsequent simplified reader in readout.py uses the same disjunction for every bit. Its agreement follows from the disjoint label histories. The nine-case comparison and three explicit witness tests used this version. The large run was not repeated with this simplification.

In the large tests the parallel snapshot is queried lazily. The evaluator star.py computes a normal return within a budget by combining exact child latencies by maximum and spending one tick per root contraction. A failed child leaves the parent in place. The two negative shortcuts are Lemma 1. Induction on budget and subtree size then justifies the returned label and descendant handles. The test constructs a separate sparse innermost reduct by contracting redexes for the requested branches, materializing returning operands and leaving irrelevant activity pending, then rereads the explicit tree. The reference simulation checks reads and compares the physical tape, orientation and state at restarts. The fully expanded late parallel trees were not materialized.

For 1111, increment took 336 bit crossings and 17 machine-step restarts and printed 10000 in the reference replay. The seed has 7,795 distinct shared nodes, height 1,021 and 40,018,521,394,300,014,179,710 expanded S leaves. The indexed sparse witness has 409,874 distinct nodes and height 182,008. This is a large construction even with sharing. Test results are not a formal verification. No unrestricted-reduction assertion from the earlier encoding is imported here.
