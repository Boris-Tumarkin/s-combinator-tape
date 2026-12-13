# A verifier with protected packet boundaries

This is the two-reading part of the guarded supply construction. It proves soundness and completeness for the **reading interface below**, and gives two exclusions for other starts. Transferring the interface to every branch of the pure S seed is a separate step.

## 1. Sign interface

Use the sign constructors of [Supply](../paired/Supply.md) and the detector of [Marker](../crossing/Marker.md). Here B as a token name below is distinct from the terminal S value, which we denote by B₀. Write P and N for the positive and negative signs V and F. Powers of a sign are written P^u or N^u. Each move consumes opposite signs together, or one positive on either side alone. The two stopping signs are the marked positive Vₐ and the last negative over B₀. The construction for a yes instance uses them as the last pair.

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

## 2. Tape and the two roles

Use a deterministic one-sided tape machine with stationary halting loops, a finite specified initial prefix and an undecidable halting problem. Allow a stationary delay before every move if desired. A row consists of a header and tape cells. Start with an even number w of tokens, at least twelve and sufficiently many for the input and six blank spare cells. Each successive row has **one more token**. A head moving at most one step per time unit stays strictly inside the right edge. Impose at least three unoccupied blank rightmost cells, including their blank predictions. Odd-numbered rows are Q and even-numbered rows D. The role strings are

    Q    (AB)^n
    D    B(AB)^n.

A finite automaton checks the tokens of a row. A cell label includes its scanned symbol with any head annotation, the predicted symbol with its new head annotation computed from the triple of neighboring old symbols, and a position class first, interior, penultimate or last. Give each transition the guessed triple. Retaining the last two entries of this triple until the next transition checks every overlap. Use the left-end convention of the machine and a blank outside the right edge. Reject any attempt to move out of the represented interval. The control checks one head, the initial or halting requirements when applicable, the minimum length and the blank right margin, together with role alternation, row kind and phase modulo four. After a penultimate cell the only possible next transition is the last blank. Make the final row's penultimate and last transitions fixed blanks. This is possible by checking the head, termination, minimum length and other requirements before entering that forced suffix, using the available margin. The header has a fixed outgoing state for each row kind and phase. The initial prefix is supplied literally. The final row is a Q of phase one modulo four at height at least five. Use kinds initial, second, interior, penultimate row and final. A halting history can be padded accordingly.

The vertical tests are the following.

* The two roles are opposite. Row phases are consecutive modulo four and specify a unique direction. Kinds can follow one another in that direction in the list initial, second, one or more interior rows, penultimate row, final. In particular final is permitted **only as the later row**. A special initial header can check only against the special second header.
* Headers check with headers. On every cell pair the old prediction agrees with the new scanned cell. Position classes in earlier-to-later order are first to first, interior to interior, penultimate to interior and last to penultimate. In particular if either token is last it has role B, the opposite token has role A and is the later penultimate, and the following B on the later row is the fixed blank last cell.
* Include the horizontal join tests of §3.

There is never a legitimate comparison between the A of a packet and its immediately following B. They are in the same row phase. The possible additional B in a packet is a header, while the A in such a packet is a penultimate cell.

## 3. Horizontal verification without a field across the cut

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

## 4. Exact sign layout

Take the three locks J,H,Z and their complements from [Locks](../crossing/Locks.md). Each has length 6,000 and weight zero, with all fragment weights of absolute value at most two. The uncomplemented locks begin and end with P. Pairing 128 consecutive signs between locks forces complementary locks at equal offsets. Each token has a fixed-length body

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

## 5. Synchronization and ordinary entries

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

## 6. The extra cell and the endpoint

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

## 7. A suffix beside its own continuation

Suppose a comparison begins with one Sᵢ from a nonterminal packet with continuation X and the other path at that same X. Here a packet means **one** of the forms in §4. In particular, when X is the variable entry after I, only a grant of the **last packet of I** qualifies. A grant in an earlier fixed packet qualifies with the singleton entry immediately after that packet. No conclusion here concerns a grant taken arbitrarily far back in I beside the variable entry after I. Assume all subsequent menus satisfy §1. By the entry lemma, only i=k and the intended packet at X can have any chance. Call its first two tokens A′,B′.

The suffix may begin in either grant of a B, including a B last. At the first grant the aligned preludes must lead to Z and bar(Z), so A′ must have the A₁ form. Then the r runs and the N^c of A₁ against the second grant pair exactly. Starting instead at the second grant, or at the only grant of Bhead, forces the plain A₂ form because a real body follows immediately. In all cases the first actual body comparison is the B of this suffix against A′. This reasoning does not require that some outgoing tail color was checked before the start.

If the B of Sᵢ is nonlast, the next ordinary crossing compares A′ itself with B′. This is forbidden since they are in one row. The argument includes the B serving as the extra D header of a preceding Q packet.

If the B of Sᵢ is last, A′ is necessarily a penultimate cell. In particular it cannot bear a mark. For a D last B the next row crossing has the same X supply A′ against a D header or a terminal dummy. Neither a header nor a mark can be supplied by A′. For a Q last B in a nonterminal packet, its D header must next compare with an actual Q header. This Q header is paired in its packet with a first cell B. After the D header the next ordinary crossing uses X, so that first B cell would have to compare with A′, a penultimate cell, which the position test forbids. Thus even an entire residual length k cannot launch a successful comparison with its own continuation.

This last argument needs the stated origin identity. It is not an exclusion of comparing an arbitrary long B suffix with some independent packet list.

## 8. Common sources away from the padding

Here is an application of §7 which does not require unique decoding of arbitrary prefixes of a packet. At the sign-reading level, allow a common source in a single nonterminal packet, including a packet of the fixed prefix I. Count static joins inside I as singleton entries. Take the first end of a nonterminal packet reached by either of the two readers. Such an end is required if either reader is eventually to reach the terminal minus. If the source is already in the last negative run, the two identical starting minuses forbid a step. Otherwise passing the whole final N^a requires one run of at least a positives on the other reader. If the other reader had earlier stopped at a mark it could not do this. The only possible run is an internal P^c in the very same packet, because neither reading has yet left it. Its residue is an Sᵢ with i≤k, and the other reading is at that packet's own continuation. Section 7 excludes success. The initial N^a before the first packet of I also cannot be a common source.

A common source inside the terminal packet cannot reach a mark, since its A is a penultimate cell. These exclusions also apply if a pair of surviving origins has been shortened to their last common signed suffix in a packet. This observation alone does not analyze any compiler or prove that two unrelated menu fields always have a common source of the required form.

## 9. Realizing a successful reading

The following construction gives a finite route. For the separate schedule assertion of [Theorem](../crossing/Theorem.md), an innermost redex is enabled when its proper subtrees are normal. A schedule is **fair** if every enabled occurrence is contracted after finitely many further steps. A finite fair schedule ends in normal form.

On the constructive path of Supply §3 the final launch gives G on the literal launch over the prepared sequence. Reflection provides self access. We explain why the successful reading of §§5–6 can then be realized. A self state need only expose the two intended unread choices as functions and in its argument, allowing extra choices. At a single positive use the second V branch twice, which adds the tail to this access without losing the other choice. At a pair use the positive's first branch and the O request, open the selected F and choose the indicated positive itself as partner. Marker §1 gives the same operations with the marked variant. At a nonfinal pair this places the positive sign on the actual wrapping of the negative tail. Its second branch supplies that tail as functions on a join containing both unread tails. The selected next sign in the negative tail can reflect if F, or use its own second branch if V, giving access to both tails again. At a physical join the intended whole packet is available in the exposed fields of the saved input. No help from its other fields is needed. The last pair puts Vₐ on the result of opening F(B₀), exactly the raw observation of Marker.

## 10. Checks

Run `python -B rails.py` in this folder. The script independently checks the lock factors, barrier inequalities and a run-length calculation through the extra cell and terminal. On 264 tables of growing row widths it checks 331,056 compared tokens and 160,644 joins across packet boundaries. A separate 38,113-sign example uses shorter locks and a small label test for exhaustive two-path reachability. The only successful common start is the beginning of the 2,182-sign launch padding. The same calculation rejects six inserted noise words, four label defects and eight single color changes. That small example tests the sign alignment, without claiming to encode a universal tape computation by the shortened locks.
