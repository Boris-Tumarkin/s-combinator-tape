# A fixed two-hole pattern for halting in pure S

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

**Scope of the Lean proof.** [G3.Encoding.fixed_pattern](../lean-g3/G3/Halting.lean) proves the four equivalent conditions and uniqueness of the initial redex. In the same file `tag_iff` identifies exactly which event indices can occur. [Payload.correct](../lean-g3/G3/Payload.lean) verifies the old and new configurations and time given a successful final row. [ExactSound](../lean-g3/G3/ExactSound.lean) and [RunOutput](../lean-g3/G3/RunOutput.lean) extend the result to the two concrete holes of every match and the structural walk of §5. The [main paper](../Paper.md) derives exact tape-machine output and explains the separate cost bounds. The [verification report](../lean-g3/README.md) gives the reproduction commands.

## 1. Machine convention

Use a deterministic finite control with two stacks of finite words, top at the left. In a nonhalting state q the control designates a stack i. A rule for its top symbol, including the empty case, gives the new state and replaces the top by a word of length at most two. In the empty case it adds at most one symbol. There is one absorbing halt state. Use a special padding symbol 0 outside the stack alphabet.

This model can run a tape machine. Keep the scanned symbol in finite control and the two sides, nearest first, in the stacks. A right move pushes the written symbol on the left, then removes the right top into the control, taking a blank on empty. A left move interchanges the two roles. Pushing on a nonempty stack replaces its top x by the two symbols written-symbol, x. A stationary change leaves the requested stack unchanged. Intermediate states remember which half of the move is pending. Thus a decision procedure for halting of these machines would decide tape-machine halting. The latter is impossible by the diagonal argument. With such a procedure a program on input e could loop if program e halts on e and halt otherwise. Running it on its own code contradicts either answer.

## 2. A regular row for a stack transition

Use the rows, packets and vertical comparison of [Rails](../arithmetic/Rails.md). Only the choice of finite horizontal automaton changes from its tape example. Each row has a header and then the two stacks written side by side, padded with zeroes to the right. A column contains one symbol from each stack. The header contains the old control, the claimed top of the requested stack and the predicted next control. The cells contain their old and predicted columns. All rows have at least twelve tokens and at least three final zero columns for both tracks, including predictions. Take an even initial width w with at least six spare columns. Each temporal step adds one column.

The first four temporal steps leave the configuration unchanged. Thereafter take a machine step when leaving phase 1 modulo four, using the absorbing loop at a halt, and hold on the other phases. Count the initial row as phase 1 with a separate initial kind. Thus the configuration at temporal distance 4+4s is the configuration after s machine steps. The row there predicts one more step. Vertical comparisons copy the old row's predicted control and columns into the next row's old control and columns. The extra last column is zero. In the event version the final Q may be any phase-1 row of the allowed final kind. Its header carries the event tag determined by this row. Use index 10 only for a halt. Use a different index greater than 10 for every other pair of control and proposed top.

Here are finite checks giving a horizontal automaton.

* At the header select the control and the top proposal. Calculate the predicted control and replacement by the rule or hold. Check the proposal at the first column. Copy the other stack throughout. Enforce zero padding after the first zero of each old stack.
* For replacement by one letter, write it first and thereafter copy. For replacement by two letters, write the first and retain the second. At each later column write the retained letter and retain the old letter. For a pop of a nonempty stack, remember each new letter until the next column and require it to be the next old letter. For empty input with empty replacement just copy zeros. Require any outstanding letter to be zero at the right margin.
* Count positions up to the minimum and check parity, row kind and phase. A transition consuming a pair of zero columns, old and predicted, may enter a fixed penultimate state once the minimum is met and all further all-zero columns are legal. That state forces the last two all-zero columns. Erase temporary data on entry to this suffix. Thus the terminal A,B transitions can be fixed in advance. Both color guesses of this terminal pair can be end, since the last row never has a following row and its penultimate A faces the previous last B.

Both necessity and sufficiency of the stack check follow column by column from the one-letter delay. Even a real push needs only one more column, so the initial spare margin suffices forever. The entire initial row, the second header and the initial row's guesses about the second row are computable without exploring an unbounded run. The second row is a hold and its kind and outgoing checks are fixed. The variable palette need never supply an initial or second header.

## 3. From a machine to one application

Make the finite vertical compatibility table, including the comparisons of horizontal states specified in Rails §3. The two guesses in an A,B pair are shared inside that packet. A label includes the guesses it needs to expose. Each forbidden pair can be excluded with a sign slot. More economically, any rectangle of forbidden pairs can be excluded by one slot which is negative on its A set and on its B set and positive elsewhere. The single-label rule of Rails is a special case. Extra slots with negatives on just one side are harmless. Use them when needed to record data uniquely. This makes the old and predicted columns and header recoverable from their slot strings.

Use the three locks of [Locks](Locks.md). Take the packet formulas and lengths of Rails §4. An upper bound on the number of negatives of a last B body can be used in m₀ in place of the maximum, for instance the whole body length b. The inequalities m₀+1<a and m₀ sufficient for the extension payment still hold. The launch is the literal initial row with the following D header and its tail, preceded by the counted padding and negative run. Its count p stops just before that D header's unique grant. The remaining signs include further negatives. The palette consists of all allowed nonterminal packets of the variable rows. Use the fixed terminal packet with the unique final pair as the bottom. In particular the final Q header, with the marked sign, belongs to a separate ordinary packet. It cannot be in the terminal packet.

Convert a negative with continuation t to F(t) and a positive to V(t) as in [Supply](../paired/Supply.md). A marked positive of index j uses

    Aⱼ = P(O,Tⱼ)        Vⱼ(t) = P([Aⱼ],[t]).

Install these words in the Build instructions of Supply §1. With H its reserve instruction and Yₑ the terminal word, the entire seed is

    G · P(H,P(O,V(F(Yₑ(B))))).

In particular the number of future rows or packets is absent from the seed. All the builds are finite expressions in normal values. The two initial operands are normal and the root is enabled. For a fixed machine, the templates, palette, vertical tests, k and the tags are constants. Input length determines only the initial literal part and padding. The size of the unshared seed and the construction time are linear in that length for a fixed machine. These constants can be extremely large.

[Local](../paired/Local.md) proves the complete local calculation of calls, including the returning helpers. [Marker](Marker.md) proves the literal observation property for index 10. The same proof works simultaneously for the finite set of indices just specified. Every Aⱼ is passive like A. The towers are pure bracket chains with no pair and no occurrence of B. B itself occurs only underneath the last F. No other helper or wrapping has the marked function shape on the tested right argument. An absent tag cannot be selected. The last pair of signs is therefore an opening of the actual final negative with precisely the indicated partner.

## 4. Soundness and completeness

Suppose the detector fires, allowing any one of the event indices for now. Supply §§4–5 classify all extra entries, including partially constructed suffixes. [Trace §§2–4](Trace.md) follow the two actual ancestors of the hit. In particular, the first time a surviving pair crosses a variable seam, the true packet comes from the saved base of the very body whose exit supplied the other reader's grant. This identity applies anew at each such seam. Here are the source exclusions used in Trace §4, with [Rails §§5, 7–8](../arithmetic/Rails.md).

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

## 5. What is launched and how to read it

The verified event itself is a literal application

    Vⱼ(t) · P(B,[w]).

Write L and R for the left and right children of an application. Take LRR from the event to obtain t. The following [executable walk](../lean-g3/G3/ExactWalk.lean) handles the inert wrappers as well as the signs. Use these rules in the order shown.

| Current shape | Emit | Continue at |
| --- | --- | --- |
| P(G,[y]) | negative | y |
| P([a],[y]) | positive | y |
| Any remaining P(l,[y]) | nothing | l |
| Any remaining P(l,r) | nothing | r |
| Other | nothing | stop |

By [raw_payload](../lean-g3/G3/ExactSound.lean) the resulting bits are precisely the signs after the mark of a genuine last row, starting with its first header lock. The [slot reader](../lean-g3/G3/TrackDecode.lean) alternates the roles, samples the fixed slots and stops at the penultimate token. The last two tokens are implicit blanks. The [payload reader](../lean-g3/G3/Payload.lean) returns the control and columns, ignoring padding. At a halt this gives both complete output stacks. Counting the tokens gives the width and hence the stack step number by §4 if desired. The decoder does no simulation.

In the explicit unwrapped paths of the [small replays](../raw_walk.py) a sign goes to RR and the exposed continuation uses RLR as in Supply §5.6. The formal theorem uses the table above and needs no claim that a prescribed address spelling occurs at every saved base.

The first two contractions of the event, writing e=P(B,[w]), give

    Vⱼ(t) · e  →  P(Aⱼ,e) · P(t,e)
                →  (Aⱼ · P(t,e)) (e · P(t,e)).

Thus it actually activates the selected action on a payload containing the successor. There is no external comparison against a stored stack, top or pointer in the observation. For a wrong top the corresponding designated call at that step has no route, by §4. The independent tags permit all events in one seed with the same halt detector.

This is an implementation by checking candidate prefixes inside S. Intermediate builders and comparisons may speculate freely. Only the designated calls assert transitions. The calls may be found out of order, and one certificate need not be built by executing the preceding certificate's final call. In particular the construction does not change the older linked-stack program to prevent every incorrect internal probe. The bounded observation and the set of true event calls are the conclusions proved here.

## 6. The two proposals in a pop

Take a state that removes the left top when present. Suppose the actual stack is 12 with 1 on top, and use the tags of the implementation example. The correct header proposes 1. The next column in the same packet has old left symbol 1 and predicted symbol 2. The next horizontal state remembers the 2 and verifies it against the following old column. The event is the index-12 instance of §5. Its payload predicts the stack 2.

Now propose 2 at the same step. The wrong header can be written. A first column labelled 1 cannot be put after it in the same packet because the incoming state requires 2. If the first column is changed to 2, it disagrees with the prediction 1 on the preceding row. The data slot of the opposite A therefore has N opposite N. The locks on either side of the slot preclude reaching the next aligned cut. Indeed the total weight of the intervening pieces would be −2. In S terms an opening on either of these negatives leaves the other one acting on the opened tail. That action only reflects the tail and loses the partner's origin. Here the local calculations, ignoring inert wrappings, are

    e = P(u,[w])
    V(v) · e  →²  (O · P(v,e)) (e · P(v,e))
    F(v) · e  →   (G · e) ([v] · e)
    G · e     →   P(S,e) · P(S,e)  →  [P(S,e)] (e · P(S,e)).

The second branch in the first line of contractions retains both v and u. In the negative case the return of [v] is trapped beside the failed reflection, leaving only u. Arbitrarily offsetting deletions cannot evade the weight calculation, and the common-source argument in Trace excludes recovering a false event from a surviving suffix. The statement concerns this step. In the example a genuine index-13 call for top 2 belongs to the following step.
