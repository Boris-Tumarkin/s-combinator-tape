# From any matching S history to one synchronized reading

The point to prove is that the readings of [Rails](../arithmetic/Rails.md) have the **same stored packet list**. In particular it would be incorrect to cut a path at an arbitrary call of a compiler, take two independent menu fields and apply the single-source argument to them. We prove a stronger restriction on the entrances that can lead to a hit.

## 1. Conventions and statement

Use [Supply](../paired/Supply.md) and its names for S values. A sign means V or Vₐ for P and F for N. A grant is the length c positive run before N^L in a B token or terminal dummy of Rails, with L=ℓ=k−1. The symbol L in Supply itself denotes the compiler choice. Write **launch** for the full word including P^p, so that the I of Supply is the part of the launch following this padding. A **body** here is a whole packet Y, the terminal packet, or the part I just specified. A body in this sense can contain several token bodies in the terminology of Rails. The cuts between fixed packets inside I are literal concatenations. They may be viewed as singleton entries for the purpose of following signs.

A saved base x determines a finite list. If it exposes a true block, read that particular packet, then follow that block's own saved base. Stop at the terminal packet or at a base with no true block. Supply §5 gives uniqueness at every step. Each further base is strictly contained in the preceding tree, since it is under the intervening signed word. Repetition of a reference to x, including a copy of x in the unshared S tree, gives the same list. No claim is made that this list agrees with the list of a different compiler call.

**Trace lemma.** Every finite innermost history with the match of [Marker](Marker.md) gives a successful sign reading of one launch followed by the list of its own saved base. The two paths can start within the padding. They end with the marked positive and the last negative of the terminal packet paired together. Conversely a successful reading of a launch and list prepared by the constructive route of Supply, with those last two signs as its final pair, can be realized by a finite innermost history with the match.

We will use only the following easy numerical checks on the layout. The launch after its padding contains more than p negatives. A nonterminal body ends with N^a and every actual grant is followed by N^L and a remainder b beginning P N. For the dummy b is P N N. Otherwise the next signs are bar(J) or bar(Z), and the first three negatives of b occur within its first seven signs. All runs outside padding and grants have length less than a if positive. In particular m₀+1<a. Every marked sign occurs in an A header. The terminal packet has no mark. A residual B or dummy in a variable packet cannot contain a later A in that packet. In the fixed I there are further A positions, all unmarked.

## 2. Following two descendants through the signed steps

Use the continuing calls in Supply §2. A step through a join or a wrapping selects actual fields. Positions in equal-looking copies may be distinguished by their ancestry. In a portion with only signs, their passive tags and reflections, mark the **two required descendants** at its later end. Trace back along the finite chain of calls giving these descendants. This is a chain even in a large reduction tree. The continuing child of a split has definite operands. A second failing child can be explored separately, but the parent cannot combine its results with those of the first one. Returning helpers are exactly the local cases used in the call table.

Number the contractions of the given finite history from 1 to N.
At a call retain the occurrence of the child followed, the time
of the split that produced it, and its address within the
unfolded operand. Copying carries the record with both copies.
The backward measure is the pair (time, remaining depth of the
current selection) in lexicographic order. At fixed time a
descent through a join or wrapping removes one edge of a
specified finite selection. Crossing a creation, restart,
exposure or opening goes to the strictly earlier call before
that contraction. Start the measure at time N + 1 for the
observed node. Unrelated steps can be skipped. Stopping at a
common ancestor ends this search for the pair. Any subsequent
search across a packet boundary starts before the opening
just accounted for. Thus arbitrarily many copies or abandoned
attempts cannot introduce a cycle in the traceback.

Here is the ancestry calculation in more detail.

* Copying or reflecting a mixture gives each field its original position. A request on that mixture makes no change to its signs. Descending to a field used as a function remembers the copy selected.
* An ordinary positive step can expose the tail and retain old fields. Trace an exposed tail to the positive it consumed, counting one single P. If two descendants need that same tail copy, stop the backward tracing of the pair there and take that suffix as their common start. If one needs the tail and the other the original positive, the common start can be taken just before the deletion. A positive on a bracket restarts on its own tail, losing other data.
* At an opening the new side comes from a single negative with its continuation. The old data are trapped under the bracket. To pass one descendant on each side through this operation, the selected old partner must supply a positive tail. Count the opening and that positive together as an opposite pair. If both descendants use the opened side alone, or both use the one contributed tail alone, they have a common source on that side whenever it is a single signed word. The same observation applies if an old negative acting as partner only reflects the newly opened data.
* For the last opening stop just before its positive partner acts. Marker identifies the two literal signs. Count this as the final opposite pair. In particular one may not stop at some other positive in the large grant.

Throughout this calculation a positive may have added **several** suffixes at different times. Tracing the actual ancestors counts exactly the deletions used by the selected descendants. When an ancestor is shared, use the last common single position and follow its two copies from there. Except at a base, the tail of a sign in an interior is again a single position or the passive terminal B. The latter has no further signed descendants of its own. These rules prove by backward induction that in a signed interval there is either a common start, or one path from each of its two indicated incoming positions. All steps on the two surviving paths are single P or opposite pairs. This argument does not assign the same chosen path to two branches simply because their operands are equal.

## 3. Which intervals can be joined

By the menu theorem, the matching opening cannot take place in an ordinary menu. The marked sign and the terminal sign are interior positions. A private ordinary site, even one containing a mark, has no terminal negative before reaching its base. The private launch has neither stopping sign before its base. A reserve site has neither one. Sterile branches are excluded by Marker and the local formulas. Thus start the backward calculation at the matching pair in a live interior. Apply the same calculation again at any earlier live interior requested by the following rules.

The table of Supply §5.2 gives every possible entrance with two surviving signed positions. An entrance with just one such position is a common source. A terminal exit before the hit contributes only a passive field. It cannot supply one of the two descendants in a later hit. The two cases of a double entrance are as follows.

**The b entrance.** Here the other field is at most S₂, meaning P^i N^L b′ with i≤2. While both origins survive, b can spend at most two negatives before that N^L must be paid. For a real b its first three negatives lie within the first seven signs. Hence **at most four positives in total precede its third negative**, with no mark in this prefix. In particular fewer than L positives are available even if separated by deletions or negative payments. Before the third negative the companion cannot finish N^L, and until that run is finished the companion has at most two positives to pay b. This excludes both possible first passages. In the dummy case b = P N N can end with its two negatives paid, but the paying positives are unmarked. The dummy can pay at most one of the L negatives, and the passive endpoint contributes nothing further. No mark, full nonterminal exit or matching pair is reachable from this entrance with both origins intact. An interior descended from it with only one remaining origin falls under the common-source case. This covers in particular a discounted S⁻ offered by another compiler call.

**The A entrance.** Keep the record of Supply §5.5 all the
way to the first moment at which the true block has paid its k
leading negatives. If one of the two required descendants has
been lost, §2 instead starts both at a single later cursor. If
both survive, h = 0 forces n = 0. All k of these payments came
from a single Sₖ occurrence through its actual copies, without
a deletion. No intact Sₖ carried in a free stored input could
have joined this descent on the way.

Here is the exact operation of attaching the previous comparison.
Write z for the input restored by the preceding nonterminal exit,
p for the base of the paying cursor and b for the remainder
of its grant after N^L. Write u for the rest of the true block
after its k leading negatives, y for its base, and τ(z) here
for the list assigned to z. At an available block the list
assignment satisfies τ(z) = N^k u τ(y). In chronological order
the successive cuts are

    payer                         exiting side
    P^(a+k) N^L b τ(p)            N^a N^k u τ(y)
    P^k     N^L b τ(p)                N^k u τ(y)
            N^L b τ(p)                    u τ(y).

The first a pairs come from the final run at the recorded exit.
The next k pairs come from the protected descent. These are
opposite pairs of one and the same comparison. Ordinary steps
which retained a copy off the two chosen paths have no sign
effect on them. A successful continuation from the bottom line
can therefore be prefixed by those pairs, in either orientation.
In particular there is no permission to replace u by a block
that merely passes the slot tests.

There are just three sources for the middle line.

* For a private ordinary writer W, p = z. Both paths start on
  one suffix of W. The consumed prefixes are t and t v, where
  t ends in the paying positive and v = P^k N^L b. Indeed one
  cursor has just finished that suffix and the other has v
  remaining. Append the same τ(z) to both. Prefixing those
  consumed words to a successful reading of v τ(z) and τ(z)
  gives a common start on that suffix of W τ(z).
* For the private launch use the same calculation with W
  equal to the padded launch, again with p = z. In either
  private case a spare starting on a proper suffix is allowed.
  A spare on z itself adds no signed field.
* For a live interior, p and z need not be equal. Take the
  two **specific** cursors just before the exit, one immediately
  before its paying positive and one at its last negative. By
  §2 and Supply §5.3 they have a comparison from the two
  incoming positions or a common suffix of one incoming
  position. Append the exit pair to it. The two remaining
  words, completed with their own lists, are exactly v τ(p)
  and τ(z). Prefix that comparison to the proposed success.
  This gives either a common source or an earlier double
  entrance to be analysed by this section. A terminal grant
  may supply the paying positive, in which case τ(p) is empty.

Tracing backward from the restored menu goes to the contraction
opening the last negative of the earlier body. That contraction
precedes formation of the restored menu. Each passage to an
earlier entrance thus strictly decreases the time coordinate of
§2, even if the next selection path is longer. This proves
termination. A reset to a different compiler input starts
a fresh private interval. It cannot bring a second active
origin through the reset. Only the just-proved return cases
can attach an earlier interval.

**What Lean checks at this cut.** The machine proof can use a
uniform completion of the lists. A stored block is either bare
or the right child of its stored wrapping. These two shapes
cannot coincide. Stripping k negative constructors from that
child is injective, so the residual field is unique. A field
might admit more than one decomposition into a word and a
base. [Direct.unique and follow](../lean-g3/G3/Future.lean)
need only uniqueness of the field. They choose one spelling
for that input, use it every time, and recurse on a strictly
smaller base. For a missing successor they supply a terminal
word as an upper bound. For the actual terminal base the
continuation is empty. This prevents switching lists at
a repeated visit. It does not assert unique parsing of
arbitrary raw S trees.

To see the logical direction, assume no completed writer or
launch has a successful common suffix. At a live entrance
keep the same exclusion for each single incoming suffix
and exclude a successful reading in either orientation from
the two incoming cursors with their respective completions.
The rules of §2 preserve this for each pair of actual descendants
by prefixing the paid comparison. This is
[Group.avoid](../lean-g3/G3/Live.lean). At a short entrance
the two-origin exclusion is [b_excludes](../lean-g3/G3/ShortGrant.lean).
At a full entrance [ExitPair](../lean-g3/G3/FullPayment.lean)
requires one of the three sources above. Its theorem
`ExitPair.avoid` rules out success at the middle line.
`ExitPair.cross` uses the particular direct block of z and
prefixes the k pairs to rule out success at the bottom line.
In [restore](../lean-g3/G3/Boundary.lean) that conclusion
supplies the paired entrance demanded by the menu invariant.
[Program.trace](../lean-g3/G3/Sound.lean) concludes by
contradiction that a hit gives a successful common suffix of a
writer or launch. Section 4 eliminates the unwanted starts.
This implication establishes existence of the required sign
reading without having to recover a unique ancestry from
the shape of a raw occurrence.

The stronger result retains the left hole of the specified hit. A continuation is backed if its chosen successors end at the actual terminal base. A missing successor fails this condition. [ExactJoint](../lean-g3/G3/ExactJoint.lean) transfers this evidence from the terminal side to the marked side in a successful comparison. [ExactExit](../lean-g3/G3/ExactExit.lean) carries the implication through a full payment. Thus [raw_word](../lean-g3/G3/ExactSound.lean) preserves the bits read from that very hole. The [main paper](../Paper.md) gives this argument in §5.

## 4. The source of the resulting reading

The recorded segments in chronological order now follow actual
signs. A passage through a stored input follows its unique
designated packet. A branch with no such packet cannot continue
through that input. For an upper bound one may append a terminal
packet at an absent continuation. This never removes an actual
reading that terminates at a real B. At equal inputs use the same
completion. In the formal argument the continuation is a function
of the stored data. Recursion follows a proper subtree and stops
at B or at the first absent continuation. In particular, the two
copies of an input use one common list.

**Cut at the first packet exit.** Suppose the two readers start
together in the same suffix of W, followed by a common continuation
v. Here W ends in a negative and v begins with k negatives with
a nonempty remainder. If the common start is already in v, drop W.
Otherwise at least the reader going to the final negative must
exit W. Cut immediately when either reader first consumes the last
sign of W. Until this point the other reader stays in that same
suffix, possibly stopping earlier at the mark. The last consumed
negative must have been paid by an opposite positive. The consumed
prefix of the other reader therefore ends in a positive. Write the
common suffix as p P r, where p P is that consumed prefix. The
comparison has read p P against p P r, in one order or the other.
The remaining comparison is between r v and v. This is precisely
the return relation of Supply §4. No independence of the two
starts was used. In particular a mark in W does not require an
extra case permitting a negative to be deleted. The cut argument
is `Packets.first_cut`, `Cut.paid` and `suffix_step` in
`G3/FirstCut.lean`.

We use the following elementary payment test at that cut. If r
starts with j unmarked positives and then a negative with j ≤ k,
the first k negatives of v must all be paid from that run. Neither
reader can stop at an observed sign in those initial strings.
In the j = 0 case both readers face negatives. At j > 0 either a
positive is deleted, leaving one less credit, or an opposite pair
is taken, leaving one less credit and one less debt. Induction
excludes j < k and leaves exactly the two post-payment suffixes
at equality. This argument is valid in either orientation. It
does not require all later voluntary deletions to be known.

**Ordinary writer.** Put W = P^(n+d+2) N Y with n the number
of negatives in Y. The common start can be in the padding, at
the extra N, or in Y. If at the cut the partner still lies in
the padding or just at the extra N, it has traversed only
padding positives. It had to supply all n + 1 negatives, including
the extra one. At most d + 1 < k positives remain. If the partner
has passed that N, the last a payments on the exiting path come
from a run in Y. The extra N separates this run from padding.
A common start in the final all-negative suffix is impossible,
since its first two signs coincide and are negative. The final
run calculation of Supply §4 therefore gives j ≤ k. At equality
the run is a full grant and the residual b is in Y itself. Its
opposite continuation is exactly the list immediately following
Y. Rails §7 applies to that particular pair, excluding success.
The extra N is never treated as an ordinary packet. Starting at
it with two readers already fails on the first pair.

**Variable packets and the fixed portion of the launch.**
Split the unpadded launch into its initial N^a, its consecutive
ordinary initial-row packets, and the closing packet comprising
the last A,B pair **together with** the following fixed D header.
The trailing run of the closing packet is the header's trailing
run. Each nonterminal piece after the initial run has the form
N^k followed by its packet text, ends with N^a and is followed
by another N^k entry. These are cuts in one literal word.
Introducing a cut neither supplies a choice nor creates a
compiler call.

* A common start in the initial N^a cannot move. A start in a
  terminal packet cannot supply a mark.
* For a common start in a variable packet the first-exit test
  just proved applies without padding. Only equality can survive.
  At equality the nonlast, D-last and Q-last cases of Rails §7
  exhaust the two grants of a B. A grant in an appended D header
  uses the nonlast case.
* In a nonclosing fixed packet every B is nonlast. The next
  A,B pair has a single prescribed spelling, with both tokens of
  the same kind and a mark allowed only at a header. These are
  exactly the facts used by the nonlast exclusion. In particular
  the next pair can be the closing pair. No assumption about a
  variable menu there is made.
* In the closing fixed packet the last B has the Q-last form
  followed by the actual extra D header. The header grant uses
  the nonlast case. Only at this closing packet is the following
  continuation the first variable choice or terminal. Applying
  the Q-last case to the entire launch as if every earlier B
  ended at that same choice would be incorrect.

If a chosen start is beyond a piece, delete that piece and
repeat on the shorter list. This is finite induction on the
number of pieces, implementing Rails §§7–8 for all the fixed
cuts as well as the variable ones. The Lean proofs are
`Program.Strip.reject`, `Program.Checks.no_writer`,
`Encoding.fixed_inside`, `Encoding.fixed_last` and
`Encoding.localChecks`.

**Launch padding.** Only a common start among the initial
positive signs remains. Prepend the omitted padding to both
readings and delete those extra positives singly. The whole
launch now has an accepting reading. Rails §6 forces its two
starting headers. All later variable entries belong to this
one list. Equal-looking fields reached in independent compiler
calls were never combined.

## 5. Realization

Use the reserves and deliveries of Supply §3 to prepare the desired finite list, then its launch with G. At self access to the two current positions, realize a single deletion by the two ordinary second branches of the selected V or Vₐ. They expose its tail and leave the old choices available. For an opposite pair, request by the positive's first branch through O, using the passive tag first if marked. Open the negative and select the very same positive as partner. Its second branch puts the opened tail as functions on a mixture offering both next positions. Reflection by an F of that tail, or a second branch by one of its positives, restores access to both positions. If the tail is a saved base choose its true block, which begins with F. These operations use only required choices, so extra choices left behind do not interfere. A passive endpoint is needed only for the final pair.

For that pair stop at Vₐ(t) applied to P(B,[w]), with w the requesting mixture including any extra choices. This is precisely the raw detector. Every step on the specified route is a finite sequence of individual innermost contractions. The persistence argument of Marker gives the fair-schedule assertion.
