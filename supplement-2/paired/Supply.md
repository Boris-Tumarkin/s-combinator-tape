# A guarded reserve for one sequence of signed blocks

One closed S seed can prepare arbitrarily many instructions and
write an arbitrary finite sequence from a fixed palette. On the
specified routes there is one complete data successor at each
boundary. On **every** route a saved argument which offers an
unguarded block start offers no second data field at all. Other
saved arguments can offer proper suffixes. The statements below
describe the physical generator. To use it in an undecidability
proof one still needs to justify which paths can pass the verifier.

## 1. Seed and parameters

Use [x]=S x and P(x,y)=S x y. Write Tᵢ for the i-fold bracket of S.

    E(a)=P([a],S)     M(a,b)=P([a],[b])      D(x)=P(S,x)
    G=M(S,S)          O=E(M(G,G))           B=P(O,T₉)
    V(x)=M(O,x)       F(x)=P(G,[x])         tag=P(O,T₈)
    Push(a,b)=E(M(a,b)).

For a list of values C, let Build(C) start at G and replace its
current value u by Push(u,b) for each b in list order. On input
s it has a path to G on the composition of the maps x ↦ P(b,[x]),
in the displayed order, outermost first. Write a plus for [O] in
such lists and a minus for G. They produce V and F respectively.
Sign strings also denote functions.

Let d≥2. Use a finite palette of ordinary words Y and one terminal
word Yₑ. Every word starts with at least k minuses. Ordinary words
end in at least a consecutive minuses, with a≥2. The terminal
word needs only to end in one minus, directly over B. Allow a
special launch word +^p I with p≥1, I starting in minus, ending
in at least a minuses and having strictly more than p minuses.
Use c as an upper bound on positive runs in the words and I,
excluding compiler and launch padding. The construction works
also with no launch site. Parameters of particular interest are

    k≥7,   a=2k,   c=a+k,   r=k−2,   ℓ=k−1,   d=k−5.

For ordinary Y with n minuses take the action

    Build(+^(n+d+2) − Y).

Let L be a join by P of these actions and Build(+^p I) if
present. Each site is a function on a sealed input. Define

    C(z)=F^d(z)           T(z)=M(L,C(z))      R(z)=F(T(z))
    h=Build(+^(d+1) − [L] −^d)                 H=M(h,tag)
    Kᵢ(Y,x)=V^i(F(Y(x)))                       Jᵢ(z)=V^i(R(z)).

The [L] in the list for h is a single value. The minus before
it constructs R(z) and the final d minuses construct C(z).
Use the **one** closed application

    G · P(H,P(O,K₁(Yₑ,B))).

K₀ has one extra minus around a complete word. The letters K and
J count spare positive signs. All statements about signs and
fields below are by origin.

## 2. Local rules

A pair is sealed if its left child contains a pair or its right
child is sealed. On an argument containing a pair a sealed
function cannot return. The proof and the full local branch
analysis are in [Local](Local.md). Every ordinary argument below is
sealed. Joins are binary P trees of sealed arguments. A wrapping
of x can be made by D(x), P(x,[w]) or P([w],x). They leave the
active choices in the sealed child alone. Splitting a wrapping
cannot use the normal sibling beside that failed child. A field
list stops at the specified instructions and signs, keeping their
exact saved parameters. Write x+y for union of the lists when
the precise join and wrappers are immaterial. A request on y
is y applied to [y].

The two splits of E and M give

    E(u) · y    →² (u · [y]) (y · [y])
    M(u,t) · y  →² (u · P(t,y)) (y · P(t,y)).

Either child may be followed. In particular Push(u,b) on y has
a request spare and a route to u on P(b,[y]). The unused [y]
in the M split applies normally and stops. The branch with u
does not return. A remaining Push is sealed. For the final
u=G the argument P(b,[y]) is sealed, since b is G, [O],
[L] or the marked variant [tagₘ] of §5. Thus the G reflection
below applies. This proves the Build formula and
lists all spares, one request on each previously formed suffix
including the original input.

Here are the continuing choices. In the bracket column y is
the contents of the bracket. Wrappings are suppressed.

| Field | On y | On [y] |
|---|---|---|
| O, tag, B | request y | no productive continuation |
| F(t) | reflect y on itself | y on P(t,[y]) |
| V(t) | O or y on t+y | O on t alone |
| T(z) | L or y on C(z)+y | L on C(z) alone |
| H | h or y on tag+y | h on tag alone |

The last three rows use the M formula. At a bracket the second
branch returns normally and is blocked beside the failed first.
O has an additional isolated F(y) on itself, followed only by
reflection, also for bracket arguments. Indeed M(G,G) on [y]
yields precisely that call. The passive tags add returning
tower siblings to O. For ordinary y the G child of F yields
D(y) on D(y). On [y] it returns P(g,P(y,g)) with g=D([y]).
Applying this to P(t,[y]) exposes exactly the y call, with
the g calls returning and blocked. These calculations cover
the auxiliary branches.

All useful ordinary updates on a mixture can therefore add a
V tail, C(z) or a passive tag, reflect, request, or invoke a
compiler as above. A V on a bracket restarts with its tail
alone. At an opening of F(t), the old argument y is blocked
under the bracket in P(t,[y]). Just **one** old partner acts
there. It can add a V tail, start a compiler with a tag or
C(z) added, add one of those without starting it, or leave t
alone. In particular a T partner cannot reinsert itself. L
is never an ordinary data field. It is used only as a function
after T.

## 3. The constructive path

Call the two operands self if both offer the indicated active
choices. G supplies self by reflection. From self a positive can
add its tail while keeping all old choices by two second branches
of that positive. Its first branch can request via O. After
opening a negative with a V partner take the second V branch.
This gives the opened tail as functions on a union of that tail
and the positive's continuation. An F in the opened tail can
reflect through G. A V, T or H there can use its second branch
to give both choices again, along with at most its own additional
contribution.

**Reserve.** Begin at self with H, O, the terminal K₁ and
the already produced reserves. Choose H and its first branch.
Put z=P(tag,y) for the actual input to h. Reach G on J_{d+1}(z),
obtain self and peel every V while keeping the longest one.
Open R(z) with J_{d+1} as partner. This gives T(z) as functions
on its union with J_d(z). Use the second T branch twice. This
adds C(z). Open its d negatives with J_d,…,J₁ as partners in
turn. Use reflection at the intermediate negative tails and
the second H branch in z at the last step. The resulting self
has the earlier choices and exactly one additional reserve R(z).
There is no unguarded T. Iterate to obtain n+1 reserves for
n ordinary writes. Each saved z has just the older reserves,
H, the terminal K₁ and passive fields.

**Delivery.** Suppose self offers V(F(b)) and a selected R(z).
Open R(z) with that positive. Use T twice as above to obtain
self with T(z), F(b) and C(z). A request is available by T's
first branch and the spare of the first Push at any L site.
Open F(b) with T(z) as partner and take its first branch. The
actual resulting call is

    L · P(C(z),P(b,[w]))

where w is the requesting mixture. Its argument offers exactly
C(z) and b. In particular neither the old terminal choice nor
T is free. To start, use the terminal K₁ and the newest reserve.

**Write.** At such an L call write x for its argument, choose
an ordinary site and reach G on V^(n′+d+2)(F(Y(x))), where n′
counts the minuses in Y. Keep the longest V, peel to F(Y(x))
and open this minus and all n′ body minuses in order, using a
successively shorter padding V for each payment. At a body plus
expose its tail by the ordinary second branches. At the final
opening reflect by the guard in the restored x. This gives self
with x and K_{d+1}(Y,x). Spend d more payments on C(z) from x,
using the same route as in the reserve step. Now z and K₁(Y,x)
are present. Use delivery with the newest remaining reserve in
z. The only data body in the next L argument is Y(x).

Thus any specified list can be written, last block first, with
just one data continuation at each constructed boundary. Finally
choose the launch site to reach G on +^p I(x). All steps are
individual innermost contractions. Enabled innermost redexes have
incomparable addresses and persist until contracted, so a finite
path to an enabled call also occurs under every fair innermost
schedule.

## 4. What spurious branches can deliver

Distinguish intervals inside a compiler's private word from
ordinary mixtures. A **saved input** is an argument of h or L
at entry, including an input reached when H or T is the partner
of an opening. It includes the arguments stored under signs and
guards. The terminal body has base B.

**Ordinary writer.** Up to first active contact with x, all
continuations are signed suffixes, G reflections, requests and
the passive spares of §2. Each spare starts on a suffix of the
padded word. Reaching x, other than by the first spare, requires
opening its last F. At that opening there is at most one
additional contribution, the tail of a single V partner. If
it still contains writer padding or ends exactly at K₀, it is
Kᵢ with i≤d+1. Indeed reaching x after entering the padding
requires n+1 openings by tracing that particular x copy through
its negative ancestors. Each opening preserving padding requires
a padding partner and removes one V. No opened tail ever contains
this padding. All other contributions are proper body suffixes
immediately after a positive. In particular an intact unguarded
Y cannot be returned beside x.

**Launch.** The same argument leaves no launch padding, since I
has more than p minuses. Its only possible extra field is a suffix
of I immediately after a positive. A two-reading launch can
indeed have a second live reading when the first reaches x.

**Final run.** For either type of site a surviving proper
body suffix must follow **at least a consecutive positives**
of that body. Trace the last a negative ancestors of the
returning x. If a spare started within those negatives there
were no positive partners. Otherwise the final minus can
only have been supplied by the penultimate opening, and so
on through all a openings. None after the first could be
supplied by a V tail. An intervening opening would lose a
waiting negative, so follow the actual final copy. At every
intermediate stage the opened side offers only its next
negative. The other surviving field must be supplied by one
V partner, and can undergo only further positive deletions
before it must pay for the following opening. Thus the same
run pays for all a openings. The initial minus of each body
separates it from padding. An internal run of length m can
leave at most m−a positives. This proof allows a genuine
launch continuation to be the surviving suffix.

**Reserve writer.** The only negative before T(z) is the one
in R(z). At its opening a retained Jᵢ has i≤d. Thereafter T
is an ordinary field of §2. A spare at T asks T and gives L
only on a wrapping of C(z). A spare on F^j(z), 1≤j≤d, asks
that field alone. At its opening the partners only reflect on
the tail. For j>1 this leaves pure reflection, for j=1 it
restores z without any extra active field. Earlier spares
give the request at entry. No private reserve suffix can
export a short guard as an extra V tail.

Thus outside private intervals the possible active fields,
besides passive fields and H,T, are

* Kᵢ with 0≤i≤d+1, Jᵢ with 0≤i≤d and guards F^j(z) with
  1≤j≤d,
* suffixes of Y, Yₑ and I over their respective saved bases.

The initial self satisfies this accounting. The private exits
just proved and the ordinary table give the induction. The
bounds concern exposed fields. A compiler's private padding
may be much longer.

## 5. A closed set of menu and interior states

Use now the parameters k,a,c,r,ℓ,d displayed in §1. The following
word hypotheses suffice.

1. Each data body, including Yₑ, has the form F^k A. The rest A
   of each ordinary body includes the whole final F^a run.
2. In the data bodies and I, every positive run of length at
   least a has length at most c and is followed by F^ℓ b.
   Here b denotes the remainder of that particular body. For a
   nonterminal body, including I, b contains the whole final F^a.
   All shorter positive runs are unrestricted.

Write Sᵢ for **any** of the suffixes

    V^i F^ℓ b,        0≤i≤k,

including its exact saved base under b. Write S⁻ for F^(ℓ−1)b
with the same base. Thus S₀ and S⁻ differ by a minus. Denote
the short guard F^(d−1)(z) by C⁻(z). In this section a true
block is an unguarded complete Y(x) or Yₑ(B). Keep all identities
by origin, even if some binary trees coincide.

One may mark a designated positive sign by taking

    tagₘ=P(O,T₁₀),      Vₘ(t)=M(tagₘ,t).

Use [tagₘ] at that list position instead of [O], or Vₘ itself
in the terminal word. All sign and run counts are unchanged.
On ordinary y this positive gives tagₘ or y on P(t,y) and on
[y] gives tagₘ on P(t,[y]). Its tag has the same continuing
branches as O, with an extra blocked returning tower sibling.
When used as opening partner the literal call is Vₘ(t) on
P(u,[w]), exactly as for an unmarked positive. Neither
reflection nor passage through a join or wrapping changes its
function tree. The marking applies throughout §§1–5.

**Menu theorem.** Outside compiler intervals, every continuation
is covered by the following menu states, the descents from these
states specified below, or sterile work. A menu can have any
of the fields

    passive O, tag, B
    H, T(z)
    Jᵢ(z) for 0≤i≤d,    Kᵢ(Y,x) for 0≤i≤d+1
    C(z),               Sᵢ for 0≤i≤k.

It can also have at most one distinct protected field, from

    a true block,        C⁻(z),        S⁻.

If a protected field is present, neither H nor T is present.
In a **saved input** with a protected field the only other
fields are passive ones and full guards C(z). Every saved
input is a menu. There is no need for a bound on the number
of full guards or surviving Sᵢ fields.

Here and below, listings of possible companions allow their
absence. They are upper bounds. At an opening the selected
partner may be an incoming function on the just opened tail.
The state description counts the data fields after using that
partner. A function H or T used there does not become a data
field by this use.

### 5.1. Ordinary menu steps and first openings

Use induction through menu visits, including the point at which
a new compiler input is saved. A positive's tail in a menu is
one of Jᵢ, Kᵢ or Sᵢ, at an index strictly below the previous
one. Call these the positive contributions. No such contribution
is H,T or protected. Positive exposure, restarts, reflection,
requests and the ordinary additions of tags and full guards
obey the menu assertion. In particular if an H or T already
in a menu launches a compiler there, the input has no protected
field. Its bracket case saves only a tag or a full guard.

For each of the four kinds of unprotected negatives the table
below gives the entire opened side, ignoring the blocked bracket.

| Opened field | New side |
|---|---|
| K₀ | a true block |
| J₀(z) | T(z) |
| C(z) | C⁻(z) |
| S₀ | S⁻ |

The old partner can supply one positive contribution, only a
passive tag or full guard, or nothing. It can instead start h
or L with only that tag or guard added to the new side. In
particular a T partner opening S₀ **can** cause S⁻ to be stored.
The new side in this table never supplies a protected field
and H or T together. If a protected side is saved, its only
companions are the permitted tag or guard.

At a private ordinary write or launch, §4 shows that at first
return we have the old menu and at most one additional field.
This field is either Kᵢ in the stated range, or the suffix of
a run after spending at least a positives. The second word
hypothesis identifies the latter as Sᵢ with i≤c−a=k, including
the case i=0. No protected field, H or T is added. The private
reserve alternatives of §4 lead to the saved z, to T(z) and
possibly Jᵢ, or to an L invocation with just C(z). These are all
permitted. The initial self is a menu with no protected fields.

### 5.2. Protected descents

Suppose the negative opened in a menu belongs to a protected
field. No H or T is available as partner. After the opening
the new side is accompanied by at most one positive contribution.
The following bounds hold on reaching the displayed end of the
run along this strand.

| Source | Negatives to spend | New side | Possible extra field |
|---|---:|---|---|
| C⁻(z) | d−1 | saved z | a positive contribution |
| true block | k | A | S₀ |
| S⁻ | ℓ−1 | b | Sᵢ with i≤2 |

Indeed until the end of the run the opened side supplies just
the next F. If it survives each opening, its only companion
which can keep contributing loses one V at each step. Ordinary
deletions can reduce the index further. A companion starting
as J or K has at most d+1 positives, fewer than either k or
ℓ−1. An S has at most k, and k−(ℓ−1)=2. This proves the table
on continuing through the indicated run. The C⁻ row returns
to a menu, since the positive contribution cannot supply H,T
or another protected field.

There is also a possible change of strand **during** one of
these descents. After the first opening and before finishing
the run, the only alternatives to the waiting F are from a
single positive contribution and its ordinary tails down to
its own first minus. These are a valid unprotected menu on
their own. If a different negative is opened, the waiting F
cannot keep its origin as partner. It merely reflects on the
opened side. All other partners are from that unprotected list.
So §5.1 applies to the new opening, dropping the pending run.
A bracket restart on a positive likewise keeps just a menu
field. This handles abandoned descents without assuming that
a single origin is voluntarily followed to completion.

### 5.3. Live interiors

The last two rows of §5.2 enter the actual body interiors. At
entry no J, K, H, T or guard is left. Every active sign comes
from one of the indicated suffixes, with the passive terminal
B allowed if already reached. Until a nonterminal base is
reached the entire computation consists of the V,F rows and
passive operations of §2. In particular there is no compiler
on an arbitrary interior suffix. A terminal exit can supply
B, but not a menu instruction. The other reading, if any, may
continue.

At the first nonterminal base reached in this interval, the
exiting strand has traversed at least its final a negatives.
The entry suffixes A and b contain them by hypothesis, as do
the nonterminal S companions. Trace the actual exiting copy
as in §4. Its final a openings must have a single positive run
as partner throughout if there is any extra signed contribution
on exit. No positive run can cross a body end. Every contributing
run therefore leaves a suffix Sᵢ with i≤k by the second word
hypothesis. The opened base is an earlier saved menu. Restoring
it with this one contribution respects the menu theorem. This
completes the simultaneous induction.

### 5.4. Consequences and limits

Every saved input offering a true block has that **one**
unguarded block with only passive fields and full guards.
Even after recovery from a contaminated older menu, storing a
second partial guard or a second S⁻ beside such a block is
impossible. To reach an A start from a saved input by following
the exposed body paths takes its k preceding negatives. A b
start after the long positive run requires at least ℓ−1 negatives.
In particular the only one-minus discount for that latter
access is the explicitly allowed S⁻. A full run V^c or its
suffix V^(c−1) within a body cannot be active in a menu. In a
live interior there is no J or K. Consequently neither of these
two run positions can meet the spare K₀ of an ordinary write
in these phases. A genuine block's last F leading to a saved
input remains possible.

Several Sᵢ can coexist. An Sₖ can pay the negatives of another
S₀, or even of a stored S⁻. One must account for the possible
b entrance with an S₂ companion in a verifier. The theorem does
not exclude that entrance by a freshness assumption.

### 5.5. Origin of a simultaneous true block and Sₖ

Consider the first coexistence of a particular true block and
an Sₖ in a menu, following copies backwards through unchanged
fields and ordinary exposure. This includes coexistence in the
request that uses the first positive of Sₖ to open the true
block. This pair **must** have been supplied at the final
opening of a nonterminal body, either an ordinary Y or I.
The true block is exactly the one in the saved base of that
body. The Sₖ comes from a positive run of length exactly c
with exactly its first a signs consumed as partners of the
last a minuses of the exiting body. At a private writer or
launch exit the contributing run is in that same new body.
At a live interior exit it is a run on the actual concurrent
reading. This statement permits a common start in a proper
suffix. It does not require that the two readings have been
distinct since the beginning of a body.

Indeed no saved input contains both fields. Initial data have
no true block. Ordinary menu steps and positive restarts cannot
create Sₖ from a smaller index or produce a true block. Among
the four openings in §5.1 only K₀ creates a true block and
an incoming V partner there can contribute at most Sₖ₋₁.
An H or T partner can give a fresh invocation, already
accounted for at its own exit. A guard descent restores only
a saved z and at most a positive contribution of strictly
reduced index, so cannot create the pair. A change of strand
in §5.2 returns to the same opening cases. A reserve compiler
cannot add Sₖ, including on its spares. This exhausts all
alternatives to the stated body exits. At either such exit
the final-run argument of §4 gives the bound c−a=k.
Equality leaves no room for an earlier deletion from that
run. This proves the full provenance assertion, including
the identity of the particular saved continuation.

The terminal variant with a final V^c F^ℓ V F F over B
is covered. Its b is the terminal V F F. A terminal exit
produces only B on its own side. It cannot restore a saved
menu, but the terminal run may be the contributing run
at a different body's exit.

### 5.6. The address of the true successor

For any invocation by origin of the data compiler L whose
actual input x offers a true block Y, the input has the
**literal** shape

    x = P(C(z),P(Y,[w])).

Here Y includes its continuation, and may be the terminal
block. Indeed L is invoked by T(z). A bracket action gives
only a wrapped C(z). An ordinary action by a T in a mixture
cannot see a true block there, by the protected-field
assertion. Thus T must be an opening partner. The only
opening with a true block on its new side where T can be
such a partner is the K₀ row of §5.1. An opening returning
a saved base through C⁻ has no T available, nor does a
private or interior final opening. The K₀ opening gives
the requesting w on P(Y,[w]). Descents through w to T(z)
do not change the argument. Its first M branch supplies
exactly L on the displayed x.

Use left and right directions in the raw binary application
tree. From x the path **right, left, right** leads to Y.
In any V, Vₘ or F sign the path **right, right** leads to the
next parameter. These paths are independent of the sizes
and contents of z and w. They apply at every saved entry along
the successful packet list because each ordinary packet and
the launch were produced by L. In particular the raw marked
call need not record any generation history to give access to
the subsequent sign string. The interpretation of those signs
as a tape or other output separately uses the chosen verifier.

## 6. Literal checks

Run `python -B supply.py` and `python -B double.py` in this
directory. They use the binary S operations of
[literal.py](literal.py) and need no additional modules.
Each contraction checks
its own normal operands. Syntax sharing is immutable and affects
no unselected occurrence. The containing reduct is rebuilt.

The first program checks reserve production, delivery, arbitrary
packet writes and launch. With short test words it makes 64
writes and launches after 66,034 contractions. With k=8 and a
body containing the full 24-positive run and 16-negative tail,
eight writes and launch take 20,406 contractions. An additional
test deliberately uses a short terminal outside §5 and obtains
an actual marked terminal call in 795 contractions.

The second program goes through two visits to the **same
marked block** with parameters satisfying §5. It uses artificial
words so that no tape or state labels are needed. Put

    A = F^k V^ℓ F V       Q = V^c F^ℓ V F       E = F^a
    Y = A Vₘ E           Yₑ = A Q F
    I = E V^ℓ F V Q Q E.

Use as many launch positives as there are negatives in I up
to the second Q. The program grows two reserves, delivers Yₑ,
writes Y and launches. It reaches the first active return of
the launch base with Sₖ from the first Q, then meets the
marked Y, skipping that mark on this visit. The second Q
supplies the comparison with Yₑ. The terminal Q brings back
the original Y from the very same launch base. The program
checks the identity of that Y and its Vₘ, then the literal
call Vₘ(t) on P(B,[w]). For k=7,8,16,32 these paths take
5,769, 6,583, 13,095 and 26,119 contractions.

The variant with a separator uses the short test lock
Z=V F F V. In I replace the second Q by Q bar(Z) F^r Q,
where the bar exchanges V and F. In Yₑ insert
Z V^r F^c V^ℓ F V after A. The launch padding now pays to
the last Q. During the terminal comparison the two interior
grants are used, the separator and its complement align, and
the internal F^c is paid in full. The same block is recovered
with its actual marked partner. At k=7,16,32 these paths
take 7,619, 17,096 and 33,944 contractions. The tests check
the physical mechanism. The all-branches results rely on
§§4–5.
