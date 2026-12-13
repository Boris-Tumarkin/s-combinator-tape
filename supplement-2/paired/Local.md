# The reduction rules used by the guarded supply

This gives the operational foundation for [Supply](Supply.md).
All terms expand over one leaf S and ordinary binary application.
No choices of a field or of a branch are extra reduction rules.

## 1. Normal calls and returns

Write [x]=S x and P(x,y)=S x y, with application left associative.
The normal forms are precisely S, [x] and P(x,y) with normal
fields. This follows by considering the left spine of an
application. With normal operands the only enabled contraction is

    P(x,y) · z  →  (x · z) (y · z).

Call a value large if some pair P occurs in it. Call a pair
P(x,y) sealed if x is large or y is sealed. A leaf or a bracket
is never sealed, although a bracket can be large.

A call returns if it can reduce by individual innermost steps
to a normal value. For a leaf and a bracket the immediate returns
are [z] and P(x,z) respectively. For a pair the two child calls
must both return, say to u,v. The remaining call is then u on v.
This decomposition follows because an ancestor contraction is
disabled until both operands are normal. It also gives the
converse by concatenating the two child histories and the final
one. Return values are unique, by induction on a returning
derivation, comparing it to any second derivation. A child that
cannot return permanently prevents any contraction at that
ancestor. All steps thereupon take place in the two children,
possibly interleaved.

Every return contains the argument as a **proper** subterm.
A return of a bracket or a pair is a pair. If a pair returns
on a large argument its result is sealed. Prove these statements
together by induction on a returning derivation. They hold
immediately for the leaf and bracket cases. In the pair case
both u and v properly contain z and the final result properly
contains v. Since u is never S, that final result is a pair.
If z is large and x=S then u=[z] and the result P(z,v) is
sealed. Otherwise x is a bracket or pair, u is a pair and v
is large. Apply induction to u on v.

**Nonreturn lemma.** A sealed function cannot return on a large
argument. Suppose a shortest counterexample is P(x,y) on z.
If y is sealed its child call would be a shorter one. Otherwise
x is large. A large bracket [p] returns P(p,z) with p large.
A pair returning on z also gives a sealed result by the preceding
paragraph. In either case u is sealed and v is large, so u on v
would be a shorter counterexample. This contradiction proves
the lemma.

We can therefore follow a call diagram that records either
child of a split and, when both children return, also their
update u on v. Every enabled contraction in any finite history
comes from this diagram. Indeed an initial normal operand has
no internal step. Project subsequent steps independently into
the two children until an update is possible and repeat the
argument there. Conversely a finite route through the diagram
can always be followed. Leave the unused sibling in place,
except where an update requires its normal return.

There is no scheduling assumption in this decomposition. Two
distinct enabled contractions cannot be nested because the
proper subterms of an enabled redex are normal. Thus their
positions are incomparable. The steps commute and either
redex persists until contracted. In a fair history, any fixed
enabled first step of a finite witnessing route eventually
occurs. All earlier steps commute past it, so it can be placed
first without changing the subsequent history. Repeat for the
remaining finite route. In particular an enabled target call
on such a route occurs in every fair history. For simultaneous
innermost ticks one may serialize each finite set of disjoint
steps. An enabled call first created within such a tick cannot
be removed elsewhere in the same tick.

## 2. Interfaces

Below z,t,x stand for sealed values unless otherwise stated.
A request at z is z on [z]. Both z and [z] are large. A join
P(x,t) permits following either field on the same argument.
With an ordinary argument or a request bracket both fields
fail by the lemma. In each of

    D(x)=P(S,x),          P(x,[w]),          P([w],x)

the field x fails and the other application returns normally.
Here w is any normal value. No update can use the return.
Thus these wrappings keep exactly the choices of x. In
particular the presence of a previous mixture under the
bracket in P(x,[w]) gives no extra active field.

Use

    E(u)=P([u],S)       M(u,t)=P([u],[t])
    G=M(S,S)            O=E(M(G,G))
    F(t)=P(G,[t])       V(t)=M(O,t).

The following identities hold on **any** normal w and for
arbitrary normal parameters in E and M.

    E(u) · w → P(u,w) · [w]     → (u · [w]) (w · [w])
    M(u,t) · w → P(u,w) · P(t,w)
               → (u · P(t,w)) (w · P(t,w)).

The intermediate operands are normal because they are bracket
applications to normal values. The first arrows in these
displays each use exactly one contraction. No unlisted
subcomputation is required.

### Reflection and a negative

G need not be sealed. On z its first split gives D(z) on
D(z), with D(z) sealed. Following its active child reflects
z on D(z), and the other child is normal. On c=[z], put
g=D(c). Here G on c returns

    G · c  →  g · g  →  [g] (c · g) = P(g,P(z,g)).

In F(t) on z the G child therefore fails and the right
child [t] on z is normal. In F(t) on c the G child returns
as just given, while [t] on c gives e=P(t,c), sealed. Now

    P(g,P(z,g)) · e  →  (g · e) (P(z,g) · e)
    P(z,g) · e       →  (z · e) (g · e)
    g · e            →  [e] (c · e) = P(e,P(z,e)).

The two g returns are blocked beside z on e, which cannot
return. This is exactly the opening operation. It supplies
the requesting mixture z as functions on the wrapping e of
the opened tail t. In particular it never supplies z as a
second active component of the argument e.

### Passive functions and the isolated spare

Let T₀=S and Tᵢ₊₁=[Tᵢ]. Use

    tag=P(O,T₈)        B=P(O,T₉)        A=P(O,T₁₀).

On w=z or w=[z] the first branch of O gives M(G,G) on [w].
Its first split gives F(w) on F(w). The value F(w) is sealed,
even for a bracket w. The ordinary F calculation above needs
only a normal parameter w because the [w] child is blocked.
The spare therefore reflects forever. More explicitly, each
further active argument is F(w) up to iterated D wrappings,
and the F can only reflect on it. There is no request from
this computation. The other branch of O gives w on [w],
a request for ordinary w or a normal bracket application
when w=[z]. Each of tag, B and A adds a returning tower
sibling beside this failed O call. Thus all three have the
same continuing behavior. A itself is used for marked signs.

### Positives, reserve and menu instructions

For this row take M(u,t) with **both** u and t sealed. On
ordinary z its two continuations are u and z on P(t,z).
That argument is a sealed join exposing exactly t and z.
Both continuations fail. On [z] the only continuing branch
is u on P(t,[z]). The latter is a wrapping of t alone and
the bracket sibling is normal. The failed u branch blocks
the update. The instances are

| Function | u | t |
|---|---|---|
| V(t) | O | signed tail t |
| marked positive | A | signed tail t |
| T(x) | menu action L | C(x)=F^d(x) |
| H | reserve builder h | tag |

Each listed tail is sealed, including the last tail of a
body, which is a sealed saved input or B. In particular
the marked sign has literal function P([A],[t]) before
executing its M split. At an opening the call with that
function and e=P(B,[z]) is an actual enabled redex.

### Compiler and auxiliary calls

For Push(u,b)=E(M(u,b)), b is G, [O], [A] or [L].
Each b is large. Each Push is sealed since its left
bracket contains a pair. The menu L is a nonempty join
of Push sites, or one such site. Thus L and the builder
h are sealed too. On z the E split gives a request and
M(u,b) on [z]. The request fails by §1. For the other
branch the M formula gives

    (u · P(b,[z])) ([z] · P(b,[z])).

The argument P(b,[z]) is sealed since b is large. The
bracket application is normal. Either u is a remaining
Push, sealed, or u=G, which fails on that argument by
reflection. In both cases the bracket return is blocked.
This verifies by induction every step in the compiler
including its last instruction and every spare. In
particular the helper M(u,b) never acts on an arbitrary
ordinary input in this calculation.

### Why the interface table is exhaustive

Fix the tag being tested. For a concrete application t define
C(0,t) to hold always. Define C(n+1,t) to mean that no occurrence
of the marked call is enabled in t and that C(n,t′) holds for
**every** single innermost successor t′. The excluded observation
is the genuine call with normal operands. Marker §§2–3 show that
this suffices for the raw subtree test. Using the bound n keeps
the proof valid on infinite computations.

At each n keep these obligations together.

* An ordinary call has a represented function field on a
  represented sealed argument. Each available positive has
  the prescribed continuation on that argument. A mark with
  the terminal argument is the one successful exit.
* A request is a represented field from a mixture y, applied
  to the bracket of **that same** y. An opening continues with
  y on the opened tail wrapped by the blocked bracket. This
  retains the partner set of the request until a field is
  selected.
* A site has one of its actual remaining instruction lists
  on its constructed argument. Its possible spare starts are
  precisely the suffixes, including the original input and
  the fully built word. Auxiliary calls are the returning
  computations displayed in this section or are permanently
  blocked at the parent with each child checked separately.

Here is the induction rule which makes this list sufficient.
An application has a root step, a left step, a right step or no
step. A normal operand allows no step inside it. A split on
normal operands is therefore forced if a step is taken there.
In a returned helper follow its displayed finite computation
until either the budget ends or its result is available.
When one child cannot return, the parent has no root step at
any later time. C for the two children then implies C for the
parent by induction on the budget, reducing the bound for the
untouched child as well. Failure persists after a step, since
a return afterwards would be a return before the step.
When both children return, uniqueness of the two results makes
the next application independent of their interleaving. Until
then a hit must be inside one child. This covers partially
reduced contexts as well as the displayed complete calls.

To close the induction, a join recurs on either child, a
wrapping on its sealed field, and G on the reflected argument.
The F ordinary case reflects or blocks as calculated above.
The F bracket case supplies the opened argument to the
requesting mixture. V, H and T use the two M branches, with
the first giving the passive action or the exact compiler site
and the second applying the old argument to the enlarged data.
A bracket in that second branch returns locally. The E spare
and each remaining Push use the compiler case above. O and its
tag extensions end in the passive cases. Those are all outer
constructors of Supply §2. Each recursive invocation on a
new application follows at least one contraction. Selecting a
subfield without a contraction strictly shortens the remaining
path in the existing join. Thus induction on the budget and
then the selection depth suffices. Supply §5 supplies the
actual closed collection of represented arguments. The formal
versions are `Exclude.Clear`, `Exclude.Rules` and
`Exclude.rules`.

All constructed top-level values in the continuing
calls are now accounted for. A joining operation or
wrapping preserves sealing. Every compiler step produces
a sealed new argument. Every bracket request has sealed
contents, apart from the explicitly evaluated auxiliary
calls above. The isolated spare can involve F of a
bracket but it has no other interaction. The only
updates with two returning children needed beyond the
first arrows of the E and M formulas are the G return
and the F opening just computed, and the auxiliary
terminating calls displayed with them. In particular
arbitrarily interleaving unused siblings cannot create
a further continuation that merges their results.

## 3. What the rules imply for an observation

Any tested opening in these rules is a real call on
normal operands. In particular when a marked partner
is an active field of a requesting mixture, each
descent to it through a join or wrapping preserves
e literally. No equality between subterms in two holes
is required.

The call diagram by itself does not classify arbitrary
raw subtrees. An observer can also see an unevaluated
outer application and the partial work in a blocked
sibling. For the specific two-hole detector the missing
step is proved in [Marker](../crossing/Marker.md).
Briefly, the small bracket [B] cannot be created by
a contraction on any of the reached arguments. Its
original location is the final F(B). A tested right
side P(B,[w]) must therefore be born from that field
on a bracket. Until its first use the only possible
opposite terms are the three G states of §2. None is
the tested left side. The opening calculation then
exposes the partners, and a subsequent update strictly
increases argument size by §1. Marker follows the
normal child terms and remaining initial syntax as
well. Thus the reduction analysis and this separate
raw-pattern argument cover both enabled observations
and transient applications. No such claim for an
arbitrary detector is needed.
