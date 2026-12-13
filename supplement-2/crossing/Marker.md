# A raw two-hole observation for a dynamically written packet

This lemma concerns the exact seed of [Supply](../paired/Supply.md) with the marked positive described here. It also applies if the prescribed sites have many copies of the marked positive. The packet layout will use it only at one logical position.

## 1. A tag for an opening partner

Write T₀=S, Tᵢ₊₁=[Tᵢ]=S Tᵢ and P(u,v)=S u v. Use the G, O, B, H and T(z) of Supply. In particular B=P(O,T₉) occurs at the bottom of the unique initial terminal word. Put

    A=P(O,T₁₀)       Vₐ(t)=P([A],[t]).

At a marked positive write Vₐ instead of V, so the corresponding entry of the compiler list is [A] instead of [O]. Both are closed normal list entries. The operational rows for V are unchanged up to a passive tag. Indeed A on any argument supplies O on that argument and a normal tower application, trapped beside the failed O call. This also applies to a bracket argument. All these positive letters still have a sealed parameter.

Use the raw pattern

    P([A],[*]) · P(B,[*]).

Here the dot is one more binary application. Both stars are independent holes of completely unrestricted shape. They need not match equal terms or even normal forms. Everything else expands literally into the binary symbol of application and the leaf S.

**Lemma.** A match in any finite individual innermost history requires an opening of the terminal F(B) with an actual marked positive as the partner. Conversely such an opening reaches a matching enabled redex, hence a match on every fair history of the original seed, including parallel ticks.

## 2. The right side fixes the source of the match

Write X for the initial argument in G · X and put m = leaves(X).
For the right-side argument we need just three facts about the seed.

1. G and X are normal and m is strictly larger than leaves([B]).
2. Every occurrence of l · [B] has l = [G].
3. No occurrence of [B] · [w] is present.

**Syntax proof.** The normal-value constructors are S, a bracket
on a value and P on two values. Each list entry is normal and
each Push, join, sign or wrapping made from such values is normal.
The terminal ends in F(B) = [G] · [B]. This occurrence of [B] is
strictly inside X, proving the size inequality.

For the other two facts use the following simultaneous test at
each constructor. Record whether the entire result equals B or
[B], whether every right child [B] has left sibling [G], and
whether [B] is ever a left child. At an application inherit the
two child tests and check the new edge on each side. A bracket
equals [B] only on B. A pair equals B only when its fields are
O and T₉. Towers consist solely of nested brackets. G and O
pass the tests by substitution. The passive tag has tower 8
and all prescribed event towers have indices other than 9.
Tower indices are distinguished by their leaf counts. The
terminal F(B) passes the parent test by the displayed formula
and is itself neither B nor [B]. Starting with this one
exceptional constructor, all enclosing negatives and positives
have their usual first fields and a bracketed tail. Neither
can equal B, and the tail is never B. In the compiler the
entries G and brackets of actions pass the tests. In making
the next M or E the bracketed functions and the S field of E
cannot form O,T₉ as the two fields. A single Push has this E
form. A nonsingleton menu joins sealed sites or submenus, so
its right field is not a tower. The H and terminal choices
are M forms. The two outer joins have a pair on the right,
and the seed application has a pair on the left. Thus no
other constructor makes the exceptional child, and it is
never a left child initially. These inductions are
`Supply.initial_syntax` and `Supply.initial_size`.

**Invariant under individual contractions.** At every depth
a nonnormal application has a left child different from S
and a right child with at least m leaves. This holds initially.
At an innermost split P(a,b) · z the argument z is normal and
has at least m leaves. The new calls a · z and b · z satisfy
the invariant. If either function is S its child call is
already normal. The outer application has a nonleaf left child
and the right child b · z contains z. At an untouched ancestor
a changed left child cannot become S, and a changed right child
cannot shrink in leaves. A previously normal ancestor cannot
contain a contraction. This proves the invariant at every step.
It implies that **every bracket has normal contents**, including
one inside a partially reduced term.

Fact 2 persists. The right children in a newly split application
are z or b · z, both too large to be [B]. A changed right child
at an older application contains the result of a contraction
and is likewise too large. If the old right child is [B],
its sibling [G] is normal and cannot change.

Consider the first new occurrence of [B] · [w]. Neither bracket
can be created by changing a subtree into a bracket. A root split
has an application as its left child, a change on the left
cannot produce S, and a change inside a bracket is impossible.
At a fresh split the outer node has left child a · z too large
to be [B]. The child a · z would require a = [B], but then
S · a in the old function contradicts fact 2. The child b · z
requires b = [B] and z = [w]. Fact 2 applied to [a] · b forces
a = G. The parent redex is exactly F(B) · [w]. Old occurrences
copied into new subtrees trace back one step. This proves the
birth assertion without enumerating reduction orders.

## 3. No transient left side can counterfeit the tag

At any raw match the two holes occur inside brackets. By §2
their contents are normal. The fixed fields A and B are normal
as well. Consequently the matched application is already an
enabled innermost redex. This argument works even if the parent
or a sibling is still reducing. It does not require a size
bound on either hole or a separate argument that [[A]] cannot
be rebuilt. See `G3.enabled_of_raw`.

For completeness, apply the call invariant in Local §2 to the
enabled occurrence. In every ordinary call check the function
at the root *before* taking its split. A request bracket is
never the required pair argument. A join has a sealed field
where a bracket would be needed. D has a leaf there. In either
one-sided wrapping the sealed field again prevents a match.
G and F have different first fields. O and Push have the S
field of E, and passive towers cannot be the required pair.
A passive tag has its own two fixed fields O and a tower,
with O different from [A]. For an M call the first parameter
must be exactly A. Neither the builder h nor the data menu L
equals A. A single site has right field S and a nonsingleton
menu has a sealed right field, whereas A has right field T₁₀.
An ordinary positive uses O and a differently marked positive
uses a different tower. In the two helper splits the intermediate
functions and arguments are the explicit bracket applications
of Local. Their helper actions are the remaining compiler,
G or a passive field, and the auxiliary M receives a bracket.
In the F(B) bracket case the initial left partner is G · [w],
which is not normal. Its return is P(g,P(w,g)) for g=P(S,[w]),
whose right field is a pair. Further selection is through w
on P(B,[w]). The failed-branch and returning-helper rules
of Local exclude a new parent call from an unused sibling.

The only surviving function is therefore the marked sign.
In the represented argument P(B,[w]) the exposed left field
is the terminal base. The right-side birth proof and the
request rule identify the actual negative opening. The
complete case check for a represented argument is
`Exclude.noPos` and `Exclude.rules`. This step distinguishes
an arbitrary raw pattern from the particular route used to
construct one.

Conversely the G calculation and descents through the
requesting mixture give the marked sign on that argument.
Enabled innermost redexes have incomparable addresses. Their
proper subterms are normal, so contracting a different enabled
redex leaves the first enabled at the same address. Commute
the finitely many intervening disjoint steps past it. Induction
on the length of a successful route, using fairness for each
successive step, gives the hit on every fair history. Here
fairness means that every enabled occurrence is contracted
after finitely many further steps. Parallel ticks contract
all current enabled occurrences and can be serialized in any
order. Each enabled observation persists until its own step,
so the tick sequence encounters the same observation.
