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

Write X for the initial argument in the seed G · X. Both operands are normal, X strictly contains B and X has more leaves than either [B] or [[A]]. A new application created by a contraction with argument z has right child z or a whole application to z. Every later contraction argument has at least as many leaves as X. To see this, the initial redex has argument X. As long as an original normal subvalue is carried intact no contraction takes place inside it. Every new application takes one of the indicated right children, and further changes to a right child cannot reduce its leaf count. This proves the assertion inductively, including at older applications enabled when their children finish. In particular a new occurrence of the small tree [B] cannot be built. For a changed subtree of small size the same bound follows from the first contraction inside it.

In the starting normal operands every [B] is the **right** field of F(B). There is no P(B,u) there. To see the occurrence assertion, B has the distinctive pure right tower T₉, different from the passive tag of H and from A. It occurs as the terminal parameter and nowhere in the compiler templates. The sign immediately above it is F. A copied F(B) stays intact until it is used as a function. It cannot be split in any other way, since proper subterms of a normal value cannot contract. On splitting, the piece [B] is used as the function of the normal child call [B] · z, giving P(B,z). In that value [B] is now just a raw left prefix. A prefix cannot subsequently be detached as an operand. The pieces detached in splitting P(u,v) · z are u, v and z, all right children. Thus a right side P(B,[*]) of the detector must originate as [B] · [w] in an F(B) contraction. An ordinary nonbracket argument z could not change into a bracket inside the normal child call.

In the operational rows, F(B) at a bracket can only be opened by a request on a sealed mixture w. In detail, T and H have sealed continuing inputs, even when used on a bracket. The private lists use their constructed suffixes on sealed inputs and issue the indicated requests on them. The auxiliary calls of a Push at a bracket act on its static M and the requested data. An isolated spare of O has only reflection. The sign F(B) cannot occur as a helper of a compiler or as a sign manufactured by one, since that would require creating the small right field [B]. It is the final sign of the terminal word. These are precisely the request and ordinary rows of Supply §§2–4. In particular its bracket argument is the bracket of the actual requesting mixture.

## 3. No transient left side can counterfeit the tag

Let b=P(B,[w]), c=[w] and g=P(S,c). The new node b first appears beside the left child G · c. While b is the right child, the possible left trees of that application are exactly

    G · c,        g · g,        [g] (c · g) = P(g,P(w,g)).

The first two are enabled redexes, and the last is normal. Neither G nor g is the literal [[A]], and g is not [A]. None of these three states matches the required function P([A],[*]). The last one splits on b. Its two children have functions g and P(w,g), neither of the required form. Splitting the latter gives w on b and g on b. The g calls only return P(b,P(w,b)) and are trapped beside the failed w branch. In particular those normal results do not transfer b into a new application as its right child. While being computed, the g split produces S on b and c on b as normal child applications. Neither S nor c can be the tested function. The application of their returns is P(b,P(w,b)) with right child P(w,b), which cannot be b.

More generally follow any use of this particular b as a right child. Before its first use it was paired with the left child just enumerated. In an enabled split on b, the only new applications having this normal value as immediate right operand are the two child calls. The outer application has a right operand strictly larger than b, including after any changes. If a child call on b is normal, b stays under that application until the containing normal piece is passed to another split. In the present case b is sealed, w on b fails, and any returning sibling on b is blocked by that failure or used locally as in the preceding paragraph. For clarity, the following size argument avoids relying on blocking alone.

Below any enabled call on b, subsequent arguments along a continuing path either remain b by pair descents or strictly increase in size at an update of two returning children. In the latter case no fresh application can again have this same b as immediate right child. Old normal subterms of the two operands which already contain a match would have exhibited it earlier. A normal child application u · b cannot later become a match by changing u, since u is itself normal. If it is returned or copied, its left child stays unchanged until that application is destroyed. Thus for a **first** match on b after the initial three states it suffices to check exposed functions on b. The same argument applies to each independent birth of a value of the required right shape.

The requesting mixture has only the exposed choices of Supply. Their sealed joins and D and right wrappings do not have [A] as left field. A left wrapping P([v],x) with sealed x does not have a bracket on the right. The O-like choices, G, F, H and T have different fixed first fields or different arities. In T(z) the action L is a join of compiler sites or one such site. A site has outer E with right field S. A join of sites has sealed right field. Neither is A. The same distinction holds for the action of H. Ordinary positives use O, and the signed helpers under a field add no candidate. The only exposed pair P([A],[t]) is therefore a marked sign Vₐ(t). This proves necessity for unrestricted holes.

For sufficiency the G calculation and descents through the requesting w give exactly Vₐ(t) on b. Both operands are normal and the function is a pair. All enabled innermost redexes at distinct positions are disjoint because their proper subterms are normal. Their contractions commute and leave each other enabled. Induction on a finite route to this call therefore forces its encounter in every fair reduction. Parallel ticks are fair and serialize into individual disjoint steps. This proves the lemma.
