# Gate search and the leftmost strategy

**D is partial.** There is a new obstruction to gates based on waiting for an expression to return. G1–G3 and decidability for arbitrary patterns with unrestricted holes remain open. The path formula still checks the bit and pointer.

## A restricted impossibility theorem

Use the finite normalization algebra of [Waldmann as tabulated in Theorem 9 and Figure 11 of Dance of the Starlings](https://www.cs.ru.nl/~henk/BEKW.pdf), with the numbering of markers.py and failure state ∞=38. This result uses the **specific finite algebra**, a stronger premise than the decidability assumption in Section 10. The equivalence between normalization and finite innermost return is explained in Section 10.2.

Call a value a carrier here if it contains a complete Section 9 cell Mⱼ(A,X) as a subtree. A test context T is any finite S expression with zero or more occurrences of a hole. Its Boolean answer on z is whether T[z] returns. All occurrences receive the **same** z. It may contain arbitrary constants, including another complete environment. The context may depend on the proposed bit. A gate based on firing a normal pair C in C (T[z]) has precisely this enabling test, even when the call of C itself subsequently diverges.

**Proposition.** No family of such tests, one per expected symbol, can implement exact comparison with two or more different stored codes represented by single carriers. The same holds with stored and proposed codes interchanged. For a bare Section 9 cell every test has a constant answer independent even of the action and tail.

**Proof.** Write d for the published application table, H(x)=d(0,x), P(x,y)=d(H(x),y). Compute possible states for a pair action by P(x,y) on all finite states. With g=P(1,1) the tag calculation starts at P(action,g), then iterates P(0,−) zero through eleven times. All resulting tag states belong to {29,30}. For either i in this set and every finite x,

    P(H(i),H(x)) = 30.

This proves the bare-cell assertion by compositionality. For wrapped carriers a stronger fact is useful. The five-element ordered subset

    ∞ < 30 < 29 < 25 < 6

is closed and monotone under multiplication on either side by **any** state. Here the order compares return behavior only. For full reproducibility this is the finite verification with L the displayed list, taking indices from zero.

    for a in 0..38:
        for f in [x ↦ d(a,x), x ↦ d(x,a)]:
            require every f(L[i]) in L
            for i in 0..3:
                require index(f(L[i])) ≤ index(f(L[i+1]))

The 78 lists pass in gates.py. The closure starting at 30 adds exactly 6,25,29 and ∞. Since an occurrence of a cell reaches the root by successive left and right applications, every carrier has a state in this chain. Replacing one occurrence of a hole by an input higher in the order cannot lower the root state, by composing the monotone maps on the path. Replace multiple occurrences one at a time. If there are no occurrences the answer is constant. The nonfailure predicate is upward closed on this chain.

Now order any two code states from lower to higher, breaking a tie arbitrarily. The test for the lower code must return there, hence returns on the higher code too. This contradicts exact comparison. The argument also covers any positive combination of such return bits. ∎

**Single application without the carrier hypothesis.** Even for arbitrary closed normal fᵢ,zⱼ, the matrix of return bits of fᵢ·zⱼ cannot contain the two-by-two identity. The 38 finite rows of the same table have just seven distinct sets of returning argument states, of sizes 0,1,2,21,23,29,38. Pairwise comparison shows that they are nested. Restricting columns or repeating a state preserves nesting. This excludes a single curried comparison at that interface. It does not place all 39 states in one contextual order.

## Which attempts this rules out

* Choosing S or G as a function on sealed Z does distinguish a bit. S·Z=[Z] returns. G·Z → D(Z)·D(Z) → [D(Z)] (Z·D(Z)) fails. This gives one polarity. A pair of complementary rails already provided separately is outside the single-carrier hypothesis. Packaging both behind one intact carrier and selecting a rail by return of a surrounding expression runs into the proposition.
* For B·z the two steps give D(z)·[z] and then [[z]] (z·[z]). The left operand is a single bracket, so this returns exactly when z·[z] returns. Nonsealed arguments can distinguish some cases, but the nested return domains rule out both polarities by a single application. In particular changing just the two argument shapes cannot give the equality matrix.
* The countdown comparator can expose one internal call before another. The state of a whole expression predicts only whether it returns, not which internal call runs. No argument above rules out that approach. The difficulty is to supply the old data link and the fresh continuation to the selected internal branch while preserving the stack equations. In Section 9 the old fork is already nonreturning on both sides and the fresh arm still runs on a mismatch. The worked crossing and local_checks.py demonstrate the leakage.

The proposition makes no claim about testing an internal event of a divergent evaluation, multiple independently encoded rails, a nonmonotone external observer, or reaching a bounded pattern with arbitrary holes. It cannot establish optimality of the path detector.

## E. Optional questions

**Size remains open.** A shared representation already reuses the same continuation for the pointer variants. In the fully expanded syntax, even one legal chain of m successive bit operations contributes at least three copies of its chosen next action at each level, because a is enumerated independently. Thus its menu has at least 3^m leaves. The five-state, three-symbol increment machine uses k=3 and h=2. A right step alone has 15 crossings and 3^15=14,348,907 exceeds one million before including the input. The threshold requires a different compiler or sharing convention. No million-leaf claim is made.

**Leftmost outermost, guarded tests only.** Under the usual leftmost outermost strategy on Section 9, P₀·X first becomes (G·X) r with r=A₀·X. The next two steps are on the left, giving (D(X)·D(X)) r and then ([D(X)] (X·D(X))) r. The root is now a redex and is contracted immediately. Until then r was an unopened redex with a dash and could not begin the menu. From that split on, Lemma 5 keeps both children right-failing since r fails. The required left IR at the input fork is impossible forever. The same calculation applies to Section 7's H⁺ with r the old menu call for a nonhalting initial control. The initial halt case there is exceptional because it accepts at the first fork. This proves failure of these guarded detectors along this particular strategy. The plain detector lacks that guard and its innermost proof does not extend to this strategy.
