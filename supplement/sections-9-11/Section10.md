# 10. No finite marker

**Theorem 4.** Assume a total decision procedure for whether any given closed finite S term has a normal form. Given any closed finite S term t and any finite list of exact finite trees, it is decidable whether some parallel innermost iterate of t contains a listed tree as a subtree. The trees may themselves contain redexes. The same decision is possible if we ask for existence along any finite sequence of single innermost steps.

Consequently an exact halt marker cannot work, even if it is selected computably from the machine and input. This also covers finite sets of exact trees of bounded depth. A pattern with holes that can absorb arbitrarily large subtrees is a different problem. It is not covered by the size argument.

## 10.1 Calls with small last arguments

Size counts S leaves. A value is normal. Write H(x)=S x, P(x,y)=S x y. A call f·z is application of two values. Only a pair function contracts. The rule is

    P(u,v)·z → (u·z) (v·z).

Each contraction changes size by |z|−1 ≥ 0. In a returning call the result strictly exceeds the size of z because even the original call has size |f|+|z|. The result is independent of interleaving. Indeed, distinct innermost redexes are disjoint and commute. If a finite return exists, induction on its length using the commuting square gives the same length and value for every maximal innermost evaluation. A finite return of an application requires both children to return.

**Lemma.** For each fixed positive integer m, only finitely many contractions with last argument smaller than m can occur in the entire innermost evaluation, counting the work of both children even when one never returns.

**Proof.** Within a call, the two spawned calls have the same argument z. If both return, the new call on their results has argument equal to the value of v·z, strictly larger than z. This describes every contraction because until both return the enclosing application cannot fire.

Thus if |z|≥m there are no small-argument contractions anywhere inside the call, by induction along finite call paths. For |z|<m use lexicographic induction on (m−|z|, |f|). A nonpair has no contraction. A pair contributes one. Both child functions are strictly smaller, so the two child contributions are finite. When the final call exists its first induction coordinate strictly decreases or the large-argument case applies. This proves finiteness without assuming either child returns. For an arbitrary initial application, apply structural induction to the original two children, then the call lemma to their values if both return. ∎

**Birth of an occurrence.** At a contraction on z the only locally new subtrees have roots at u z, v z and their application. All have more than |z| leaves. Every changed ancestor also contains that contractum. A copied or moved subtree inside u, v or z was already present. For a parallel tick the same analysis applies at disjoint positions. Hence the first appearance of any tree of size at most m after time zero requires a contraction with |z|<m.

Finiteness alone would not give an algorithm. The crucial extra step is detecting when the last relevant contraction is past.

## 10.2 A computable stopping test

Use the decidability of normalization for closed S terms, specifically [Waldmann's result as stated in Theorem 9 and Figure 11 of Dance of the Starlings](https://www.cs.ru.nl/~henk/BEKW.pdf). The needed predicate is finite innermost return. Equivalently, give each term its partial innermost value. Application is strict in both children. The partial values of S a b c and (a c)(b c) agree for arbitrary operands, since a failing operand occurs on both sides and, on success, substitution of the three returned values gives one innermost root step. Equality extends through contexts. Thus an arbitrary finite reduction to a normal form also implies an innermost return.

Mark a current application l r if all three conditions hold.

* It is nonnormal.
* Its right child has fewer than m leaves.
* Both l and r have a normal form.

Compute marks anew on each parallel snapshot. Scan for a listed tree first, including time zero. If none is found and there are no marks, answer no. Otherwise take one parallel tick and repeat.

**Safety.** Every enabled small-argument redex is marked. At a surviving application address with no step at or above it, a false condition cannot turn true. A normal application stays normal, right-child size cannot decrease, and return of either child is invariant under reductions in that child. An unmarked tree therefore fires only large-argument redexes. The three new applications have right children z, z and v z, each of size at least m. Moved and copied interiors were already unmarked. The new tree remains unmarked. The birth argument excludes all future first hits.

**Termination.** By the lemma, after some finite tick no small-argument redex ever fires again. From that time no fresh mark can be born at a new application. The operands moved or copied by an innermost contraction are normal and contain no marks. Each remaining marked application has two returning children. In finitely many parallel ticks both become normal, since the application and its ancestors cannot contract while a child is nonnormal. Once both are normal the application is either normal, or an enabled redex which fires at the next tick. Its mark is gone in either case, possibly earlier if the size test already failed. Only finitely many marks remained. This proves that the stopping test terminates. Take m to be the maximum target size, treating the empty list separately.

## 10.3 Single-step innermost schedules

A nonnormal target may depend on an interleaving. The parallel scan alone need not detect it. Here is a separate decision procedure.

For an initial application l r, recursively inspect its two children. Any child occurrence can be seen by reducing only within that child. Check also whether the entire application can equal a target. This last query is finite graph search on all terms of size at most m, by size monotonicity, with an immediate negative answer if the starting size is greater than m. If the children do not both return, these checks exhaust all possibilities. Otherwise compute their values f,z. Inspect the call f·z including its original state.

For a call inspect occurrences inside its two normal operands directly and perform the same bounded whole-term test. For a nonpair function there is no further work. When |z|≥m there is no possible new occurrence by the birth argument and monotonicity along call paths. Otherwise for f=P(u,v) inspect u·z and v·z recursively. If they both return, compute their values a,b and inspect a·b. The outer application before both children have returned is already covered by the bounded whole-term test on f·z. This exhausts all positions. Termination follows from the same lexicographic induction as the lemma. The only unbounded simulations in this algorithm are started after a positive normalization decision.

## 10.4 Consequences for gating

Suppose a total computable encoder and a finite ground marker list detected halting for a universal machine. Compute the encoding and list, then run Section 10.2. This would decide the halting problem. Thus a version of Theorem 3 using a finite ground marker list is impossible, independently of the choice of tags, gates, masks, comparator or machine simulation. More generally the same proof covers holes with a specified computable bound on the size of every substitution by finite expansion.

The more local concern in the brief is also correct. Take Q to mean values containing a pair, call a pair sealed if its first child is in Q or its second is sealed, and define good values to be S, single brackets and P(S,g) for good g. On a sealed input every good function returns and every other function fails. See Lemma 1 and Section 9.1. Therefore for any fixed function f, the return bit of f·I is independent of which sealed tag I was supplied. This blocks the suggested direct return gate on those tags. It does not forbid discrimination by internal branches, changing the representation or a nonlocal test.

## 10.5 Executable checks

markers.py implements the parallel stopping algorithm. It derives the application table from the constructor cases of the published automaton by closing under the S equation. In preparing this note the resulting 38 by 38 finite-state subtable was compared entry by entry with Figure 11, with the additional absorbing state denoted 38. The code checks the S equation on all 59,319 triples. This identity check alone would not prove that all accepting states normalize. That assertion depends on the cited normalization theorem.

For m=7, all 23,714 closed binary S trees through 11 leaves reached the stopping condition by tick 57, including 8,629 nonterminating terms. Eight extra ticks per seed produced no new subtree of size at most seven. These are finite regression checks. Section 10.2 is the proof for arbitrary sizes.

**Scope.** In the language of the challenge, this is a way of stopping the search for particular bounded-size features. It does not jump ahead to the configuration at an arbitrary time. It neither bounds the number of forms of the whole evolution nor shows that modulations die out. In Section 9 unbounded structures still carry a computation visible to the decoder. This negative result concerns a restricted detector class under innermost evaluation. It gives no negative conclusion about universality under the stated detection-and-output criterion, and no result for unrestricted holes or unrestricted rewriting.
