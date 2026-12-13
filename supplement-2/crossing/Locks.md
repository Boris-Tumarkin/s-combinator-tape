# Three finite locks and the readings through a token

Write P and N for a positive and a negative sign, printed as + and − in the check. A step of a reading consumes opposite signs on the two paths, or a single P on either path. A cut specifies the number of signs already read on each path. A bar interchanges P and N letter by letter.

This note gives the lock construction, the finite certificate, the slot test and the precise boundary at the end of a token. No assumption about which path first arrives at a lock is needed.

## 1. The words

Use the following rule with seeds 1, 2 and 3 for J, H and Z respectively.

1. Set x to the seed and begin the word with PN.
2. Repeat 2,998 times. Replace x by (1,664,525x + 1,013,904,223) modulo 2³². Append PN if x ≥ 2³¹ and NP otherwise.
3. Append NP.

Every word in J, H, Z and their complements has length 6,000 and weight zero when P weighs 1 and N weighs −1. Its prefix weights are between −1 and 1 since each two-letter piece has weight zero. Every contiguous fragment therefore has absolute weight at most two. A constant run has length at most two. J, H and Z begin and end in P, and their complements begin and end in N.

**Finite certificate.** The 128-letter substrings at all offsets 0 through 5,872 in these six words are pairwise distinct. None has period two, including the constant case. The following exhaustive finite calculation proves the assertion. It is implemented in [locks.py](locks.py).

    seen = empty set
    for w in (J, H, Z, bar(J), bar(H), bar(Z)):
        for i from 0 through 5872 inclusive:
            u = the 128 letters of w starting at i
            check u[0:126] differs from u[2:128]
            check u is absent from seen
            add u to seen
    check the size of seen is 35238

The check uses the complete strings for equality. The end indices in the two slices are exclusive. In particular 128 consecutive opposite pairs wholly within two locks force the locks to be complements and the offsets to agree. Indeed complementing the second substring gives two equal substrings from the list.

## 2. Entering the locks

For a fixed m≥1, the two bodies are

    A     J       s₁ H       … sₘ H
    B     bar(J)  t₁ bar(H)  … tₘ bar(H).

Each slot sᵢ or tᵢ is a single sign. The two preludes immediately before these bodies are

    A     P^L N P      with an optional additional P called the mark
    B     N^L P N.

There are two other cases. An intermediate lock Z can replace the A body, with the ordinary unmarked A prelude. Similarly bar(Z) can replace the B body. A terminal dummy has precisely one last N after the B prelude and no lock. Here L≥1. At this position an endpoint of the A reading is allowed only by consuming the mark. The B reading can end only by consuming that terminal N. Such an endpoint must be the last joint pair with the endpoint on the other path. An ordinary reading through the bodies or intermediate locks has no other stopping position in these signs.

Suppose the two paths start simultaneously at the beginning of these preludes and can continue through the bodies or to the prescribed endpoints. Each of the first L minuses of B requires a positive from the initial A run. Deleting even one of those A positives would leave two minuses facing each other before the B run ended. Thus these runs pair exactly.

On any interval of cuts, the number of single deletions equals the sum of the weights of the two consumed fragments. The absolute difference of advances on that interval is at most this number. These identities follow by summing the contribution of each step.

From the cut after the initial runs, stop when the first of the two first locks finishes. Each consumed path fragment consists of at most three exceptional prelude signs and a lock prefix. At every intermediate cut the sum of the two weights is at most 3+3+2+2=10. Thus at most ten singles have occurred. This bound also works if one side has only the short ending. In that case a whole lock on the other side is impossible because the advances would differ by more than ten. Hence either both first locks are traversed or the mark and terminal dummy end together. The latter choice is possible by matching NP followed by the mark against PN followed by the terminal N.

For the side completing a first lock consider its letters with zero-based indices 300 through 5,699. Throughout this interval the other side is inside its first lock. Indeed the advances from the cut differ by at most ten and the numbers of exceptional signs differ by at most three. Even omitting ten singles on the completing side, at least 5,390 of these letters have partners. Singles on either side divide these pairs into at most eleven consecutive stretches, so some stretch has at least 128 pairs. Section 1 gives a cut in the interiors of the two locks at equal offsets. The cut can be taken with at least 128 letters on either side of it inside each lock. In particular the only possible lock combinations are J opposite bar(J) and Z opposite bar(Z). A real first lock against an intermediate lock is impossible in either direction.

## 3. The slots

Start from one such interior cut. Until the next lock first finishes, each path has at most one old lock suffix, one slot and one new lock prefix. Each fragment weighs at most 2+1+2=5. Thus at every cut before the first completion there are again at most ten singles in total. The old suffix lengths coincide, and the slots have equal length. The central interval argument of §2 gives another equal-offset interior cut in the new locks.

Between these two equal-offset cuts the old suffixes cancel in weight, as do the new prefixes. The combined weight is exactly the sum of the two slot weights. This cannot be negative. In particular two N slots are impossible. Iterate for all slots, including the last, obtaining an equal-offset cut in the last H and bar(H).

Conversely if no two corresponding slots are N, pair the complementary locks in order. At an opposite pair of slots pair them, and at two P slots delete both singly. The two-letter prelude endings NP and PN pair as written, with the extra mark deleted if that body is being read through. This proves precisely the required slot test.

## 4. Leaving the last or intermediate locks

Suppose the signs immediately after the last H and bar(H) are respectively

    A     N^r
    B     P^r N^q  …

where r≥3 and q≥3. Only these lower bounds are needed. In particular one may use either a full terminal negative run on the B side or the initial negative run of an extra-cell extension. Both readers must pass this boundary to continue toward any later endpoints.

The same claim applies to the intermediate locks with roles exchanged, namely N^r following bar(Z) and P^r N^q following Z.

**Boundary lemma.** The two length-r runs must be paired in full. In particular there is a simultaneous cut just after both runs.

Start at the equal-offset cut in the final locks given by §3, or in the intermediate locks given by §2. The remaining lock suffixes have equal lengths and combined weight zero. If one lock ends first and a nonempty suffix u of the other lock is still unread, the number of singles up to this cut is precisely −weight(u). It is at least |u| by the difference of advances. Thus every letter of u is N, and |u|≤2 by §1.

If the lock preceding N^r ended first, the next two signs would both be N. If the lock preceding P^r ended first, the opposite path still has |u| minuses followed immediately by r further minuses. Only r positives are available before the next minus. Again continuation is impossible. Consequently the two locks end together. The r consecutive negatives must now be paid by all r positives, since the next sign after those positives is N. This proves the lemma. In fact the argument uses only q≥1.

In particular, an N^r P^c N^L P N bar(Z) passage opposite P^r N^c P^L N P Z can be continued only by matching all r signs and then all c signs. The latter step is forced because P^c is followed by N. The preludes then align, the intermediate locks align and their outgoing runs align. The same calculation holds if the N^c run is split across a boundary into N^a and N^k with a+k=c, provided that continuation has been chosen. Ruling out different continuations at a boundary is a separate entry test.

## 5. Reproduction

Run the following from the directory containing this note.

    python -B locks.py

The three ASCII words on the alphabet + and - have the following SHA-256 values, useful for comparing implementations.

    J  a24211d6d397f8cd44baa6623416f701aefef3de9f7a385e65ad6456197eaffe
    H  83f9c4cefc57b22a7fed301b38a98a04467ef7ef3ca30c88be59e6df5629cd4c
    Z  2aa4ca8934b9ab65ad2e0acc4214835d2591ece39b95a63ad8ca7f4f4a14d1b2

The certificate checks 35,238 distinct factors. A separate check explores 349,313 states in twenty-two finite reading calculations. It uses the three allowed one-step moves without imposing a bound on the lag of the readings. It checks both first-lock preludes with all four combinations of first and intermediate locks, all four slot pairs after both possible old lock types starting at every equal offset, and three outgoing run examples in each of the two orientations. The proofs in §§2–4 give the general results independently of these extra examples.
