# A small complete reduction to the two-hole detector

The small seed has **54,664 sign instructions** and **1,036,265 S leaves**. It reaches the literal detector D in **3,256,650 individual innermost S contractions**. A second seed for an identity loop has an all-depth exclusion proof for D. Both seeds start with a unique enabled redex.

This is a specialization to two absorbing machines on empty stacks. It tests the whole path from S to S, including 27 ordinary writes and the final marked opening. It does not test the unrestricted machine compiler or replace the universal proof.

## Reproduce

From this directory, use Python 3.10 or later with assertions enabled. No external packages are needed. The only source dependency outside this directory is [crossing/signs.py](../crossing/signs.py).

```sh
python -B verify.py
python -B loop.py
python -B example.py
python -B guide.py
python -B run.py
```

* [verify.py](verify.py) checks the included [schedule](schedule.b64) directly. It parses the ordinary prefix expansion of the seed, applies only literal S contractions, and matches the prefix pattern from `signs.detector`. It imports neither the route finder nor its term representation. It checks the same schedule on both machines.
* [loop.py](loop.py) checks the finite premises of the no-D argument below.
* [example.py](example.py) checks the short locks, complete slot table, word conditions and sizes. [guide.py](guide.py) executes the two synchronized readings on a single physical word at both scales.
* [run.py](run.py) finds the small schedule anew by selecting actual subterms in a pure-S reducer. It checks its own seed against the prefix generator by SHA-256. Run `python -B run.py --save` to regenerate the schedule.

The small halting seed has SHA-256 `ae031fa031093526b9a6e43dc6519db10b57eae6f32667f6ab7c085eddf37636` over its ASCII prefix expression. The raw schedule hash is `820c2a8458ffb50042b86d08caed9c5156adaa9816a3da69eff18d3a7b14e214`.

## Machines and scope of the specialization

The first input starts at an absorbing stop. The second starts in a nonhalting state that reads stack 1 and retains its state and stacks. Its empty branch replaces the empty top by the empty word. Its nonempty branches copy the symbol. Both stacks start empty, so the only reachable column, including its prediction, is a pair of zeroes.

Use the four initial holds of [Theorem §2](../crossing/Theorem.md). Rows 0 through 4 have widths 12, 13, 14, 15, 16 and kinds initial, second, interior, penultimate, final. Row 4 reports the first event, using tower index 10 for stop and 11 for the identity event. This is a fixed observation horizon for these two machines. The first event determines whether either machine ever stops.

The palette contains only the packets needed for these five rows. Its 11 different words can still be selected repeatedly and in arbitrary order by the S supply. The intended sequence uses 27 ordinary packets, plus the fixed launch and terminal. Within this restricted alphabet all cells and their predictions are constant, and row kinds already encode the temporal indices. The specialized slot relation checks adjacent row indices and the allowed pairs of position classes in [Rails §3](../arithmetic/Rails.md). The program checks all 35 × 35 opposite-role pairs from the five rows. It uses the designated first slot and seven more sign slots. It omits general control-state guesses and the optional header-weight slots. No claim about arbitrary malformed histories is needed for either result here. The positive case supplies a literal witness and the negative case uses a syntactic invariant.

## Parameters and inequalities

| Quantity | Replayed instance | Larger sign test |
|---|---:|---:|
| Body length b | 64 | 64 |
| q, m₀ | 20, 82 | 20, 82 |
| k | 90 | 16,400 |
| L, r, d | 89, 88, 85 | 16,399, 16,398, 16,395 |
| a, c | 180, 270 | 32,800, 49,200 |
| Signs in distinct seed words, including launch padding | 43,062 | 7,170,532 |
| Total sign instructions, including compiler padding and reserve | 54,664 | 9,123,024 |
| S leaves in unshared stop seed | 1,036,265 | 173,074,145 |
| Signs on one prepared history | 74,102 | 12,420,772 |
| Reading moves through the final pair | 74,146 | 12,420,816 |

The seed instruction count adds the terminal word, padded ordinary writers, launch and the reserve's `2d+3` entries, including its one menu reference. A prepared history can exceed that count since the same site can be invoked repeatedly. The larger settings keep **k = 100(b+100)** from Rails §4. I checked the larger instance through the sign reading and counted its S tree by the exact grammar. The literal S replay uses the smaller k, which drops that generous sufficient bound. Neither size uses the 6,000-letter locks or their 128-factor inequality.

Both settings retain these bounds and word tests.

* `k ≥ 7`, `L = k−1`, `r = k−2`, `d = k−5`, `a = 2k`, `c = 3k`, `c−a = k`, `k−(L−1) = 2`.
* `3 ≤ r < L < k`, `k+2 < a`, `q < d−1`, `k−q < d−1`, `m₀+1 < d−1 < d+1 < L−1`, `m₀+1 < a`, `k ≥ max(b,8)+10`.
* The last B body has at most `4 + 8·3 + 7 = 35` negatives. The extension needs at most `2q + 3 + 4 + 35 = 82` payments, using 4 for the number of negatives of Z. Thus `m₀` suffices even at the maximum.
* Every data word begins with at least k negatives. Ordinary and unpadded launch words end in at least a negatives. The terminal ends in a negative. The launch has strictly more negatives than its positive padding. Every positive run of length at least a outside padding, counting marks as positives, is exactly c and is preceded by at least r negatives and followed by L negatives. The remaining nonterminal suffix contains the entire final negative run. At most 4 positives occur before the third negative of the post-grant remainder, or before its end in the dummy case. Here `4 < L`.

## What replaces the long-lock argument

Use J = `+--++--+`, H = `+--+-+`, Z = `+--+-+-+`. All three begin and end with P, are balanced in each successive pair and have prefix weights in [−1, 1]. This gives the same fragment weight bound 2 and constant-run bound 2. J and Z each have four negatives, more than the three exceptional prelude signs and more than the two residual positives in the entry test.

The long substring pigeonhole proof in [Locks §§2–3](../crossing/Locks.md) does not apply. Instead `certificate()` explores the complete local reading graph up to the first aligned cut or first new lock end. At a pair of positions it tries every legal deletion of one positive and every possible opposite-sign pair. Every edge advances at least one position. No bound is placed on lag.

* For entry it tests both A prelude endings NP and NPP, B ending PN, and all four choices J/Z against their complements.
* For the slot step it starts at every equal offset of J or H and its complement, includes all four pairs of slot signs and appends H and its complement.
* A successful branch is stopped early only at equal new offsets with at least two signs on either side, and only for matching lock types or a slot pair other than NN. Any branch reaching either new lock end before that cut would fail the test. All 16 checks pass, visiting 364 states in total. Conversely equal types and allowed slots can always pair through, deleting the extra mark or two positive slots as necessary.

This finite argument gives precisely the cut needed to start the next slot check or the outgoing-run argument of Locks §4. The shorter H never serves as a first lock.

## Literal witness and negative control

The schedule is Base64 of a zlib stream. Every decompressed byte specifies **one** contraction. A byte 0 or 1 contracts the focus and descends to the corresponding child. Byte 2 contracts the focus and stays there. Byte 3 contracts the left child while retaining the current focus. The verifier checks that both operands of each chosen S call are normal. It may discard siblings on descent because no later step leaves the selected subtree. Reattaching all discarded siblings to their saved positions embeds every verified local step at an actual position of the full tree.

The first 1,727,145 steps reach the prepared launch. The full 3,256,650 steps end at the enabled application with the two independent holes. On the loop seed the same route instead reaches the detector of index 11.

For the loop seed write the root as G · X. Both operands are normal. The checker traverses all 1,036,266 S leaves with multiplicity and checks that no subtree is [A], where A uses index 10. It also checks that A has 28 leaves and X has 1,036,261.

**Invariant.** Every application occurrence is either a subtree of an initial normal operand or has a right child containing at least as many leaves as X. Initially only the root needs the second clause. A contracted redex cannot belong to the first clause because the initial operands are normal. Thus its argument z has at least the size of X. The three new applications in `(x z) (y z)` have right children z, z and y z. The retained or copied subtrees satisfy the invariant by induction. Ancestors cannot shrink, since an S contraction removes one S leaf and adds a copy of z. Consequently no new [A] is possible, and D, which contains [A], cannot occur on any branch at any depth. This covers infinite schedules via their finite prefixes. The argument avoids a depth cutoff or a claim that the raw reduction tree is finite.
