# One actual transition to halt

Start a two-stack machine in a nonhalting state q with both stacks empty. Its alphabet is {1}. On stack 1, an empty top gives (halt, empty replacement) and a top 1 gives (halt, 1). The halt state is absorbing. This example follows the empty branch. It checks a change of finite control while both stacks stay empty.

The signed program has 23 distinct ordinary sites. The S witness writes 63 ordinary packets, then invokes the launch. The resulting reading visits nine physical rows of widths 12 through 20. The seed has **135,817 sign instructions** and **2,595,832 S leaves** in its unshared expansion. It has one initial redex. The witness reaches **an enabled D after 10,444,652 individual innermost S contractions**, including the first 5,796,045 steps to the prepared launch.

## Reproduce

Use Python 3.10 or later, with assertions enabled, from this directory. The only dependency outside the directory is [crossing/signs.py](../crossing/signs.py). All other imports are local files or Python standard library modules.

```sh
python -B verify.py
python -B example.py
python -B guide.py
python -B run.py
```

[verify.py](verify.py) replays [schedule.b64](schedule.b64) against the literal prefix expression produced by `signs.seed`. It independently represents S terms, checks innermostness at every contraction and checks the exact two-hole pattern from `signs.detector(10)`. The verifier does not import the route finder. [example.py](example.py) checks the layout and slot relation. [guide.py](guide.py) checks 215,009 reading moves on one 214,320-sign prepared word. [run.py](run.py) finds the S route from that reading. Add `--save` to regenerate the compressed certificate.

## Which step is tested

[Theorem §2](../crossing/Theorem.md) uses four initial holds, followed by one machine step per four temporal steps. Write each pair below as (old control, predicted control).

| Row | Header controls | Effect |
|---|---|---|
| 0–3 | (q, q) | Initial holds |
| 4 | (q, halt) | Execute the empty-top branch |
| 5–7 | (halt, halt) | Holds |
| 8 | (halt, halt) | Report the stop with tower index 10 |

The code computes these rows from the transition function, then checks the table. The control change affects the sign words as well. Only row 8 bears the mark. The row 4 prediction must pass the next header test before the terminal opening.

Each token carries 16 slots. As usual, two negatives at the same slot forbid a comparison.

1. One slot records the final A header exception.
2. Six slots encode adjacency of the temporal indices. Each row has a distinct two-element edge of the bipartite graph K₃,₃. A is negative at its edge. B is negative outside the union of the edges of its temporal neighbors. The two neighboring edges share an endpoint, so that union contains no third edge.
3. Five slots test position classes, splitting the A penultimate position by the color of the previous row. That penultimate cell can face the previous last B or the next ordinary cell B. These two rows have different colors.
4. Four slots compare the actual controls, indexed by a color and a control. Every B header in this example is a hold. It is negative at its own color and control. An A header forbids the wrong control for the earlier color using its old control, and for the later color using its prediction.

The checker compares the resulting relation against the expected one for all 72 × 72 opposite-role token pairs. It also checks all eight assignments of old, predicted and B control for each adjacent pair of headers. In particular changing the prediction on row 4 to q with row 5 held fixed gives a forbidden double negative in the last four slots.

## Restrictions and bounds

The construction specializes the palette to this nine-row execution, including its width, empty columns and known row indices. This finite alphabet omits the general horizontal control guesses. It tests a true nonhalting-to-halting transition and an actual S witness. It makes no claim about the full compiler on other inputs, stack changes or arbitrary branches from malformed packet choices.

The locks J, H, Z have lengths 8, 6, 8. Each consists of balanced sign pairs, begins and ends positive, and has constant runs of length at most two. The 128-factor proof is replaced by a complete finite check. For both prelude endings against all J/Z combinations, and for all four slot pairs from every equal offset of J or H, the checker explores all legal one-step moves. It rejects any branch finishing a new lock before an allowed equal-offset cut with at least two signs remaining on both sides. No lag bound is assumed. All 16 local cases pass.

The replay uses b = 120, q = 20, m₀ = 107, k = 130, L = 129, r = 128, d = 125, a = 260 and c = 390. The last B needs at most 4 + 16·3 + 8 = 60 negatives. The extension budget is 2q + 3 + 4 + 60 = 107. The instance drops the conservative k ≥ 100(b+100) bound. It keeps k ≥ b+10, k ≥ 7, 3 ≤ r < L < k, k+2 < a, c−a = k, k−(L−1) = 2, q < d−1, k−q < d−1 and m₀+1 < d−1 < d+1 < L−1. [example.py](example.py) also checks the initial and final runs, launch budget, uninterrupted grants and at most four positives before the third negative in each post-grant remainder, or before its end for the dummy.

## Schedule semantics

Each byte of the decompressed Base64/zlib schedule describes one contraction. Byte 0 or 1 contracts the focus and descends left or right. Byte 2 contracts the focus without descending. Byte 3 contracts the left child while retaining the focus. Descents retain no physical copy of discarded siblings because all later steps are inside the selected subtree. The unchanged siblings can be restored to embed every step into the full reduction tree.

The ASCII seed SHA-256 is `3c12d2bf4e328ba4a09e6961d260c279ff5d5eeee035254f739109f32c83aed0`. The raw schedule SHA-256 is `592327b94b177a22fc0c923438184ab27132d471eea49f118768fd8dbb6205f2`.
