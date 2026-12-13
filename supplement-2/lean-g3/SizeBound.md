# Input size and detector cost

[SizeBound.lean](G3/SizeBound.lean) works with the actual closed term `G3.Encoding.seed M x` and ordinary unshared binary trees. All named results below are in `G3.SizeBound`.

## Encoding

For a fixed machine M, let n count the symbols in the two input stacks, including neither the finite control nor any subsequently generated history. The theorems `seed_linear` and `seed_nodes` give

    leaves(seed M x)    ≤ intercept M + n · slope M
    nodes(seed M x) + 1 ≤ 2 · (intercept M + n · slope M).

Here `nodes` counts every S and every binary application. These are exactly the characters of a prefix encoding with one symbol for S and one for application.

The coefficients are executable finite expressions. They may be very large.

* `fixed M` counts the entire seed with only the launch list replaced by the empty list. This includes the variable packet palette, the terminal and the reserve.
* `weight w` sums the leaf counts of the instructions for w, with six additional S leaves per Push. A plain positive therefore costs 23. The cost `charged w` adds 23 for every negative, accounting for its corresponding launch-padding positive.
* `seed_exact` gives an equality. The leaf count is `fixed M` plus `charged` of the first launch part and `weight` of the second. In particular, the menu includes the launch once.
* `slope M` is the maximum charged cost of a packet with its leading negatives over the complete finite packet table, including entries the actual machine may never use. Each opening position emits at most one such packet. The launch width is at most n + 13.
* `intercept M` includes the fixed seed, the charged cost of the initial negative run, maximum costs for the closing pair and second header, and 13 times the slope. Each maximum uses a finite enumeration with a proof of coverage.

## Literal scans

`scan i t` returns a Boolean and a count. It compares the constructor at each visited position of each concrete tag, charges all 13 outer pattern constructors even for an early mismatch, and charges one case distinction per tree node. It traverses the whole tree even after a match. Neither hole is compared to anything.

`scan_eq` proves that this Boolean equals `G3.detects i t`. The comparison bound in `scan_linear` is `(2*i + 102) * t.size`. Thus `detect_halt` gives both exact agreement with the literal occurrence predicate `G3.Raw 10 t` and a bound of 122 times the number of tree nodes.

The counts cover output size and the specified comparison model. They do not bound the encoder's running time, the number of S contractions, or the size of intermediate reducts. For the separate construction-time argument see [Encoder](Encoder.md).

## Recheck

From the Lean project root after building the imported modules, run

```sh
lake env lean G3/SizeBound.lean
```

The axiom reports for `seed_linear`, `seed_nodes` and `detect_halt` contain only `propext` and `Quot.sound`.

## Decoder work on arbitrary trees

[DecoderBound.lean](G3/DecoderBound.lean) considers exactly

```lean
Payload.report m n d (extract m n (WithTail.walk u))
```

Here d is the initial width. No well-formedness, reachability, successful lookup or other condition on u is required. For N S leaves in u, `G3.DecoderBound.decoder_linear` gives

    work m n d F u ≤ (31 + 5F) · N
    output symbols ≤ 4N.

The output count is the combined length of all four stacks in the two reported configurations. It is zero on failure. F is any extra fixed charge per table operation. For fixed alphabet bounds m and n one can, for example, charge the fixed work of preparing the key table at each call, or use an already prepared table.

The count is a structural budget, with no wall-clock or integer bit-cost interpretation. `work` charges the following quantities.

* The actual `WithTail.visit` count, plus one unit per emitted bit. Each visit descends to at most one child direction through a fixed pattern and an equality test against the constant G.
* A scan probe charges three control tests, every list cell traversed by the initial lock drop and slot sampler, the full length of the slot word submitted to `Payload.read`, and every cell of the stride drop if it continues. The empty probe costs one. The proof bounds the truncated field walk by the shorter of the stride and remaining input. Consequently even the final partial token on malformed input is covered.
* Retained slot bits and row tags. The report is charged in full even if its header fails. This includes the header word, one pass to count rows, four passes dispatching cells, the full slot lists for those lookups, four projections, four filters and the emitted stack symbols.
* The allowance F times an upper bound on the number of table calls. `lookup_bound` gives at most 5N calls, including the potential final probe and all four projections.

The functions defining these charges are mathematical counters. In particular, their use of list lengths does not add repeated length computations to the decoder. The result concerns decoding one selected subtree. It does not multiply the claim across all candidate subtrees of a tree.
