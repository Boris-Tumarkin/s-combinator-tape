"""Control experiment for Section 11.1 of the supplement: the observer of the paper over a rule
that only splits leaves.

Rule: any one leaf may be replaced by a node with two leaves.  Parallel tick: every leaf is split.
Claim under test (Proposition A): for a deterministic bottom-up tree automaton (Q, q0, d, F) and a tree t
  (1) some reduct of t is accepted   iff   Val(t) meets F, where Val(leaf) = R (all states that some
      tree has) and Val(l r) = d(Val(l), Val(r));
  (2) some parallel iterate of t is accepted   iff   one of the iterates 0 .. |Q|-1 is accepted.
Both sides are compared with brute force: an explicit search over single splits up to a leaf cap that
covers every minimal witness, and explicit parallel ticks well past |Q|.

usage: control_experiment.py [seed] [random 3-state automata]
"""
import sys
import random
from itertools import product

KIDS = [None]            # tree id -> (left id, right id); id 0 is the leaf
INDEX = {}
LEAVES = [1]
SPLITS = {}
TICK = {}


def node(l, r):
    key = (l, r)
    if key not in INDEX:
        INDEX[key] = len(KIDS)
        KIDS.append(key)
        LEAVES.append(LEAVES[l] + LEAVES[r])
    return INDEX[key]


def splits(t):
    """All trees obtained from t by splitting exactly one leaf."""
    if t not in SPLITS:
        if t == 0:
            SPLITS[t] = (node(0, 0),)
        else:
            l, r = KIDS[t]
            SPLITS[t] = tuple([node(x, r) for x in splits(l)] + [node(l, x) for x in splits(r)])
    return SPLITS[t]


def reducts(t, cap):
    """Every reduct of t with at most cap leaves, by explicit single splits."""
    seen, todo = {t}, [t]
    while todo:
        u = todo.pop()
        if LEAVES[u] < cap:
            for v in splits(u):
                if v not in seen:
                    seen.add(v)
                    todo.append(v)
    return seen


def tick(t):
    if t not in TICK:
        TICK[t] = node(0, 0) if t == 0 else node(tick(KIDS[t][0]), tick(KIDS[t][1]))
    return TICK[t]


def small_trees(n):
    """All trees with exactly n leaves."""
    if n == 1:
        return [0]
    return [node(l, r) for i in range(1, n) for l in small_trees(i) for r in small_trees(n - i)]


def states(q0, d):
    """State of every interned tree; children always have smaller ids."""
    st = [q0] * len(KIDS)
    for i in range(1, len(KIDS)):
        l, r = KIDS[i]
        st[i] = d[st[l]][st[r]]
    return st


def all_states(q0, d):
    R = {q0}
    while True:
        more = {d[p][q] for p in R for q in R} | R
        if more == R:
            return R
        R = more


def val(t, R, d):
    if t == 0:
        return R
    l, r = KIDS[t]
    return {d[p][q] for p in val(l, R, d) for q in val(r, R, d)}


def leaf_state_run(t, c, d):
    """State of t when every leaf is given state c."""
    if t == 0:
        return c
    l, r = KIDS[t]
    return d[leaf_state_run(l, c, d)][leaf_state_run(r, c, d)]


def decide_parallel(t, q0, d, F, nq):
    c = q0
    for _ in range(nq):
        if leaf_state_run(t, c, d) in F:
            return True
        c = d[c][c]
    return False


def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    samples = int(sys.argv[2]) if len(sys.argv) > 2 else 300
    rng = random.Random(seed)
    starts = [t for n in (1, 2, 3) for t in small_trees(n)]
    # a state of R has a witness with at most 2^(|Q|-1) leaves, so 3 leaves x 4 = 12 covers |Q| <= 3
    reach = {t: reducts(t, 12) for t in starts}
    par_starts = [t for n in (1, 2, 3, 4) for t in small_trees(n)]
    iterates = {}
    for t in par_starts:
        row, u = [], t
        for _ in range(9):
            row.append(u)
            u = tick(u)
        iterates[t] = row

    automata = []
    for q0, table, fbits in product(range(2), product(range(2), repeat=4), range(4)):
        automata.append((2, q0, [list(table[0:2]), list(table[2:4])], {q for q in range(2) if fbits >> q & 1}))
    for _ in range(samples):
        d = [[rng.randrange(3) for _ in range(3)] for _ in range(3)]
        automata.append((3, rng.randrange(3), d, {q for q in range(3) if rng.random() < 0.4}))

    checks = bad = positives = 0
    for nq, q0, d, F in automata:
        st = states(q0, d)
        R = all_states(q0, d)
        for t in starts:
            brute = any(st[u] in F for u in reach[t])
            fast = bool(val(t, R, d) & F)
            checks += 1
            positives += brute
            bad += brute != fast
        for t in par_starts:
            brute = any(st[u] in F for u in iterates[t])
            fast = decide_parallel(t, q0, d, F, nq)
            checks += 1
            positives += brute
            bad += brute != fast
    print('automata:', len(automata), ' trees interned:', len(KIDS))
    print('comparisons:', checks, ' accepted cases:', positives, ' mismatches:', bad)


if __name__ == '__main__':
    main()
