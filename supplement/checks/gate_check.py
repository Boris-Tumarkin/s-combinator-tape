"""Independent check of the local equality gate of ChatGPT's note "A two-way gate in pure S"
(supplement/equality-gate/Gates.md).

Written from the definitions in Section 2 of that note only; no code of the note is used.

The only rule is  S a b c -> (a c)(b c), applied at innermost redexes (all three
operands normal). Terms are hash-consed: a node is an integer, 0 is the leaf S and
1 is a marked leaf that reduces exactly like S and is used to build the packet, so
that every copy of the packet can be recognised.

Definitions under test (indices are syntax, nothing is added to S):
    G = <[S],[S]>   K = <[G],[G]>   O0 = <[K],S>   O1 = <G,G>
    W0(T) = <G,[T]>   W1(T) = [T]
    Y0(T) = D(<T,[W0(T)]>)   Y1(T) = J(T),  J(t) = <D([t]),<t,D([t])>>,  D(x) = <S,x>
with the packet T = <C,X>, C and X sealed.

Claims checked:
  mismatch (stored i != offered j): in EVERY innermost reduct of Oi.Wj(T) reached
      within the step bound, neither T nor C nor X is in function position of an
      application, the call T.Yj(T) is absent, and neither exit path "1rllrl" nor
      "rl" succeeds;
  match (i == j): every schedule is followed until the packet call T.Yj(T) first
      appears, then `extra` more steps; an exit path may succeed only at the packet
      call or at a reduct of its contractum (C.Y)(X.Y); and under parallel ticks the
      exit does succeed, stays, and lands at the packet call or at a later state of
      that contractum.

The search visits every distinct tree reachable by single innermost contractions
within the bound, that is, all schedules. A bound cannot prove "never"; the proof
in the note does that. This program checks the proof's claims on what it reaches.
A case fails if any exit could not be verified or if the node cap was reached.

Usage: gate_check.py [depth=60] [extra=6] [node cap per case=300000]
"""
import sys

sys.setrecursionlimit(100000)

LEFT = [None, None]      # node id -> left child (None for the two leaves)
RIGHT = [None, None]
ARGS = [0, 0]            # spine length
NORMAL = [True, True]
INTERN = {}
PLAIN, MARKED = 0, 1


def app(left, right):
    key = (left, right)
    node = INTERN.get(key)
    if node is None:
        node = len(LEFT)
        INTERN[key] = node
        LEFT.append(left)
        RIGHT.append(right)
        ARGS.append(ARGS[left] + 1)
        NORMAL.append(NORMAL[left] and NORMAL[right] and ARGS[left] + 1 <= 2)
    return node


def br(x, leaf=PLAIN):
    return app(leaf, x)


def pr(x, y, leaf=PLAIN):
    return app(app(leaf, x), y)


POSITIONS = {}


def innermost_positions(node):
    """Addresses (tuples of 0/1) of all innermost redexes below node."""
    if NORMAL[node]:
        return ()
    hit = POSITIONS.get(node)
    if hit is not None:
        return hit
    left, right = LEFT[node], RIGHT[node]
    if NORMAL[left] and NORMAL[right]:
        result = ((),)                  # not normal, both children normal: S a b c
    else:
        result = tuple((0,) + a for a in innermost_positions(left)) + \
                 tuple((1,) + a for a in innermost_positions(right))
    POSITIONS[node] = result
    return result


def contract_at(node, address):
    if not address:
        c = RIGHT[node]
        ab = LEFT[node]
        a, b = RIGHT[LEFT[ab]], RIGHT[ab]
        return app(app(a, c), app(b, c))
    if address[0] == 0:
        return app(contract_at(LEFT[node], address[1:]), RIGHT[node])
    return app(LEFT[node], contract_at(RIGHT[node], address[1:]))


def tick(node):
    """One parallel innermost tick."""
    if NORMAL[node]:
        return node
    left, right = LEFT[node], RIGHT[node]
    if NORMAL[left] and NORMAL[right]:
        return contract_at(node, ())
    return app(tick(left), tick(right))


def label(node):
    if LEFT[node] is None:
        return "-"
    left_active = not NORMAL[LEFT[node]]
    right_active = not NORMAL[RIGHT[node]]
    if left_active and right_active:
        return "F"
    if right_active:
        return "R"
    if left_active:
        return "L"
    return "-"


def follow(node, word):
    """Follow a path word (0, 1 at F; r at R; l at L). Returns the node or None."""
    for letter in word:
        lab = label(node)
        if letter in "01":
            if lab != "F":
                return None
            node = LEFT[node] if letter == "0" else RIGHT[node]
        elif letter == "r":
            if lab != "R":
                return None
            node = RIGHT[node]
        else:
            if lab != "L":
                return None
            node = LEFT[node]
    return node


class Finder:
    """Memoised tests on subtrees: is a watched value applied; is a target present."""

    def __init__(self, watched, target):
        self.watched = set(watched)
        self.target = target
        self.applied = {}
        self.present = {}

    def has_applied(self, node):
        if LEFT[node] is None:
            return False
        hit = self.applied.get(node)
        if hit is None:
            hit = (LEFT[node] in self.watched or self.has_applied(LEFT[node])
                   or self.has_applied(RIGHT[node]))
            self.applied[node] = hit
        return hit

    def has_target(self, node):
        if node == self.target:
            return True
        if LEFT[node] is None:
            return False
        hit = self.present.get(node)
        if hit is None:
            hit = self.has_target(LEFT[node]) or self.has_target(RIGHT[node])
            self.present[node] = hit
        return hit


def reducts(start, steps, cap):
    """All trees reachable from start in at most `steps` innermost contractions."""
    seen = {start}
    frontier = [start]
    for _ in range(steps):
        following = []
        for tree in frontier:
            for address in innermost_positions(tree):
                child = contract_at(tree, address)
                if child not in seen:
                    seen.add(child)
                    following.append(child)
        frontier = following
        if not frontier or len(seen) > cap:
            break
    return seen, len(seen) <= cap


def build(packet):
    S = PLAIN
    G = pr(br(S), br(S))
    K = pr(br(G), br(G))
    stored = (pr(br(K), S), pr(G, G))
    offer = (pr(G, br(packet)), br(packet))
    D = lambda x: pr(S, x)
    J = lambda x: pr(D(br(x)), pr(x, D(br(x))))
    link = (D(pr(packet, br(offer[0]))), J(packet))
    return stored, offer, link


EXITS = ("1rllrl", "rl")
TICKS = 40


def run_case(i, j, packet, depth, extra, cap, marked):
    stored, offer, link = build(packet)
    start = app(stored[i], offer[j])
    c_part, x_part = RIGHT[LEFT[packet]], RIGHT[packet]
    target = app(packet, link[j])
    finder = Finder((packet, c_part, x_part), target)
    match = i == j
    stats = dict(trees=0, visits=0, applied=0, exits=0, bad_exits=0, unverified=0, exposed=0,
                 depth=0, capped=False)

    c_set, c_ok = reducts(app(c_part, link[j]), extra + 2, 20000) if match else (set(), True)
    x_set, x_ok = reducts(app(x_part, link[j]), extra + 2, 20000) if match else (set(), True)

    # Each frontier entry: (tree, steps left after exposure or None if not yet exposed).
    # A tree is visited again when a schedule reaches it with a larger budget, so every
    # tree is explored with the largest budget that any schedule within the bound gives it.
    unlimited = extra + depth + 1
    best = {start: unlimited}
    frontier = [(start, None)]
    for step in range(depth + 1):
        stats["depth"] = step
        following = []
        for tree, left_after in frontier:
            stats["visits"] += 1
            exposed = finder.has_target(tree)
            if not match:
                if marked and finder.has_applied(tree):
                    stats["applied"] += 1
                if exposed:
                    stats["exposed"] += 1
            elif exposed and left_after is None:
                stats["exposed"] += 1
                left_after = extra
            for word in EXITS:
                node = follow(tree, word)
                if node is None:
                    continue
                stats["exits"] += 1
                if not match:
                    stats["bad_exits"] += 1
                elif node == target:
                    pass
                elif LEFT[node] is not None and LEFT[node] in c_set and RIGHT[node] in x_set:
                    pass
                elif c_ok and x_ok and left_after is not None:
                    stats["bad_exits"] += 1
                else:
                    stats["unverified"] += 1
            if step == depth or left_after == 0:
                continue
            for address in innermost_positions(tree):
                child = contract_at(tree, address)
                budget = None if left_after is None else left_after - 1
                rank = unlimited if budget is None else budget
                if best.get(child, -1) < rank:
                    best[child] = rank
                    following.append((child, budget))
        frontier = following
        if not frontier:
            break
        if len(best) > cap:
            stats["capped"] = True
            break
    stats["trees"] = len(best)

    fair = None
    if match:
        # Under parallel ticks the two parts of the contractum (C.Y)(X.Y) develop by ticks.
        c_ticks, x_ticks = set(), set()
        c_run, x_run = app(c_part, link[j]), app(x_part, link[j])
        for _ in range(TICKS + 1):
            c_ticks.add(c_run)
            x_ticks.add(x_run)
            c_run, x_run = tick(c_run), tick(x_run)
        tree, first, stays, lands = start, None, True, True
        for n in range(TICKS):
            hits = [follow(tree, word) for word in EXITS]
            hit = next((h for h in hits if h is not None), None)
            if hit is not None:
                if first is None:
                    first = n
                at_call = hit == target
                at_reduct = (LEFT[hit] is not None and LEFT[hit] in c_ticks
                             and RIGHT[hit] in x_ticks)
                if not (at_call or at_reduct):
                    lands = False
            elif first is not None:
                stays = False
            tree = tick(tree)
        fair = (first, stays, lands)
    return stats, fair


def sealed_samples(leaf):
    """Two different sealed values built over `leaf` (first field holds a pair)."""
    g = pr(br(leaf, leaf), br(leaf, leaf), leaf)
    return pr(g, leaf, leaf), pr(g, br(leaf, leaf), leaf)


def self_test():
    S = PLAIN
    assert NORMAL[pr(S, S)] and not NORMAL[app(pr(S, S), S)]
    redex = app(pr(S, S), S)                              # S S S S -> (S S)(S S)
    assert innermost_positions(redex) == ((),)
    assert contract_at(redex, ()) == app(app(S, S), app(S, S))
    G = pr(br(S), br(S))
    D = lambda x: pr(S, x)
    t = pr(S, S)
    term = app(G, br(t))                                  # G.[t] returns J(t) in two steps
    for _ in range(2):
        positions = innermost_positions(term)
        assert len(positions) == 1
        term = contract_at(term, positions[0])
    assert term == pr(D(br(t)), pr(t, D(br(t)))) and NORMAL[term]
    assert tick(app(G, br(t))) == contract_at(app(G, br(t)), ())
    two = app(app(app(G, br(t)), app(G, br(t))), S)       # two disjoint innermost redexes
    assert len(innermost_positions(two)) == 2
    assert tick(two) == contract_at(contract_at(two, (0, 0)), (0, 1))
    assert label(two) == "L" and follow(two, "l") == LEFT[two] and follow(two, "r") is None


def main():
    depth = int(sys.argv[1]) if len(sys.argv) > 1 else 60
    extra = int(sys.argv[2]) if len(sys.argv) > 2 else 6
    cap = int(sys.argv[3]) if len(sys.argv) > 3 else 300000
    self_test()
    failures = 0
    for marked in (True, False):
        leaf = MARKED if marked else PLAIN
        c_value, x_value = sealed_samples(leaf)
        packet = pr(c_value, x_value, leaf)
        kind = "marked packet" if marked else "plain packet "
        for i, j in ((0, 1), (1, 0), (1, 1), (0, 0)):
            stats, fair = run_case(i, j, packet, depth, extra, cap, marked)
            line = (f"{kind} stored {i} offer {j}: trees {stats['trees']}, depth {stats['depth']}"
                    f"{' (node cap)' if stats['capped'] else ''}")
            if i != j:
                line += (f", packet or a field applied in {stats['applied']},"
                         f" packet call present in {stats['exposed']}, exits {stats['exits']}")
                ok = (stats["applied"] == 0 and stats["exposed"] == 0 and stats["exits"] == 0
                      and not stats["capped"])
            else:
                line += (f", visits {stats['visits']}, releases seen {stats['exposed']},"
                         f" exits {stats['exits']}"
                         f" (wrong place {stats['bad_exits']}, not verified {stats['unverified']}),"
                         f" parallel ticks: exit first at tick {fair[0]}, stays {fair[1]},"
                         f" lands at the packet call or its contractum {fair[2]}")
                ok = (stats["exposed"] > 0 and stats["bad_exits"] == 0
                      and stats["unverified"] == 0 and not stats["capped"]
                      and fair[0] is not None and fair[1] and fair[2])
            print(line, flush=True)
            if not ok:
                failures += 1
                print("   FAILS the claim", flush=True)
    print("failures:", failures, flush=True)
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
