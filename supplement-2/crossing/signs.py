"""Lazy runs for Rails §4 and streamed pure S expansion for Supply §1.

packet() and launch() return reusable iterables. ('+', n) and ('-', n)
are runs of n signs. ('m', i) is ONE marked positive using P(O,T_i).

seed(ordinary, terminal, launch, d) iterates ASCII chunks in prefix
notation. Each S denotes a leaf and each backtick applies the next two
expressions. detector(i) returns a pattern in that notation with two *
holes. The compact seed_grammar iterator emits (ASCII string, repetition
count) instead. It never unrolls a long sign run or a compiler padding.
The ordinary palette can itself be a single-pass generator of packets.
"""
from itertools import groupby


def _positive(n):
    return "+", n


def _negative(n):
    return "-", n


def _check_tag(i):
    if not isinstance(i, int) or i < 10:
        raise ValueError("A marker needs a tower index at least 10")


class _Runs:
    """Concatenation tree with shared locks and exact sign counts."""

    def __init__(self, *pieces):
        self.pieces = pieces
        self.length = self.neg = 0
        for p in pieces:
            if isinstance(p, _Runs):
                self.length += p.length
                self.neg += p.neg
                continue
            s, n = p
            if s == "m":
                _check_tag(n)
                self.length += 1
            elif s in ("+", "-") and isinstance(n, int) and n > 0:
                self.length += n
                if s == "-":
                    self.neg += n
            else:
                raise ValueError(p)

    def _raw(self):
        for p in self.pieces:
            if isinstance(p, _Runs):
                yield from p._raw()
            else:
                yield p

    def __iter__(self):
        last, count = None, 0
        for s, n in self._raw():
            if s == last and s != "m":
                count += n
            else:
                if last is not None:
                    yield last, count
                last, count = s, n
        if last is not None:
            yield last, count


def _lock(seed):
    pieces = ["+-"]
    for _ in range(2998):
        seed = (1664525 * seed + 1013904223) % 2**32
        pieces.append("+-" if seed >= 2**31 else "-+")
    return "".join(pieces) + "-+"


def _text(word):
    return _Runs(*((s, sum(1 for _ in g)) for s, g in groupby(word)))


def _locks(seed):
    word = _lock(seed)
    return _text(word), _text(word.translate(str.maketrans("+-", "-+")))


J, JBAR = _locks(1)
H, HBAR = _locks(2)
Z, ZBAR = _locks(3)


class Rails:
    """Fixed sizes for one finite label alphabet. Slots include the first."""

    def __init__(self, slots, maxneg=None):
        if maxneg is None:
            maxneg = slots
        if not isinstance(slots, int) or slots < 1:
            raise ValueError("Need at least one slot")
        if not isinstance(maxneg, int) or not 0 <= maxneg <= slots:
            raise ValueError("Invalid upper bound on negative last-B slots")
        self.slots, self.maxneg = slots, maxneg
        self.b = 6000 + 6001 * slots
        self.q = 20
        self.m0 = 2*self.q + 3 + 3000 + 3000*(1+slots) + maxneg
        k = self.k = 100 * (self.b + 100)
        self.L, self.r, self.d, self.a, self.c = k-1, k-2, k-5, 2*k, 3*k
        P, N = _positive, _negative
        self.apre = _Runs(P(self.L), N(1), P(1))
        self.bpre = _Runs(N(self.L), P(1), N(1))
        self.grant = _Runs(N(self.r), P(self.c), self.bpre)
        self.bsep = _Runs(self.grant, ZBAR)
        self.asep = _Runs(self.apre, Z, P(self.r), N(self.c))
        self.U = _Runs(P(self.r), N(self.q), self.apre, Z,
                       P(self.r), N(self.q), P(self.L), N(1), P(self.m0))
        self.tail1 = _Runs(P(self.r), N(self.a))
        self.tail2 = _Runs(P(self.r), N(self.c), self.apre, Z, self.tail1)

    def _body(self, slots, first, repeated):
        if len(slots) != self.slots or set(slots) - {"+", "-"}:
            raise ValueError("Incorrect slot count or sign")
        return _Runs(first, *(_Runs((s, 1), repeated) for s in slots))

    def packet(self, kind, Acolor, Aslots, Bslots, tailcolor,
               mark=None, headslots=None):
        """Use Acolor=2 for every Q header. A Q end takes the D tail color.

        D ends have the plain tail regardless of tailcolor. At a terminal
        the tailcolor is likewise ignored. The caller supplies the legal
        horizontal packet and its vertical-test slot signs.
        """
        if kind not in ("ordinary", "D", "Q", "terminal"):
            raise ValueError(kind)
        if Acolor not in (1, 2) or tailcolor not in (1, 2):
            raise ValueError("Colors must be 1 or 2")
        if (kind == "Q") != (headslots is not None):
            raise ValueError("Only a Q end needs D header slots")
        if mark is not None and (kind != "ordinary" or Acolor != 2):
            raise ValueError("Only a plain ordinary Q header can bear a mark")
        if kind != "ordinary" and Bslots.count("-") > self.maxneg:
            raise ValueError("Last-B bound exceeded")
        P, N = _positive, _negative
        A = _Runs(N(self.k), self.asep if Acolor == 1 else _Runs(),
                  self.apre, ("m", mark) if mark is not None else _Runs(),
                  self._body(Aslots, J, H))
        B = _Runs(self.bsep, self.grant, self._body(Bslots, JBAR, HBAR))
        tail = self.tail1 if tailcolor == 1 else self.tail2
        if kind == "ordinary":
            return _Runs(A, B, tail)
        if kind == "D":
            return _Runs(A, B, self.U, N(1), self.tail1)
        if kind == "terminal":
            return _Runs(A, B, self.U, P(1), self.grant, N(1))
        head = _Runs(self.grant, self._body(headslots, JBAR, HBAR))
        return _Runs(A, B, self.U, P(1), head, tail)

    def launch(self, initial):
        """The fixed initial Q packet tuples through the first D header."""
        rows = list(initial)
        if (not rows or rows[-1][0] != "Q"
                or any(row[0] != "ordinary" for row in rows[:-1])):
            raise ValueError("Expected ordinary packets and one Q end")
        packets = [self.packet(*row) for row in rows]
        I = _Runs(_negative(self.a), *packets)
        # Exclude the new D header grant and everything following it.
        # Its initial r minuses are included in the payment.
        head, tail = packets[-1].pieces[-2:]
        p = I.neg - head.neg - tail.neg + self.r
        return _Runs(_positive(p), I)


def _p(a, b):
    return "``S" + a + b


def _br(a):
    return "`S" + a


def _m(a, b):
    return _p(_br(a), _br(b))


def _e(a):
    return _p(_br(a), "S")


G = _m("S", "S")
O = _e(_m(G, G))


def _tag(i):
    return _p(O, "`S"*i + "S")


B0 = _tag(9)
TAG = _tag(8)
V_PREFIX = _m(O, "")
F_PREFIX = _p(G, _br(""))
PUSH_LEFT, PUSH_RIGHT = _e(_m("@", "?")).split("@")


def detector(tag_index=10):
    """The pattern P([A],[*]) applied to P(B,[*])."""
    _check_tag(tag_index)
    return "`" + _m(_tag(tag_index), "*") + _p(B0, _br("*"))


def _build_suffix(letter):
    return PUSH_RIGHT.replace("?", letter)


def _site(word, d, padded):
    # Count once, then expand Build in list order. In the built-in
    # representation the count is already known without traversing locks.
    if not isinstance(word, _Runs):
        word = _Runs(*word)
    nplus = word.neg+d+2 if padded else 0
    length = word.length+nplus+int(padded)
    yield PUSH_LEFT, length
    yield G, 1
    if padded:
        yield _build_suffix(_br(O)), nplus
        yield _build_suffix(G), 1
    for s, n in word:
        if s == "m":
            yield _build_suffix(_br(_tag(n))), 1
        else:
            yield _build_suffix(_br(O) if s == "+" else G), n


def seed_grammar(ordinary, terminal, launch, d):
    """Sequential pure-S repetitions. All four arguments have the same
    meanings as in seed(). Each ordinary word is written at one L site.
    """
    if not isinstance(d, int) or d < 2:
        raise ValueError("d must be at least two")
    # G applied to P(M(h,tag),P(O,V(F(terminal(B))))).
    left, right = ("`" + G + _p(_m("@", TAG), _p(O, V_PREFIX+F_PREFIX))).split("@")
    yield left, 1
    # h = Build(+^(d+1) - [L] -^d).  Push(u,b) has one prefix
    # before u and one suffix around b. The suffixes occur in list order.
    yield PUSH_LEFT, 2*d+3
    yield G, 1
    yield _build_suffix(_br(O)), d+1
    yield _build_suffix(G), 1
    before, after = _build_suffix(_br("@")).split("@")
    yield before, 1
    # Right-associated P join. Only the last site is the launch.
    for word in ordinary:
        yield "``S", 1
        yield from _site(word, d, True)
    yield from _site(launch, d, False)
    yield after, 1
    yield _build_suffix(G), d
    yield right, 1
    if not isinstance(terminal, _Runs):
        terminal = _Runs(*terminal)
    for s, n in terminal:
        if s == "m":
            yield _m(_tag(n), ""), 1
        else:
            yield V_PREFIX if s == "+" else F_PREFIX, n
    yield B0, 1


def seed(ordinary, terminal, launch, d):
    """Stream the complete prefix expression using bounded runs per chunk."""
    for unit, count in seed_grammar(ordinary, terminal, launch, d):
        step = max(1, 16384 // len(unit))
        while count:
            n = min(count, step)
            yield unit * n
            count -= n


def _test_small():
    """Compare streaming with a direct tree built without string templates."""
    def p(a, b):
        return (("S", a), b)

    def br(x):
        return ("S", x)

    def m(a, b):
        return p(br(a), br(b))

    def e(x):
        return p(br(x), "S")

    def tag(i):
        t = "S"
        for _ in range(i):
            t = br(t)
        return p(o, t)

    def build(letters):
        v = g
        for b in letters:
            v = e(m(v, b))
        return v

    def letters(word):
        result = []
        for s, n in word:
            if s == "m":
                result.append(br(tag(n)))
            else:
                result.extend([g if s == "-" else br(o)] * n)
        return result

    def prefix(tree):
        if isinstance(tree, str):
            return tree
        return "`" + prefix(tree[0]) + prefix(tree[1])

    g = m("S", "S")
    o = e(m(g, g))
    d = 3
    palette = [[("-", 3), ("+", 2), ("m", 10), ("-", 2)],
               [("-", 2), ("m", 11), ("-", 3)]]
    initial = [("+", 2), ("-", 3), ("+", 1), ("-", 2)]
    end = [("-", 2), ("+", 2), ("-", 1)]
    menu = build(letters(initial))
    for word in reversed(palette):
        body = letters(word)
        site = build([br(o)] * (body.count(g) + d + 2) + [g] + body)
        menu = p(site, menu)
    h = build([br(o)] * (d+1) + [g, br(menu)] + [g]*d)
    terminal = tag(9)
    for b in reversed(letters(end)):
        terminal = p(b, br(terminal))
    k1 = m(o, p(g, br(terminal)))
    expected = prefix((g, p(m(h, tag(8)), p(o, k1))))
    literal = "".join(seed(map(iter, palette), iter(end), iter(initial), d))
    assert expected == literal
    for i in (10, 11):
        assert detector(i) == prefix((m(tag(i), "*"), p(tag(9), br("*"))))
    return len(literal)


def _test_layout():
    """Full-size locks and runs. Read signs against a direct formula."""
    rail = Rails(3, 2)
    k = 100 * (6000 + 3*6001 + 100)
    r, a, c, L, q = k-2, 2*k, 3*k, k-1, 20
    j, h, z = map(_lock, (1, 2, 3))

    def inv(word):
        return word.translate(str.maketrans("+-", "-+"))

    def body(first, rep, signs):
        return first + "".join(s+rep for s in signs)

    def P(n):
        return "+", n

    def N(n):
        return "-", n

    m0 = 2*q + 3 + z.count("-") + body(inv(j), inv(h), "+--").count("-")
    assert m0 == rail.m0
    U = [P(r), N(q), P(L), "-+", z, P(r), N(q), P(L), "-", P(m0)]
    tail1 = [P(r), N(a)]
    extra = [P(L), "-+", z, P(r), N(c)]
    tail2 = [P(r), N(c), P(L), "-+", z] + tail1
    grant = [N(r), P(c), N(L), "+-"]

    def packet(kind, color, A, B, tc, mark, head):
        parts = [N(k)] + (extra if color == 1 else []) + [P(L), "-+"]
        if mark is not None:
            parts += [("m", mark)]
        parts += [body(j, h, A)] + grant + [inv(z)] + grant
        parts += [body(inv(j), inv(h), B)]
        if kind == "D":
            return parts + U + ["-"] + tail1
        if kind == "terminal":
            return parts + U + ["+"] + grant + ["-"]
        if kind == "Q":
            parts += U + ["+"] + grant + [body(inv(j), inv(h), head)]
        return parts + (tail1 if tc == 1 else tail2)

    def atoms(parts):
        for part in parts:
            if isinstance(part, str):
                for s in part:
                    yield s, 1
            else:
                yield part

    def compare(word, parts):
        stream, left = iter(word), 0
        length = neg = 0
        for sign, value in atoms(parts):
            if not left:
                actual, left = next(stream)
            assert sign == actual
            if sign == "m":
                assert left == value
                left = 0
                length += 1
            else:
                assert left >= value
                left -= value
                length += value
                if sign == "-":
                    neg += value
        assert left == 0 and next(stream, None) is None
        assert length == word.length and neg == word.neg

    specs = [
        ("ordinary", 2, "--+", "++-", 1, None, None),
        ("Q", 1, "-+-", "+--", 1, None, "+--"),
        ("ordinary", 1, "---", "+++", 1, None, None),
        ("D", 1, "-++", "+-+", 1, None, None),
        ("ordinary", 2, "--+", "++-", 2, None, None),
        ("Q", 2, "-++", "+--", 2, None, "+++"),
        ("ordinary", 2, "++-", "+--", 1, 10, None),
        ("terminal", 1, "-++", "+--", 1, None, None),
    ]
    for row in specs:
        compare(rail.packet(*row), packet(*row))
    initial = rail.launch(specs[:2])
    launch_parts = [N(a)] + packet(*specs[0]) + packet(*specs[1])
    # The last length-c grant is the second header's.
    j0 = max(i for i, part in enumerate(launch_parts) if part == P(c))
    padding = sum(n for s, n in atoms(launch_parts[:j0]) if s == "-")
    compare(initial, [P(padding)] + launch_parts)
    palette = (rail.packet(*row) for row in specs[2:-1])
    terminal = rail.packet(*specs[-1])
    return initial.length, _test_prefix(seed_grammar(palette, terminal, initial, rail.d))


def _test_prefix(grammar):
    """Verify a complete prefix expression without unrolling repetitions."""
    pending, size, table = 1, 0, {}
    for text, n in grammar:
        assert n > 0 and text
        if text not in table:
            delta = required = 0
            for ch in text:
                assert ch in ("`", "S")
                required = max(required, 1-delta)
                delta += 1 if ch == "`" else -1
            table[text] = required, delta
        required, delta = table[text]
        assert pending + min(0, (n-1)*delta) >= required
        pending += n*delta
        size += len(text)*n
    assert pending == 0
    return size


if __name__ == "__main__":
    print("literal prefix symbols verified by direct construction", _test_small())
    print("layout launch signs and full prefix symbols checked", *_test_layout())
