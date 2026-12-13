"""Check the actual LRR, RR and RLR paths in the short S replays.

Run with either 'small-run' or 'one-step' as the argument. Use the
unmodified output tree of each verifier. No search of the remaining
reduction tree is performed. The final row is fixed in these tests.
"""
from pathlib import Path
import sys

if __name__ != "__main__" or not __debug__:
    raise SystemExit("Run as a standalone program with assertions enabled.")
if sys.argv[1:] not in (["small-run"], ["one-step"]):
    raise SystemExit("Usage: python -B raw_walk.py small-run | one-step")
mode = sys.argv[1]
sys.path.insert(0, str(Path(__file__).resolve().parent / mode))
from verify import verify, S, matches, parse, signs


def path(x, directions):
    for direction in directions:
        assert x is not S
        x = x[direction == "R"]
    return x


def read_frame(x, length):
    # Check every application of the form P(G,[y]) or P([O],[y])
    # then descend to its own y via RR.
    neg, pos = parse(signs.G), parse(signs._br(signs.O))
    buf = []
    for _ in range(length):
        assert path(x, "LL") is S and path(x, "RL") is S
        field = path(x, "LR")
        if matches(neg, field):
            buf.append("-")
        else:
            assert matches(pos, field)
            buf.append("+")
        x = path(x, "RR")
    return "".join(buf), x


def check(r, event, tag):
    assert matches(parse(signs.detector(tag), True), event)
    x = path(event, "LRR")
    final = len(r.rows) - 1
    width = len(r.rows[final])
    signs_checked = 0
    jumps = 0
    for j in range(0, width, 2):
        # The header mark is the head of the event itself. Compare
        # its entire tail, then every complete packet, including the
        # last B, the terminal suffix and the extra final negative.
        expected = "".join("m" if s == "m" else s*n
                           for s, n in r.packet(*r.label(final, j)))
        if j == 0:
            assert expected.count("m") == 1
            expected = expected.split("m")[1]
        else:
            x = path(x, "RLR")
            jumps += 1
        actual, x = read_frame(x, len(expected))
        assert actual == expected, (j, len(expected))
        signs_checked += len(actual)
    assert matches(parse(signs.B0), x)
    print("raw event", tag, "row width", width, "RLR jumps", jumps,
          "signs via RR", signs_checked, "terminal B confirmed")


if mode == "one-step":
    check(*verify(), 10)
else:
    check(*verify(True), 10)
    check(*verify(False), 11)
