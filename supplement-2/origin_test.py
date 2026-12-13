"""A mixed-origin negative control at the sign level (review item 12).

Run with python -B origin_test.py. The core test needs only Python. If
the packet examples accompany it, the script also extracts the actual
marked packet and terminal suffix from each example's finite palette.

We intentionally allow a joint start with no common ancestry. A success
here says nothing about whether an S reduction can offer those fields
together. The test exercises exactly the situation the origin invariant
in Supply section 5.5 and Trace section 3 must exclude.
"""
from pathlib import Path
from runpy import run_path


def readings(left, right):
    """Counts for every pair of starting offsets, ending at the fixed cuts.

    left is immediately before the target mark, right immediately before
    the terminal minus. The last pair (mark, minus) is compulsory. At each
    earlier state try every single-positive deletion and opposite pair.
    Every move increases at least one index, so no search bound is needed.
    """
    m, n = len(left), len(right)
    counts = [[0]*(n+1) for _ in range(m+1)]
    counts[m][n] = 1
    for i in range(m, -1, -1):
        for j in range(n, -1, -1):
            if i < m and left[i] == "+":
                counts[i][j] += counts[i+1][j]
            if j < n and right[j] == "+":
                counts[i][j] += counts[i][j+1]
            if i < m and j < n and left[i] != right[j]:
                counts[i][j] += counts[i+1][j+1]
    return counts


def check(name, k, packet, terminal):
    """All suffix lengths against a true block and every allowed K wrapper."""
    L, d = k-1, k-5
    assert k >= 7 and packet.count("m") == 1
    block = packet[:packet.index("m")]
    assert block == "-"*k + "+"*L + "-+"
    assert terminal.endswith("-"*(k-2) + "+"*(3*k) + "-"*L + "+--")
    # Keep the last k positives of the terminal packet's very last grant.
    intact = terminal[-(k+L+3):]
    assert intact == "+"*k + "-"*L + "+--"
    # K_j = P^j N block. Omitting the extra N gives the true block.
    left = "+"*(d+1) + "-" + block
    right = intact[:-1]
    table = readings(left, right)
    true = d+2
    # Column k-i starts S_i, column k+1 starts discounted S^-.
    # Row d+1-j starts K_j, including K_0 on row d+1.
    accepted = [(i, j, table[i][j])
                for i in range(true+1) for j in range(k+2)
                if table[i][j]]
    assert accepted == [(true, 0, 1)], accepted
    # The accepting path is completely paired. Its last pair is literal.
    assert all(x != y for x, y in zip(block+"+", intact))
    assert len(block)+1 == len(intact) == 2*k+2
    print(f"{name} k={k}: {(true+1)*(k+2)} starts, only (block, S_k) succeeds")
    print(f"  {table[true][0]} reading, {len(intact)} opposite pairs including the mark")
    print(f"  (block, S_(k-1))={table[true][1]}, (K_0, S_k)={table[d+1][0]}")


def extracted(directory, cls):
    src = Path(__file__).resolve().parent / directory / "example.py"
    env = run_path(str(src))
    program = env[cls]()
    [packet] = [env["letters"](w) for w in program.menu
                if any(s == "m" and n == 10 for s,n in w)]
    terminal = env["letters"](program.end)
    check(directory, program.k, packet, terminal)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled.")
    # A self-contained local fixture at the smallest permitted k.
    check("local", 7, "-"*7 + "+"*6 + "-+m", "-"*5 + "+"*21 + "-"*6 + "+--")
    here = Path(__file__).resolve().parent
    for folder, cls in (("small-run","Small"), ("one-step","OneStep")):
        if (here / folder / "example.py").is_file() and (here / "crossing" / "signs.py").is_file():
            extracted(folder, cls)
        else:
            print(f"{folder} skipped (example.py or crossing/signs.py absent)")
