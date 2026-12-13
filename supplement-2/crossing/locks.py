"""Deterministic lock certificate and local reading checks. Python 3.9+."""
from collections import deque
from hashlib import sha256
from itertools import product


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def bar(word):
    return word.translate(str.maketrans("+-", "-+"))


def lock(seed):
    x = seed
    pieces = ["+-"]
    for _ in range(2998):
        x = (1664525 * x + 1013904223) % (1 << 32)
        pieces.append("+-" if x >= 1 << 31 else "-+")
    pieces.append("-+")
    return "".join(pieces)


J, H, Z = lock(1), lock(2), lock(3)


def certificate():
    """Check exact words and factors, using full strings as dictionary keys."""
    seen = {}
    for index, word in enumerate((J, H, Z, bar(J), bar(H), bar(Z))):
        require(len(word) == 6000, "length")
        require(word[0] == word[-1] == ("+" if index < 3 else "-"), "endpoints")
        total = 0
        for sign in word:
            require(sign in "+-", "alphabet")
            total += 1 if sign == "+" else -1
            require(-1 <= total <= 1, "prefix weight")
        require(total == 0, "lock weight")
        require("+++" not in word and "---" not in word, "constant run")
        for offset in range(len(word) - 127):
            factor = word[offset:offset + 128]
            require(factor[:-2] != factor[2:], "constant or alternating factor")
            require(factor not in seen, (index, offset, seen.get(factor)))
            seen[factor] = (index, offset)
    require(len(seen) == 6 * 5873, "factor count")
    return len(seen)


def moves(a, b, i, j):
    """All legal one-step successors before either supplied string ends."""
    if a[i] == "+":
        yield i + 1, j
    if b[j] == "+":
        yield i, j + 1
    if a[i] != b[j]:
        yield i + 1, j + 1


def aligned_check(a, b, previous_length, possible):
    """Explore without any assumed offset bound, until first new lock end.

    The final 6000 letters on each side are the new locks. Every equal
    offset of the old locks is permitted as a starting cut, including the end.
    Remember whether the two new offsets have agreed in a central interval.
    """
    left = len(a) - 6000
    right = len(b) - 6000
    todo = deque((i, i, False) for i in range(previous_length + 1))
    seen = set()
    ends = set()
    while todo:
        i, j, aligned = todo.popleft()
        if 128 <= i - left == j - right <= 5872:
            aligned = True
        state = i, j, aligned
        if state in seen:
            continue
        seen.add(state)
        if i == len(a) or j == len(b):
            require(aligned, ("missed alignment", state))
            ends.add((i, j))
            continue
        for u, v in moves(a, b, i, j):
            todo.append((u, v, aligned))
    require(bool(ends) == possible, ("wrong feasibility", possible))
    if possible:
        require((len(a), len(b)) in ends, "no simultaneous end")
    return len(seen)


def exit_check(r, q, initial):
    """Check the terminal or intermediate pair through the outgoing runs."""
    a = initial + "-" * r
    b = bar(initial) + "+" * r + "-" * q
    todo = deque((i, i) for i in range(6001))
    seen = set()
    ends = set()
    while todo:
        i, j = todo.popleft()
        if (i, j) in seen:
            continue
        seen.add((i, j))
        if i == len(a) or j == len(b):
            ends.add((i, j))
            continue
        todo.extend(moves(a, b, i, j))
    require(ends == {(6000 + r, 6000 + r)}, ("wrong outgoing cut", ends))
    return len(seen)


def local_checks():
    count = 0
    for lead, first, second in product(("-+", "-++"), (J, Z), (J, Z)):
        allowed = first == second
        count += aligned_check(lead + first, "+-" + bar(second), 0, allowed)
    for old, s, t in product((J, H), "+-", "+-"):
        count += aligned_check(old + s + H, bar(old) + t + bar(H),
                               len(old), (s, t) != ("-", "-"))
    for r, q in ((3, 3), (37, 20), (151, 20)):
        for initial in (H, bar(Z)):
            count += exit_check(r, q, initial)
    return count


if __name__ == "__main__":
    print("J sha256", sha256(J.encode("ascii")).hexdigest())
    print("H sha256", sha256(H.encode("ascii")).hexdigest())
    print("Z sha256", sha256(Z.encode("ascii")).hexdigest())
    print("distinct 128-factors", certificate())
    print("states in 22 local checks", local_checks())
