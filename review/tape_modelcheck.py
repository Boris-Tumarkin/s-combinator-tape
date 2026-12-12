"""Hostile check 1 of the draft 'A tape in pure S reduction': ALL schedules.

Question decided exactly, for a start term t and a depth bound D:
    is there ANY innermost reduct of t (any order, any subset of redexes fired,
    within the budget D) on which the draft's bottom-up automaton sets a given
    bit at the root?

The budget: a position starts with budget D; each contraction AT that position
costs one, and the two children of a contractum inherit what is left.  Work
inside the children before the position fires is not charged to it.  So D is
not a count of contractions (a budget of 3 already allows 13), it only has to
be large enough; a larger D covers a superset of reducts.

Why this is exact.  An application l r that is not normal has these innermost
reducts and no others:
    (a)  l' r'   with l' a reduct of l and r' a reduct of r, chosen independently;
    (b)  if l and r both reach normal forms f and z and f z is a redex S a b z:
         every reduct of (a z)(b z).
The automaton sets a bit at a node from the node's label (which children are
normal) and ONE bit of each child, so "some reduct has bit k" splits into
independent questions about l and r.  No sampling of schedules is involved.

Machines tested: every script of at most L crossings over the alphabet, each
crossing = (side to pop, symbol to write, symbol that must be read).  A script
halts only if every required symbol really is read; otherwise it enters a
control that never halts.  Truth comes from two plain Python stacks.

usage: tape_modelcheck.py <draft dir> <alphabet> <L> <D> <word> [<word> ...]
       (the word "-" is the empty word)
"""
import sys
import threading
from itertools import product

sys.path.append(sys.argv[1])          # appended: cannot shadow the standard library
sys.setrecursionlimit(10 ** 7)
threading.stack_size(200 * 1024 * 1024)      # Windows accepts sizes below 256 MB only


class Terms:
    """Hash-consed S terms, normal or not. id 0 = S. ar = 0, 1, 2 for normal, -1 otherwise."""

    def __init__(self):
        self.node = [None]
        self.ar = [0]
        self.ids = {}

    def a(self, l, r):
        k = (l, r)
        i = self.ids.get(k)
        if i is None:
            i = len(self.node)
            self.ids[k] = i
            self.node.append(k)
            self.ar.append(self.ar[l] + 1 if self.ar[l] in (0, 1) and self.ar[r] >= 0 else -1)
        return i

    def box(self, u):
        return self.a(0, u)

    def pair(self, u, v):
        return self.a(self.a(0, u), v)

    def D(self, v):
        return self.pair(0, v)

    def contract(self, f, z):
        """S a b z -> (a z)(b z), f = S a b and z normal."""
        sa, b = self.node[f]
        a = self.node[sa][1]
        return self.a(self.a(a, z), self.a(b, z))


def encode(T, alphabet, word):
    """E(word) = P . X, written from sections 3 and 4 of the draft."""
    tags = list(product(alphabet, 'LR', 'ELR'))
    G = T.pair(T.box(0), T.box(0))
    B = T.pair(T.box(0), 0)
    Is = [T.pair(G, G)]
    for _ in range(len(tags) - 1):
        Is.append(T.D(Is[-1]))
    K = [T.pair(T.box(T.pair(B, T.box(T.box(i)))), 0) for i in Is]

    def menu(ks):
        if len(ks) == 1:
            return ks[0]
        h = len(ks) // 2
        return T.pair(menu(ks[:h]), menu(ks[h:]))
    P = T.pair(G, menu(K))
    x = P
    for s in reversed(word):
        x = T.D(T.pair(P, T.pair(T.box(Is[tags.index((s, 'R', 'E'))]), T.box(x))))
    return T.a(P, x)


def scripts(alphabet, L):
    ops = list(product('LR', alphabet, alphabet))        # side, write, required read
    out = [()]
    for n in range(1, L + 1):
        out.extend(product(ops, repeat=n))
    return out


def make_move(blank):
    def move(q):
        if q == ():
            return None
        if q == 'dead':
            return 'R', (lambda s: (blank, 'dead'))
        side, w, need = q[0]
        rest = q[1:]
        return side, (lambda s: (w, rest if s == need else 'dead'))
    return move


def truth(word, script, blank):
    stacks = {'L': [], 'R': list(reversed(word))}
    for side, w, need in script:
        s = stacks[side].pop() if stacks[side] else blank
        if s != need:
            return False
        stacks['L' if side == 'R' else 'R'].append(w)
    return True


class Check:
    def __init__(self, T, rules):
        self.T = T
        self.by = {}
        for k, label, l, r in rules:
            self.by.setdefault(k, []).append((label, l, r))
        self.nfm = {}
        self.hm = {}

    def nf(self, t, d):
        """Normal form of t if some reduct within depth d is normal, else None."""
        T = self.T
        if T.ar[t] >= 0:
            return t
        key = (t, d)
        if key in self.nfm:
            return self.nfm[key]
        l, r = T.node[t]
        res = None
        f = self.nf(l, d)
        if f is not None:
            z = self.nf(r, d)
            if z is not None:
                if T.ar[f] < 2:
                    res = T.a(f, z)
                elif d >= 1:
                    res = self.nf(T.contract(f, z), d - 1)
        self.nfm[key] = res
        return res

    def nonnormal_with(self, x, d, b):
        if self.T.ar[x] >= 0:
            return False
        return True if b == 0 else self.has(x, d, b)

    def has(self, t, d, k):
        """Some innermost reduct of the non-normal term t (depth <= d) carries bit k."""
        key = (t, d, k)
        if key in self.hm:
            return self.hm[key]
        T = self.T
        l, r = T.node[t]
        res = False
        for label, bl, br in self.by.get(k, ()):
            if label == 'F':
                ok = self.nonnormal_with(r, d, br) and self.nonnormal_with(l, d, bl)
            elif label == 'R':
                ok = bl == 0 and self.nonnormal_with(r, d, br) and self.nf(l, d) is not None
            elif label == 'L':
                ok = br == 0 and self.nonnormal_with(l, d, bl) and self.nf(r, d) is not None
            else:
                ok = False
            if ok:
                res = True
                break
        if not res and d >= 1:
            f = self.nf(l, d)
            if f is not None and T.ar[f] == 2:
                z = self.nf(r, d)
                if z is not None:
                    c = T.contract(f, z)
                    if T.ar[c] < 0:
                        res = self.has(c, d - 1, k)
        self.hm[key] = res
        return res


def main():
    from automaton import Automaton        # the draft's detector, the object under test
    alphabet, L, D = sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
    words = ['' if w == '-' else w for w in sys.argv[5:]]
    blank = alphabet[0]
    qs = scripts(alphabet, L)
    aut = Automaton(alphabet, blank, qs + ['dead'], make_move(blank), ())
    print('alphabet %r, scripts up to %d crossings: %d machines; detector has %d bits, %d clauses'
          % (alphabet, L, len(qs), len(aut.bits), len(aut.rules)), flush=True)
    false_pos = missed = 0
    for word in words:
        T = Terms()
        root = encode(T, alphabet, word)
        chk = Check(T, aut.rules)
        yes = no = 0
        first = {}
        for q in qs:
            bit = aut.bits[('go', q, 'R')]
            want = truth(word, q, blank)
            got = chk.has(root, D, bit)
            if got and not want:
                false_pos += 1
                print('  FALSE POSITIVE word %r script %r' % (word, q), flush=True)
            if want and not got:
                missed += 1
            yes += got
            no += not got
        # smallest depth at which every true script of each length is accepted
        for n in range(L + 1):
            true_qs = [q for q in qs if len(q) == n and truth(word, q, blank)]
            lo, hi = 0, D
            if not all(chk.has(root, D, aut.bits[('go', q, 'R')]) for q in true_qs):
                first[n] = None
                continue
            while lo < hi:
                mid = (lo + hi) // 2
                if all(chk.has(root, mid, aut.bits[('go', q, 'R')]) for q in true_qs):
                    hi = mid
                else:
                    lo = mid + 1
            first[n] = lo
        print('word %-6r depth %d: accepted in some reduct %d, in no reduct %d; '
              'depth at which all true scripts of length n appear: %s; terms %d, questions %d'
              % (word, D, yes, no, first, len(T.node), len(chk.hm)), flush=True)
    print('TOTAL false positives %d, true scripts not yet reached at this depth %d'
          % (false_pos, missed))


if __name__ == '__main__':
    th = threading.Thread(target=main)
    th.start()
    th.join()
