"""Hostile check 2b of the draft 'A tape in pure S reduction': the node table.

For every position the reader visits, list every label that can appear there in
ANY innermost reduct, stage by stage (a stage ends when both children are normal
and the node is contracted).  Positions are grouped by the kind of call they
start as.  The reader is safe at a position if the label it asks for can only
appear in the last stage.

usage: tape_nodes.py <alphabet> <crossings per script> <scripts> <depth>
"""
import sys
import os
import random
import threading
from collections import Counter, defaultdict
from itertools import product

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tape_modelcheck import Terms, encode, Check      # noqa: E402

sys.setrecursionlimit(10 ** 7)
threading.stack_size(200 * 1024 * 1024)


def kind(l, r):
    return ('F' if r else 'L') if l else ('R' if r else '-')


class Walk:
    def __init__(self, alphabet, depth):
        self.T = Terms()
        self.chk = Check(self.T, [])
        self.alphabet = alphabet
        self.blank = alphabet[0]
        self.tags = list(product(alphabet, 'LR', 'ELR'))
        self.m = len(self.tags)
        self.d = depth
        self.table = defaultdict(Counter)

    def fin(self, t, name):
        """Record the label history of the position that starts as term t; return the
        last stage (a term whose root can never be contracted) and its label."""
        T, chk, d = self.T, self.chk, self.d
        hist = []
        while True:
            l, r = T.node[t]
            ln = T.ar[l] >= 0 or chk.nf(l, d) is not None      # left can be normal
            rn = T.ar[r] >= 0 or chk.nf(r, d) is not None
            lo = ([True] if T.ar[l] < 0 else []) + ([False] if ln else [])
            ro = ([True] if T.ar[r] < 0 else []) + ([False] if rn else [])
            hist.append(''.join(sorted({kind(a, b) for a in lo for b in ro})))
            if not (ln and rn):
                self.table[name][tuple(hist)] += 1
                return t, kind(not ln, not rn)
            f = l if T.ar[l] >= 0 else chk.nf(l, d)
            z = r if T.ar[r] >= 0 else chk.nf(r, d)
            assert T.ar[f] == 2, 'position became a value'
            t = T.contract(f, z)
            d -= 1
            assert T.ar[t] < 0

    def step(self, t, name, want, child):
        t, lab = self.fin(t, name)
        assert lab == want, (name, lab, want)
        return self.T.node[t][child]

    def menu_path(self, root, i):
        n = self.step(root, 'P.X  (machine boundary)', 'F', 1)
        size = self.m
        while size > 1:
            half = size // 2
            if i < half:
                n, size = self.step(n, 'menu.X', 'F', 0), half
            else:
                n, i, size = self.step(n, 'menu.X', 'F', 1), i - half, size - half
        n = self.step(n, 'K_i.X', 'F', 0)
        n = self.step(n, 'J_i.[X]', 'R', 1)
        return self.step(n, '<X,[[X]]>.W', 'L', 0)

    def cell(self, n):
        t, lab = self.fin(n, 'cell.W')
        if lab == 'R':                                  # the extra D of an empty-pop cell
            t, lab = self.fin(self.T.node[t][1], 'M_j(V).W  (under the extra D)')
        assert lab == 'F'
        n = self.T.node[t][0]
        for j in range(self.m):
            t, lab = self.fin(n, 'I_j.Z  (tag count)')
            if lab == 'F':
                return j, self.T.node[t][0]
            assert lab == 'R'
            n = self.T.node[t][1]
        raise AssertionError('tag too long')

    def seek(self, n, side):
        while True:
            t, lab = self.fin(n, 'environment.W')
            if lab == 'F':
                break
            assert lab == 'R'
            a, lab2 = self.fin(self.T.node[t][1], '<U,C>.W')
            assert lab2 == 'F'
            l, r = self.T.node[a]
            if side != 'E':
                j, g = self.cell(r)
                s, tail, other = self.tags[j]
                if side == 'R':
                    return s, tail, g
                side = other
            n = l
        g = self.step(self.T.node[t][0], 'G.W  (empty pop)', 'R', 1)
        _, g2 = self.cell(g)
        return self.blank, 'E', g2

    def restart(self, g):
        a = self.step(g, 'G.Z', 'R', 1)
        v = self.step(a, 'Z.D(Z)', 'F', 0)
        while True:
            t, lab = self.fin(v, 'environment.D(Z)  (restart)')
            if lab == 'F':
                return v
            assert lab == 'R'
            v = self.step(self.T.node[t][1], '<U,C>.D(Z)  (restart)', 'F', 0)

    def run(self, word, script):
        v = encode(self.T, self.alphabet, word)
        orient = 'R'
        stacks = {'L': [], 'R': list(reversed(word))}
        for physical, w in script:
            side = 'R' if physical == orient else 'L'
            t = 'L' if side == 'R' else 'R'
            probe = next(i for i, tg in enumerate(self.tags) if tg[1] == t)
            s, ptr, g = self.seek(self.menu_path(v, probe), side)
            i = self.tags.index((w, t, ptr))
            if i != probe:
                s, ptr, g = self.seek(self.menu_path(v, i), side)
            want = stacks[physical].pop() if stacks[physical] else self.blank
            assert s == want
            stacks['L' if physical == 'R' else 'R'].append(w)
            v = self.restart(g)
            orient = 'L' if physical == 'R' else 'R'


def main():
    alphabet, n, runs, depth = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    rng = random.Random(5)
    W = Walk(alphabet, depth)
    for k in range(runs):
        word = ''.join(rng.choice(alphabet) for _ in range(rng.randrange(0, 4)))
        script = [(rng.choice('LR'), rng.choice(alphabet)) for _ in range(n)]
        W.run(word, script)
    print('%d scripts of %d crossings, depth bound %d, terms %d' % (runs, n, depth, len(W.T.node)))
    print('kind of position | labels possible per stage (- = both children normal) | positions')
    for name in sorted(W.table):
        for hist, c in sorted(W.table[name].items()):
            print('%-34s | %-26s | %d' % (name, ' > '.join(hist), c))


if __name__ == '__main__':
    th = threading.Thread(target=main)
    th.start()
    th.join()
