"""Check all 19 stage rows in Proof.md on concrete instantiations.
Use only the two proved divergence tests to terminate a failing subcall.
An unproved divergence cannot be inferred from a timeout.
"""
from functools import lru_cache
from itertools import product
from pathlib import Path
from star import Trees
from tape import seed, catalogue


def verify():
    T = Trees()
    app, pair, h, d = T.a, T.p, T.h, T.d
    paper = Path(__file__).with_name('Proof.md').read_text(encoding='utf8')
    table = paper.split('| Reader position |')[1].split('\n\n')[0]
    rows = [line.split('|')[2].strip() for line in table.splitlines()[2:]]
    assert len(rows) == 19
    positions = [[line.split('|')[1].strip() for line in block.split('\n\n')[0].splitlines()[2:]]
                 for block in paper.split('| Reader position |')[1:]]
    assert len(positions)==2 and positions[0]==positions[1], positions
    print('Both audit tables cover the same 19 positions in order')
    counts = [0] * len(rows)

    @lru_cache(None)
    def normal(t):
        if T.arity[t] >= 0:
            return t
        l, r = T.node[t]
        f = normal(l)
        if f is None:
            return None
        z = normal(r)
        if z is None:
            return None
        if T.arity[f] < 2:
            return app(f, z)
        if (T.seal[f] and T.q[z]) or (T.seal[z] and not T.good[f]):
            return None
        return normal(T.contract(f, z))

    def check(row, f, z, allowed):
        t = app(f, z)
        hist = []
        while True:
            l, r = T.node[t]
            a, b = normal(l), normal(r)
            def statuses(v, answer):
                if T.arity[v] >= 0:
                    return [False]
                return [True] if answer is None else [True, False]
            labels = {T.kind(x, y).replace('-', '–') for x, y in
                      product(statuses(l, a), statuses(r, b))}
            stage = ', '.join(sorted(labels))
            hist.append(stage if len(labels) == 1 else '{' + stage + '}')
            if a is None or b is None:
                assert len(labels) == 1 and stage in allowed
                break
            assert labels.isdisjoint(allowed) and T.arity[a] == 2
            t = T.contract(a, b)
        assert ' › '.join(hist) == rows[row-1], (row, hist, rows[row-1])
        counts[row-1] += 1
        return l, r

    alphabet = '01_'
    P, X = T.node[seed(T, alphabet, '1_0')]
    G = pair(h(0), h(0))
    def children(t):
        assert T.arity[t] == 2
        l, r = T.node[t]
        return T.node[l][1], r
    def entries(t, n):
        if n == 1:
            yield t
        else:
            check(2, t, X, 'F')
            a, b = children(t)
            yield from entries(a, n//2)
            yield from entries(b, n-n//2)
    check(1, P, X, 'F')
    m = len(catalogue(alphabet))
    for i, K in enumerate(entries(children(P)[1], m)):
        Jcall, _ = check(3, K, X, 'F')
        _, Lcall = check(4, *T.node[Jcall], 'R')
        Xcall, _ = check(5, *T.node[Lcall], 'L')
        Y, W = T.node[Xcall]
        assert Y == X
        check(6, P, W, 'FR')
        check(14, G, W, 'R')
        # The extra wrapper occurs on the empty-pop branch.
        for e in (0, 1):
            C = d(W) if e else W
            Z = pair(X, C)
            check(7, d(Z), W, 'FR')
            check(8, Z, W, 'F')
            if e:
                _, bare = check(10, C, W, 'FR')
                assert bare == app(W, W)
                check(11, W, W, 'F')
            tag, _ = check(9, W, C, 'FR')
            for _ in range(i):
                _, tag = check(12, *T.node[tag], 'FR')
            gcall, _ = check(13, *T.node[tag], 'FR')
            assert gcall == app(G, Z)
            _, fork = check(15, G, Z, 'R')
            assert fork == app(Z, d(Z))
            back, _ = check(16, Z, d(Z), 'F')
            while T.node[back][0] != P:
                _, inner = check(17, *T.node[back], 'FR')
                back, _ = check(18, *T.node[inner], 'F')
            check(19, P, d(Z), 'FR')
    assert all(counts)
    print(len(rows), 'proof rows checked in', sum(counts), 'position tests')


if __name__ == '__main__':
    verify()
