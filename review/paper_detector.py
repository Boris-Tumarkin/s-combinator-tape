"""The two detectors H and H+ exactly as Section 5 of the draft (revision 4) defines them,
evaluated straight from the equations of the paper, and compared with the draft's compiled
automaton (automaton.py) on many trees.

Why: the paper must define the target languages without Python.  If the equations in the
paper and the compiled clause table disagreed on some tree, every test of the code would be
a test of a different object.  Nothing here is copied from automaton.py: statuses, labels,
IR, IR+ and every clause are taken from the text of Section 5.

usage:  paper_detector.py <draft dir>
The draft's folder is foreign code: it is appended to sys.path, never put first.
"""
import sys
import threading
from itertools import product
from random import Random


class Paper:
    """One machine, one mode.  move(q) is None at a halting control, else (pop side, delta)
    with delta(read symbol) = (written symbol, next control)."""

    def __init__(self, T, alphabet, blank, move, guarded):
        self.T, self.blank, self.move, self.guarded = T, blank, move, guarded
        self.tags = list(product(alphabet, 'LR', 'ELR'))      # (symbol, tail, other)
        self.stat = {0: (0, -1)}                              # node -> (arity, first-argument arity)
        self.memo = {}
        self.u = self.IR if guarded else (lambda n: True)
        self.v = self.IRplus if guarded else (lambda n: True)

    # ---- local state (Section 5, "Local state"); -1 stands for the bottom status
    def status(self, n):
        stat, node = self.stat, self.T.node
        if n in stat:
            return stat[n]
        stack = [n]
        while stack:
            x = stack[-1]
            if x in stat:
                stack.pop()
                continue
            l, r = node[x]
            if l not in stat or r not in stat:
                stack.extend(c for c in (l, r) if c not in stat)
                continue
            (al, fl), (ar, _) = stat[l], stat[r]
            a = al + 1 if al in (0, 1) and ar >= 0 else -1
            first = ar if a == 1 else fl if a == 2 else -1
            stat[x] = (a, first)
            stack.pop()
        return stat[n]

    def label(self, n):
        if n == 0:
            return '-'
        l, r = self.T.node[n]
        a, b = self.status(l)[0] < 0, self.status(r)[0] < 0
        return ('F' if b else 'L') if a else ('R' if b else '-')

    def IR(self, n):
        if n == 0:
            return False
        l, r = self.T.node[n]
        return self.status(l)[0] == 2 and self.status(r)[0] >= 0

    def IRplus(self, n):
        if not self.IR(n):
            return False
        l, r = self.T.node[n]
        return self.status(r)[0] == 2 and self.status(l)[1] in (0, 1) and self.status(r)[1] == 2

    # ---- clause notation
    def F(self, P, Q):
        return lambda n: self.label(n) == 'F' and P(self.T.node[n][0]) and Q(self.T.node[n][1])

    def R(self, P):
        return lambda n: self.label(n) == 'R' and P(self.T.node[n][1])

    def L(self, P):
        return lambda n: self.label(n) == 'L' and P(self.T.node[n][0])

    def f0(self, P):
        return self.F(P, self.u)

    def f1(self, P):
        return self.F(self.u, P)

    def bare(self, j, P):
        inner = self.F(P, self.u)
        for _ in range(j):
            inner = self.R(inner)
        return self.F(inner, self.v)

    def cell(self, j, P):
        b = self.bare(j, P)
        wrapped = self.R(b)
        return lambda n: b(n) or wrapped(n)

    def menu(self, i, P):
        route, j, size = [], i, len(self.tags)
        while size > 1:                                   # left half has floor(size/2) entries
            right = j >= size // 2
            route.append(right)
            if right:
                j, size = j - size // 2, size - size // 2
            else:
                size //= 2
        e = self.f0(self.R(self.L(P)))
        for right in reversed(route):
            e = self.f1(e) if right else self.f0(e)
        return self.f1(e)

    # ---- boundary, restart, search
    def cached(self, key, compute):
        if key not in self.memo:
            self.memo[key] = None                         # a cycle would show as None, there is none
            self.memo[key] = compute()
        return self.memo[key]

    def back(self, q, o):
        return lambda n: self.cached(('back', q, o, n), lambda: (
            self.go(q, o)(n) or self.R(self.f0(self.back(q, o)))(n)))

    def go(self, q, o):
        def compute(n):
            act = self.move(q)
            if act is None:
                return self.F(self.u, self.u)(n)
            d0 = 'R' if act[0] == o else 'L'
            return any(self.menu(i, self.seek(q, o, i, d0))(n)
                       for i, (w, t, a) in enumerate(self.tags) if t != d0)
        return lambda n: self.cached(('go', q, o, n), lambda: compute(n))

    def nxt(self, q, i, s):
        pop, delta = self.move(q)
        result = delta(s)
        if not result or result[0] != self.tags[i][0]:
            return None                                   # the write disagrees: no clause
        return self.R(self.f0(self.back(result[1], 'L' if pop == 'R' else 'R')))

    def seek(self, q, o, i, d):
        def compute(n):
            if self.R(self.fork(q, o, i, d))(n):
                return True
            if self.tags[i][2] == 'E':
                k = self.nxt(q, i, self.blank)
                if k is not None:
                    return self.f0(self.R(self.cell(i, k)))(n)
            return False
        return lambda n: self.cached(('seek', q, o, i, d, n), lambda: compute(n))

    def fork(self, q, o, i, d):
        def pred(n):
            if d == 'E':
                return self.f0(self.seek(q, o, i, 'E'))(n)
            if d == 'L':
                return any(self.F(self.seek(q, o, i, c), self.cell(j, self.u))(n)
                           for j, (s, b, c) in enumerate(self.tags))
            for j, (s, b, c) in enumerate(self.tags):
                if b == self.tags[i][2]:
                    k = self.nxt(q, i, s)
                    if k is not None and self.f1(self.cell(j, k))(n):
                        return True
            return False
        return pred

    def accepts(self, q0, root):
        return bool(self.go(q0, 'R')(root))


def main():
    draft = sys.argv[1]
    sys.path.append(draft)
    from automaton import Automaton
    from certificates import Builder, script_move
    from demo import addition, compile_tm
    from tape import catalogue, seed

    assert list(product('01', 'LR', 'ELR')) == list(catalogue('01'))
    tally = {}
    mismatches = []

    def compare(T, t, alphabet, blank, controls, move, q0, what):
        for guarded in (False, True):
            theirs = Automaton(alphabet, blank, controls, move, q0, guarded=guarded).accepts(T, t)
            mine = Paper(T, alphabet, blank, move, guarded).accepts(q0, t)
            key = (what, 'guarded' if guarded else 'plain', theirs)
            tally[key] = tally.get(key, 0) + 1
            if theirs != mine:
                mismatches.append((what, guarded, theirs, mine))

    def script_controls(q):
        return [q[j:] for j in range(len(q) + 1)] + ['loop']

    def variants(q):
        yield q
        for i, (d, w, s) in enumerate(q):
            yield q[:i] + ((d, w, str(1 - int(s))),) + q[i + 1:]

    def true_script(word, ops):
        stacks, q = {'L': [], 'R': list(reversed(word))}, ()
        for pop, w in ops:
            read = stacks[pop].pop() if stacks[pop] else '0'
            q += ((pop, w, read),)
            stacks['L' if pop == 'R' else 'R'].append(w)
        return q

    # 1. witnesses of all three-crossing scripts, true script and every single altered read
    actions = list(product('LR', '01'))
    witnesses = []
    for word in ('', '1', '01'):
        for ops in product(actions, repeat=3):
            q = true_script(word, ops)
            b = Builder('01', '0', word)
            b.run(q, script_move)
            witnesses.append((b, q))
            for k, alt in enumerate(variants(q)):
                compare(b.T, b.t, '01', '0', script_controls(alt), script_move, alt,
                        'witness, true script' if k == 0 else 'witness, altered read')

    # 2. the same witnesses after random further contractions at ANY address
    rng = Random(20261212)

    def random_step(b):
        T, path, x = b.T, (), b.t
        while True:
            l, r = T.node[x]
            redex = bool(l) and bool(T.node[l][0]) and T.node[T.node[l][0]][0] == 0
            inner = T.arity[l] == 2 and T.arity[r] >= 0
            options = [j for j, c in enumerate((l, r)) if T.arity[c] < 0]
            if redex and (not options or rng.randrange(3) == 0):
                b.fire(path, inner=inner)
                return
            step = rng.choice(options)
            path, x = path + (step,), T.node[x][step]

    for b, q in rng.sample(witnesses, 40):
        original = b.t
        for _ in range(3):
            b.t = original
            for _ in range(10):
                random_step(b)
                for k, alt in enumerate(variants(q)):
                    compare(b.T, b.t, '01', '0', script_controls(alt), script_move, alt,
                            'random reduct of a witness, true script' if k == 0
                            else 'random reduct of a witness, altered read')

    # 3. the outer-step example of Section 7 (plain accepts a false halt)
    b = Builder('01', '0', '1')
    y = b.entry((), b.reader.tags.index(('0', 'L', 'L')))
    cellpath = b.reader.at(b.reader.at(y, 'R')[1], 'F')[1]
    b.reader.at(b.reader.at(cellpath, 'F')[0], 'R')
    b.fire(cellpath, inner=False)
    p = cellpath + (0,)
    for lab, side in zip('RFRFRFRFF', '101010100'):
        p = b.reader.at(p, lab)[int(side)]
    q = (('R', '0', '0'),)
    compare(b.T, b.t, '01', '0', script_controls(q), script_move, q, 'outer-step example')

    # 4. complete parallel ticks of a start term, one-step machine
    table = {('q', '0'): ('0', 'R', 'halt', '0'), ('q', '1'): ('1', 'R', 'halt', '1')}
    controls, move = compile_tm(table)
    b = Builder('01', '0', '1')
    t = b.original
    for tick in range(31):
        compare(b.T, t, '01', '0', controls, move, ('q', 0), 'parallel tick')
        t = b.T.tick(t)

    # 5. the increment machine: start terms and witnesses
    controls, move = compile_tm(addition())
    for word in ('0', '11', '101'):
        b = Builder('01_', '_', word)
        compare(b.T, b.original, '01_', '_', controls, move, ('scan', 0), 'increment, start term')
        b.run(('scan', 0), move)
        compare(b.T, b.t, '01_', '_', controls, move, ('scan', 0), 'increment, witness')

    print('trees x machines compared in each mode, by kind and by the automaton\'s answer:')
    for key in sorted(tally):
        print('   %-46s %-8s automaton says %-5s : %d' % (key[0], key[1], key[2], tally[key]))
    print('comparisons: %d, mismatches between the paper\'s equations and the automaton: %d'
          % (sum(tally.values()), len(mismatches)))
    for m in mismatches[:10]:
        print('   MISMATCH', m)


if __name__ == '__main__':
    sys.setrecursionlimit(1000000)
    threading.stack_size(200 * 1024 * 1024)
    worker = threading.Thread(target=main)
    worker.start()
    worker.join()
