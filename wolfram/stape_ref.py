"""Python mirror, function by function, of scomb/wl/STape.wl.

There is no Wolfram engine on this machine, so the Wolfram Language port cannot
be run here.  This file has the SAME algorithms with the same names, written so
that the port is a near mechanical transliteration.  It is checked against the
draft's own detector and against an ordinary Turing machine, and it prints the
numbers that STape.wl carries as its self-test.

usage: stape_ref.py <draft dir>
"""
import sys
import os
import threading

sys.setrecursionlimit(10 ** 7)
threading.stack_size(200 * 1024 * 1024)


class Early(Exception):
    pass


class W:
    # ------------------------------------------------------------ store (SReset, mk)
    def __init__(self):
        self.L = [None]
        self.R = [None]
        self.ar = [0]                      # 0, 1, 2 = normal with that many arguments; -1 = not normal
        self.idof = {}
        self.tickof = {}
        self.leafof = {0: 1}
        self.statedet = None
        self.states = [1]
        self.deltaof = {}
        self.fired = 0
        self.t = None
        self.depthof = [0]
        self.maxpath = 0
        self.rollback = False

    def mk(self, l, r):
        v = self.idof.get((l, r))
        if v is not None:
            return v
        al = self.ar[l]
        self.L.append(l)
        self.R.append(r)
        self.ar.append(al + 1 if al in (0, 1) and self.ar[r] >= 0 else -1)
        v = len(self.L) - 1
        self.idof[(l, r)] = v
        return v

    def contract(self, n):
        f, z = self.L[n], self.R[n]
        return self.mk(self.mk(self.R[self.L[f]], z), self.mk(self.R[f], z))

    def tick(self, n):
        v = self.tickof.get(n)
        if v is None:
            if self.ar[n] >= 0:
                v = n
            elif self.ar[self.L[n]] == 2 and self.ar[self.R[n]] >= 0:
                v = self.contract(n)
            else:
                v = self.mk(self.tick(self.L[n]), self.tick(self.R[n]))
            self.tickof[n] = v
        return v

    def leaves(self, n):
        """Leaf count, filled in id order (no recursion)."""
        for v in range(len(self.leafof), len(self.L)):
            self.leafof[v] = self.leafof[self.L[v]] + self.leafof[self.R[v]]
        return self.leafof[n]

    def depth(self, n):
        """Height of the term tree, filled in id order (no recursion)."""
        for v in range(len(self.depthof), len(self.L)):
            self.depthof.append(1 + max(self.depthof[self.L[v]], self.depthof[self.R[v]]))
        return self.depthof[n]

    def label(self, n):
        if n == 0:
            return '-'
        ln = self.ar[self.L[n]] >= 0
        rn = self.ar[self.R[n]] >= 0
        return '-' if ln and rn else 'R' if ln else 'L' if rn else 'F'

    # ------------------------------------------------------------ values (section 3 of the draft)
    def box(self, u):
        return self.mk(0, u)

    def pair(self, u, v):
        return self.mk(self.mk(0, u), v)

    def dwrap(self, v):
        return self.pair(0, v)

    @staticmethod
    def tagList(alphabet):
        return [(a, t, o) for a in alphabet for t in 'LR' for o in 'ELR']

    def library(self, alphabet):
        g = self.pair(self.box(0), self.box(0))
        b = self.pair(self.box(0), 0)
        tags = self.tagList(alphabet)
        m = len(tags)
        iv = [self.pair(g, g)]
        for _ in range(m - 1):
            iv.append(self.dwrap(iv[-1]))
        ks = [self.pair(self.box(self.pair(b, self.box(self.box(i)))), 0) for i in iv]

        def menu(lst):
            if len(lst) == 1:
                return lst[0]
            h = len(lst) // 2
            return self.pair(menu(lst[:h]), menu(lst[h:]))
        return {'P': self.pair(g, menu(ks)), 'I': iv, 'tags': tags, 'alphabet': alphabet}

    def encode(self, lib, word):
        x = lib['P']
        for sym in reversed(word):
            i = lib['tags'].index((sym, 'R', 'E'))
            x = self.dwrap(self.pair(lib['P'], self.pair(self.box(lib['I'][i]), self.box(x))))
        return self.mk(lib['P'], x)

    # ------------------------------------------------------------ detector (automaton.py of the draft)
    def detector(self, alphabet, blank, controls, move, start, guarded=False):
        """guarded=False: the detector of section 5 (innermost evaluation).
        guarded=True: the detector of section 7 (any reduction order): every fork arm that is
        not read must be an untouched innermost redex, the unread arm of a cell a stricter one."""
        bits = {'true': 0}
        rules = {}
        tags = self.tagList(alphabet)
        m = len(tags)

        def new(key):
            if key not in bits:
                bits[key] = len(bits)
            return bits[key]

        redex = special = 0
        if guarded:
            redex = new(('innermost',))
            special = new(('cell-witness',))

        def put(k, lab, l, r):
            if guarded and lab == 'F':
                l = l or redex
                r = r or redex
            rules[(k, lab, l, r)] = True

        def up(lab, child, right):
            v = new(('up', lab, child, right))
            if right:
                put(v, lab, 0, child)
            else:
                put(v, lab, child, 0)
            return v

        def cell(i, target):
            a1 = up('F', target, False)
            for _ in range(i):
                a1 = up('R', a1, True)
            b1 = new(('bare', i, target))
            put(b1, 'F', a1, special)
            c1 = new(('cell', i, target))
            put(c1, 'F', a1, special)
            put(c1, 'R', 0, b1)
            return c1

        def go(q, o):
            return new(('go', q, o))

        def back(q, o):
            return new(('back', q, o))
        start_bit = go(start, 'R')
        for q in controls:
            for o in 'LR':
                root = go(q, o)
                resume = back(q, o)
                put(resume, 'R', 0, up('F', resume, False))
                act = move(q)
                if act is None:
                    put(root, 'F', 0, 0)
                    put(resume, 'F', 0, 0)
                    continue
                physical, rule = act
                side = 'R' if physical == o else 'L'
                dest = 'L' if physical == 'R' else 'R'
                for i in range(m):
                    w, tail, other = tags[i]
                    if tail == side:
                        continue
                    seek = {d: new(('seek', q, o, i, d)) for d in 'LRE'}
                    for d in 'LRE':
                        fork = new(('fork', q, o, i, d))
                        put(seek[d], 'R', 0, fork)
                        if d == 'E':
                            put(fork, 'F', seek['E'], 0)
                        for j in range(m):
                            symbol, ptr, alt = tags[j]
                            if d == 'L':
                                put(fork, 'F', seek[alt], cell(j, 0))
                            if d == 'R' and ptr == other:
                                act2 = rule(symbol)
                                if act2 is not None and act2[0] == w:
                                    g = up('R', up('F', back(act2[1], dest), False), True)
                                    put(fork, 'F', 0, cell(j, g))
                        miss = rule(blank)
                        if other == 'E' and miss is not None and miss[0] == w:
                            g = up('R', up('F', back(miss[1], dest), False), True)
                            put(seek[d], 'F', up('R', cell(i, g), True), 0)
                    a = up('F', up('R', up('L', seek[side], False), True), False)
                    jj, size, route = i, m, []
                    while size > 1:
                        route.append(jj >= size // 2)
                        if route[-1]:
                            jj = jj - size // 2
                            size = size - size // 2
                        else:
                            size = size // 2
                    for right in reversed(route):
                        a = up('F', a, right)
                    put(root, 'F', 0, a)
                    put(resume, 'F', 0, a)
        bylabel = {'F': [], 'R': [], 'L': []}
        for k, lab, l, r in rules:
            bylabel[lab].append((1 << k, 1 << l, 1 << r))
        return {'bits': bits, 'rules': list(rules), 'start': start_bit, 'bylabel': bylabel,
                'guarded': guarded, 'redex': redex, 'special': special}

    def delta(self, det, lab, left, right):
        key = (lab, left, right)
        v = self.deltaof.get(key)
        if v is None:
            v = 1
            for k, l, r in det['bylabel'][lab]:
                if left & l and right & r:
                    v |= k
            self.deltaof[key] = v
        return v

    def detect(self, det, n):
        """The automaton run, bottom-up.  Children always have smaller ids than their
        parent, so one pass over the store in id order is a bottom-up pass; no recursion."""
        if self.statedet is not det:
            self.statedet, self.states, self.deltaof = det, [1], {}
        for v in range(len(self.states), len(self.L)):
            lab = self.label(v)
            if lab != '-':
                st = self.delta(det, lab, self.states[self.L[v]], self.states[self.R[v]])
            else:
                st = 1
                f, z = self.L[v], self.R[v]
                if det['guarded'] and self.ar[f] == 2 and self.ar[z] >= 0:        # innermost redex
                    st |= 1 << det['redex']
                    if (self.ar[self.R[self.L[f]]] in (0, 1) and self.ar[z] == 2
                            and self.ar[self.R[self.L[z]]] == 2):
                        st |= 1 << det['special']
            self.states.append(st)
        return bool(self.states[n] >> det['start'] & 1)

    # ------------------------------------------------------------ passive reader (tape.py of the draft)
    def at(self, v, k):
        if v != 0 and self.label(v) == k:
            return self.L[v], self.R[v]
        raise Early

    def menuPath(self, v, i0, m):
        i, size = i0, m
        x = self.at(v, 'F')[1]
        while size > 1:
            lr = self.at(x, 'F')
            if i < size // 2:
                x = lr[0]
                size = size // 2
            else:
                x = lr[1]
                i = i - size // 2
                size = size - size // 2
        x = self.at(x, 'F')[0]
        x = self.at(x, 'R')[1]
        return self.at(x, 'L')[0]

    def readCell(self, v0, m):
        v, j, result = v0, 0, None
        if self.label(v) == 'R':
            v = self.at(v, 'R')[1]
        v = self.at(v, 'F')[0]
        while result is None and j < m:
            if self.label(v) == 'F':
                result = (j, self.at(v, 'F')[0])
            else:
                v = self.at(v, 'R')[1]
                j += 1
        if result is None:
            raise Early
        return result

    def seekTop(self, v0, side0, tags, blank):
        v, side, found = v0, side0, None
        while found is None and self.label(v) != 'F':
            a = self.at(v, 'R')[1]
            lr = self.at(a, 'F')
            if side != 'E':
                cellRes = self.readCell(lr[1], len(tags))
                tag = tags[cellRes[0]]
                if side == 'R':
                    found = (tag[0], tag[1], cellRes[1])
                else:
                    side = tag[2]
            if found is None:
                v = lr[0]
        if found is not None:
            return found
        g = self.at(v, 'F')[0]
        w = self.at(g, 'R')[1]
        return blank, 'E', self.readCell(w, len(tags))[1]

    def restartPath(self, g):
        a = self.at(g, 'R')[1]
        v = self.at(a, 'F')[0]
        while self.label(v) != 'F':
            v = self.at(v, 'R')[1]
            v = self.at(v, 'F')[0]
        return v

    def crossingStep(self, v, side, rule, tags, blank):
        result, i, m = None, 0, len(tags)
        while result is None and i < m:
            w, tail, other = tags[i]
            if tail != side:
                try:
                    x = self.menuPath(v, i, m)
                    s, nextptr, g = self.seekTop(x, side, tags, blank)
                    action = rule(s)
                    if not (nextptr != other or action is None or action[0] != w):
                        result = (self.restartPath(g), s, action[1])
                except Early:
                    pass
            i += 1
        return result

    def readTrace(self, v0, control0, move, tags, blank, limit):
        v, control, orient, out, done = v0, control0, 'R', [], False
        while not done and len(out) < limit:
            command = move(control)
            if command is None:
                done = True
            else:
                physical, rule = command
                side = 'R' if physical == orient else 'L'
                ans = self.crossingStep(v, side, rule, tags, blank)
                if ans is None:
                    done = True
                else:
                    v, s, control = ans
                    out.append((s, control))
                    orient = 'L' if physical == 'R' else 'R'
        return out, v, control

    # ------------------------------------------------------------ directed innermost evaluation
    def subAt(self, t, path):
        for step in path:
            t = self.L[t] if step == 1 else self.R[t]
        return t

    def replaceAt(self, t, path, new):
        if not path:
            return new
        if path[0] == 1:
            return self.mk(self.replaceAt(self.L[t], path[1:], new), self.R[t])
        return self.mk(self.L[t], self.replaceAt(self.R[t], path[1:], new))

    def innermostPath(self, x0):
        x, p = x0, []
        while True:
            if self.ar[self.L[x]] < 0:
                p.append(1)
                x = self.L[x]
            elif self.ar[self.R[x]] < 0:
                p.append(2)
                x = self.R[x]
            else:
                break
        return p

    def labelAt(self, path):
        return self.label(self.subAt(self.t, path))

    def fireAt(self, path):
        self.t = self.replaceAt(self.t, path, self.contract(self.subAt(self.t, path)))
        self.fired += 1
        self.maxpath = max(self.maxpath, len(path))

    def expectAt(self, path, lab):
        ok, tries = False, 0
        while not ok:
            x = self.subAt(self.t, path)
            if x == 0 or self.ar[x] >= 0:
                raise Early
            cur = self.label(x)
            if cur == lab:
                ok = True
            elif cur == '-':
                self.fireAt(path)
            elif cur == 'L' and lab == 'R':
                self.fireAt(list(path) + [1] + self.innermostPath(self.L[x]))
            else:
                raise Early
            tries += 1
            if tries > 40:
                raise Early

    def settleAt(self, path):
        k = 0
        while k < 4:
            x = self.subAt(self.t, path)
            if x == 0 or self.ar[x] >= 0 or self.label(x) != '-':
                break
            self.fireAt(path)
            k += 1

    def devMenu(self, path0, i0, m):
        p, i, size = list(path0), i0, m
        self.expectAt(p, 'F')
        p = p + [2]
        while size > 1:
            self.expectAt(p, 'F')
            if i < size // 2:
                p = p + [1]
                size = size // 2
            else:
                p = p + [2]
                i = i - size // 2
                size = size - size // 2
        self.expectAt(p, 'F')
        p = p + [1]
        self.expectAt(p, 'R')
        p = p + [2]
        self.expectAt(p, 'L')
        return p + [1]

    def devCell(self, path0, m):
        p, j, result = list(path0), 0, None
        self.settleAt(p)
        if self.labelAt(p) == 'R':
            p = p + [2]
            self.settleAt(p)
        self.expectAt(p, 'F')
        p = p + [1]
        while result is None and j < m:
            self.settleAt(p)
            if self.labelAt(p) == 'F':
                result = (j, p + [1])
            else:
                self.expectAt(p, 'R')
                p = p + [2]
                j += 1
        if result is None:
            raise Early
        return result

    def devSeek(self, path0, side0, tags, blank):
        p, side, found = list(path0), side0, None
        while found is None:
            self.settleAt(p)
            if self.labelAt(p) == 'F':
                break
            self.expectAt(p, 'R')
            a = p + [2]
            self.expectAt(a, 'F')
            if side != 'E':
                cellRes = self.devCell(a + [2], len(tags))
                tag = tags[cellRes[0]]
                if side == 'R':
                    found = (tag[0], tag[1], cellRes[1])
                else:
                    side = tag[2]
            if found is None:
                p = a + [1]
        if found is not None:
            return found
        g = p + [1]
        self.expectAt(g, 'R')
        return blank, 'E', self.devCell(g + [2], len(tags))[1]

    def devRestart(self, g):
        self.expectAt(g, 'R')
        self.expectAt(g + [2], 'F')
        v = g + [2, 1]
        while True:
            self.settleAt(v)
            if self.labelAt(v) == 'F':
                break
            self.expectAt(v, 'R')
            self.expectAt(v + [2], 'F')
            v = v + [2, 1]
        return v

    def devCrossing(self, side, rule, tags, blank):
        m = len(tags)
        t = 'L' if side == 'R' else 'R'
        cands = [i for i in range(m) if tags[i][1] != side]
        probe = cands[0]
        t0, fired0 = self.t, self.fired
        x = self.devMenu([], probe, m)
        s, ptr, g = self.devSeek(x, side, tags, blank)
        action = rule(s)
        if action is None:
            raise Early
        i = tags.index((action[0], t, ptr))
        if i != probe:
            if self.rollback:                  # a witness keeps only the compatible menu entry
                self.t, self.fired = t0, fired0
            x = self.devMenu([], i, m)
            s, ptr, g = self.devSeek(x, side, tags, blank)
        return self.devRestart(g), s, action[1]

    def directedRun(self, start, control0, move, tags, blank, limit):
        """Innermost contractions only, fired where the reader needs them.  The result is
        an innermost reduct of the start term (an unfair one)."""
        self.fired = 0
        v, control, orient, stack, trace, done = start, control0, 'R', [], [], False
        while not done and len(trace) < limit:
            command = move(control)
            self.t = v
            if command is None:
                try:
                    self.expectAt([], 'F')
                except Early:
                    pass
                v = self.t
                done = True
            else:
                physical, rule = command
                side = 'R' if physical == orient else 'L'
                try:
                    res = self.devCrossing(side, rule, tags, blank)
                except Early:
                    res = None
                if res is None:
                    v = self.t
                    done = True
                else:
                    stack.append((self.t, res[0]))
                    trace.append((res[1], res[2]))
                    v = self.subAt(self.t, res[0])
                    control = res[2]
                    orient = 'L' if physical == 'R' else 'R'
        result = v
        for tree, path in reversed(stack):
            result = self.replaceAt(tree, path, result)
        return {'tree': result, 'trace': trace, 'contractions': self.fired}


    def witnessRun(self, start, control0, move, tags, blank, limit):
        """As directedRun, but a menu entry that was tried and found incompatible is undone, so
        every unread fork arm stays an untouched redex (the witness of section 7.5)."""
        self.rollback = True
        try:
            return self.directedRun(start, control0, move, tags, blank, limit)
        finally:
            self.rollback = False


# ---------------------------------------------------------------- script machines and the outer-step example
def scriptMove(q):
    """A script is a tuple of crossings (side to pop, symbol to write, symbol that must be read).
    It halts when the script is used up; a wrong read sends it to a control that never halts."""
    if q == ():
        return None
    if q == 'loop':
        return 'R', (lambda sym: ('0', 'loop'))
    side, write, need = q[0]
    return side, (lambda sym: (write, q[1:] if sym == need else 'loop'))


def outerStepExample():
    """Input 1, blank 0.  The script 'pop right, write 0, read 0' is false (the first read is 1).
    Innermost steps, then ONE contraction whose last operand is not normal, then innermost steps."""
    w = W()
    alpha = ['0', '1']
    lib = w.library(alpha)
    tags = lib['tags']
    w.t = w.encode(lib, '1')
    w.fired = 0
    x = w.devMenu([], tags.index(('0', 'L', 'L')), len(tags))
    w.expectAt(x, 'R')
    fork = x + [2]
    w.expectAt(fork, 'F')
    cellp = fork + [2]
    w.expectAt(cellp, 'F')
    w.expectAt(cellp + [1], 'R')
    inner = w.fired
    w.fireAt(cellp)                            # the one step that is not innermost
    p = cellp + [1]
    for lab, side in zip('RFRFRFRFF', '101010100'):
        w.expectAt(p, lab)
        p = p + [2 if side == '1' else 1]
    q = (('R', '0', '0'),)
    controls = [q, (), 'loop']
    plain = w.detector(alpha, '0', controls, scriptMove, q)
    guard = w.detector(alpha, '0', controls, scriptMove, q, guarded=True)
    return {'plain': w.detect(plain, w.t), 'guarded': w.detect(guard, w.t),
            'innerBefore': inner, 'contractions': w.fired, 'leaves': w.leaves(w.t)}


# ---------------------------------------------------------------- Turing machines (section 1 of the draft)
def turingCompile(table):
    """table[(state, symbol)] = (write, 'L' or 'R', next state, output string)."""
    live = sorted({q for q, _ in table})
    states = sorted(set(live) | {v[2] for v in table.values()})
    controls = [(q, j) for q in states for j in range(3)]

    def move(c):
        q, j = c
        if j > 0:
            return 'L', (lambda sym: (sym, (q, j - 1)))
        if q not in live:
            return None
        return 'R', (lambda sym: (table[q, sym][0], (table[q, sym][2], 2 if table[q, sym][1] == 'L' else 0)))
    return controls, move


def decodeOutput(table, q0, trace):
    state, out = (q0, 0), ''
    for s, nxt in trace:
        if state[1] == 0:
            out += table[state[0], s][3]
        state = nxt
    return out


def increment():
    t = {}
    for s in '01':
        t['scan', s] = (s, 'R', 'scan', '')
    t['scan', '_'] = ('_', 'L', 'carry', '')
    t['carry', '1'] = ('0', 'L', 'carry', '')
    for s in '0_':
        t['carry', s] = ('1', 'L', 'home', '')
    for s in '01':
        t['home', s] = (s, 'L', 'home', '')
    t['home', '_'] = ('_', 'R', 'print', '')
    for s in '01':
        t['print', s] = (s, 'R', 'print', s)
    t['print', '_'] = ('_', 'R', 'halt', '')
    return t


def oneStep():
    """Reads one square, writes it back, moves right, halts."""
    return {('q', s): (s, 'R', 'halt', s) for s in '01'}


def tm_ref(table, q, word, blank, limit):
    tape, pos, out = dict(enumerate(word)), 0, ''
    live = {s for s, _ in table}
    for _ in range(limit):
        if q not in live:
            return True, out
        w, d, q2, o = table[q, tape.get(pos, blank)]
        out += o
        tape[pos] = w
        pos += 1 if d == 'R' else -1
        q = q2
    return q not in live, out


# ---------------------------------------------------------------- checks and the numbers for STape.wl
def main():
    sys.path.append(sys.argv[1])           # the draft's folder, appended
    from automaton import Automaton        # the draft's detector, used here only to compare
    w = W()
    alpha3 = ['0', '1', '_']
    lib = w.library(alpha3)
    print('V1 tags %d, leaves(P) %d, leaves(E("")) %d, leaves(E("101")) %d'
          % (len(lib['tags']), w.leaves(lib['P']), w.leaves(w.encode(lib, '')), w.leaves(w.encode(lib, '101'))))

    table = increment()
    controls, move = turingCompile(table)
    det = w.detector(alpha3, '_', controls, move, ('scan', 0))
    theirs = Automaton('01_', '_', controls, move, ('scan', 0))
    # revision 3 of the draft renamed one family of flags, so compare the clauses and the count
    same = set(det['rules']) == theirs.rules and len(det['bits']) == len(theirs.bits)
    print('V3 increment machine: detector bits %d, clauses %d; identical to the draft\'s automaton: %s'
          % (len(det['bits']), len(det['rules']), same))
    assert same

    class View:                            # lets the draft's accepts() read this store
        pass
    rows = []
    for n in (0, 1, 2, 3, 5, 7, 11, 42):
        word = bin(n)[2:]
        start = w.encode(lib, word)
        run = w.directedRun(start, ('scan', 0), move, lib['tags'], '_', 10 ** 6)
        tree = run['tree']
        out = decodeOutput(table, 'scan', run['trace'])
        acc = w.detect(det, tree)
        passive, vend, last = w.readTrace(tree, ('scan', 0), move, lib['tags'], '_', 10 ** 6)
        View.node = [None] + list(zip(w.L[1:], w.R[1:]))
        acc_theirs = theirs.accepts(View, tree)
        ref_halt, ref_out = tm_ref(table, 'scan', word, '_', 10 ** 5)
        assert acc and acc_theirs and passive == run['trace'] and move(last) is None
        assert w.label(vend) == 'F'        # what SReadTrace reports as "halted"
        assert ref_halt and out == ref_out == bin(n + 1)[2:], (word, out, ref_out)
        assert not w.detect(det, start)
        rows.append((word, out, len(run['trace']), run['contractions'], w.leaves(tree),
                     w.depth(tree), len(w.L)))
    print('V4 increment, directed innermost runs (word, output, crossings, contractions, leaves of the '
          'final tree, height of the final tree, distinct nodes in the store so far):')
    for r in rows:
        print('   ', r)
    print('V4 longest path handed to replaceAt: %d' % w.maxpath)

    # the guarded detector of section 7 on witnesses built with rollback
    det_g = w.detector(alpha3, '_', controls, move, ('scan', 0), guarded=True)
    theirs_g = Automaton('01_', '_', controls, move, ('scan', 0), guarded=True)
    same_g = set(det_g['rules']) == theirs_g.rules and len(det_g['bits']) == len(theirs_g.bits)
    print('V6 guarded increment detector: bits %d, clauses %d; identical to the draft\'s guarded automaton: %s'
          % (len(det_g['bits']), len(det_g['rules']), same_g))
    assert same_g
    wit = []
    for n in (0, 1, 3, 5):
        word = bin(n)[2:]
        start = w.encode(lib, word)
        plain_tree = w.directedRun(start, ('scan', 0), move, lib['tags'], '_', 10 ** 6)['tree']
        run = w.witnessRun(start, ('scan', 0), move, lib['tags'], '_', 10 ** 6)
        wit.append((word, run, plain_tree))
    rows6 = []
    for word, run, plain_tree in wit:
        tree = run['tree']
        View.node = [None] + list(zip(w.L[1:], w.R[1:]))
        assert theirs_g.accepts(View, tree)
        rows6.append([word, decodeOutput(table, 'scan', run['trace']), len(run['trace']), run['contractions'],
                      w.leaves(tree), w.detect(det_g, tree), w.detect(det_g, plain_tree),
                      w.detect(det_g, w.encode(lib, word))])
    for row, (word, run, plain_tree) in zip(rows6, wit):
        row.append(w.detect(det, run['tree']))
    print('V6 witnesses (word, output, crossings, contractions, leaves, guarded accepts witness, guarded accepts '
          'the run with probes left in, guarded accepts the start term, plain accepts witness):')
    for r in rows6:
        print('   ', tuple(r))
    print('V7 outer-step example:', outerStepExample())

    # parallel innermost ticks on a small case
    w2 = W()
    alpha2 = ['0', '1']
    lib2 = w2.library(alpha2)
    c2, m2 = turingCompile(oneStep())
    det2 = w2.detector(alpha2, '0', c2, m2, ('q', 0))
    t = w2.encode(lib2, '1')
    counts, first = [], None
    for n in range(0, 34):
        counts.append(w2.leaves(t))
        if first is None and w2.detect(det2, t):
            first = n
            tr, vend2, last2 = w2.readTrace(t, ('q', 0), m2, lib2['tags'], '0', 10)
            assert w2.label(vend2) == 'F' and m2(last2) is None
            print('V5 height of the tick-%d tree: %d' % (n, w2.depth(t)))
            print('V5 parallel innermost ticks, alphabet 01, word "1", one-step machine: detector first accepts at '
                  'tick %d; trace %s; output %r; distinct nodes %d'
                  % (n, tr, decodeOutput(oneStep(), 'q', tr), len(w2.L)))
            break
        t = w2.tick(t)
    print('V2 leaves of E("1") over alphabet 01 after ticks 0..%d: %s' % (len(counts) - 1, counts))
    print('V5 detector for the one-step machine: bits %d, clauses %d' % (len(det2['bits']), len(det2['rules'])))


if __name__ == '__main__':
    th = threading.Thread(target=main)
    th.start()
    th.join()
