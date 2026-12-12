"""Build finite witnesses by literal S contraction. Only the independent
bottom-up test receives the resulting tree. The constructor may backtrack.
"""
from itertools import product
from star import Trees
from tape import Read, seed
from automaton import Automaton


class Builder:
    def __init__(self, alphabet, blank, word):
        self.T = Trees()
        self.t = self.original = seed(self.T, alphabet, word)
        self.moves = []
        self.reader = Read(self.expose, alphabet, blank)

    def at(self, path):
        t = self.t
        for bit in path:
            t = self.T.node[t][bit]
        return t

    def fire(self, path, inner=True):
        T, t = self.T, self.t
        ancestors = []
        for bit in path:
            ancestors.append((bit, T.node[t][1-bit]))
            t = T.node[t][bit]
        f, z = T.node[t]
        left, b = T.node[f]
        s, a = T.node[left]
        assert s == 0 and inner == (T.arity[f] == 2 and T.arity[z] >= 0)
        t = T.a(T.a(a, z), T.a(b, z))
        for bit, other in reversed(ancestors):
            t = T.a(other, t) if bit else T.a(t, other)
        self.t = t
        self.moves.append((path, inner))

    def expose(self, path):
        while True:
            t = self.at(path)
            assert self.T.arity[t] < 0
            label, _, _ = self.T.shape(t)
            if label == '-':
                self.fire(path)
            else:
                return label, path+(0,), path+(1,)

    def entry(self, v, i):
        # The only transient L occurs at J. Expose its left return explicitly.
        n = len(self.reader.tags)
        v = self.reader.at(v, 'F')[1]
        while n > 1:
            left, right = self.reader.at(v, 'F')
            if i < n//2:
                n, v = n//2, left
            else:
                n, i, v = n-n//2, i-n//2, right
        j = self.reader.at(v, 'F')[0]
        while self.expose(j)[0] == 'L':
            self.fire(j+(0,))
        l = self.reader.at(j, 'R')[1]
        return self.reader.at(l, 'L')[0]

    def run(self, initial, move, limit=100):
        v, orient, q = (), 'R', initial
        self.expose(v)
        for _ in range(limit):
            if move(q) is None:
                return self.t
            physical, rule = move(q)
            side = 'R' if physical == orient else 'L'
            before, length = self.t, len(self.moves)
            for i, (write, tail, other) in enumerate(self.reader.tags):
                if tail == side:
                    continue
                self.t = before
                del self.moves[length:]
                s, ptr, g = self.reader.seek(self.entry(v, i), side)
                w, new = rule(s)
                if (w, ptr) == (write, other):
                    q = new
                    v = self.reader.restart(g)
                    orient = 'R' if physical == 'L' else 'L'
                    break
            else:
                raise AssertionError('no compatible menu entry')
        raise RuntimeError('test length exceeded')

    def replay(self):
        final, moves = self.t, self.moves
        self.t, self.moves = self.original, []
        for p, inner in moves:
            self.fire(p, inner)
        assert self.t == final


def script_move(q):
    if q == ():
        return None
    if q == 'loop':
        return 'R', lambda s: ('0', 'loop')
    direction, w, required = q[0]
    return direction, lambda s: (w, q[1:] if s == required else 'loop')


def counterexample():
    # Reconstruct the reviewer's single non-innermost step on input 1.
    b = Builder('01', '0', '1')
    j = b.reader.tags.index(('0', 'L', 'L'))
    y = b.entry((), j)
    a = b.reader.at(y, 'R')[1]
    cell = b.reader.at(a, 'F')[1]
    tag = b.reader.at(cell, 'F')[0]
    b.reader.at(tag, 'R')
    b.fire(cell, inner=False)
    p = cell+(0,)
    for label, side in zip('RFRFRFRFF', '101010100'):
        p = b.reader.at(p, label)[int(side)]
    b.replay()
    q = (('R', '0', '0'),)
    ver = [Automaton('01', '0', [q, (), 'loop'], script_move, q, guarded=g)
           .accepts(b.T, b.t) for g in (False, True)]
    assert ver == [True, False]
    print('False halt after', len(b.moves)-1, 'inner and one outer contraction.')
    print('Original test and guarded test:', ver)


def scripts():
    # Complete enumeration of short legal write histories. Flip every read
    # individually and check that the same certificate no longer passes.
    actions = list(product('LR', '01'))
    def accepts(b, q):
        controls = [q[j:] for j in range(len(q)+1)] + ['loop']
        detector = Automaton('01', '0', controls, script_move, q, guarded=True)
        answer = detector.accepts(b.T, b.t)
        detector.delta.cache_clear()
        return answer
    positive = negative = 0
    for word in ('', '1', '01'):
        for ops in product(actions, repeat=3):
            stacks = {'L': [], 'R': list(reversed(word))}
            q = ()
            for pop, w in ops:
                read = stacks[pop].pop() if stacks[pop] else '0'
                q += ((pop, w, read),)
                stacks['L' if pop=='R' else 'R'].append(w)
            b = Builder('01', '0', word)
            b.run(q, script_move)
            b.replay()
            assert accepts(b, q)
            positive += 1
            for i, (d, w, s) in enumerate(q):
                wrong = q[:i]+((d, w, str(1-int(s))),)+q[i+1:]
                assert not accepts(b, wrong)
                negative += 1
    print(positive, 'positive witnesses and', negative, 'altered reads passed')


def outer_steps():
    """Try each non-innermost redex and keep rewriting after it.
    Two schedules exercise the changed subtree and the whole tree.
    These are finite adversarial examples, not exhaustive search.
    """
    from random import Random
    rng = Random(4837)
    trials = extra = further_outer = 0
    for word in ('', '1', '01'):
        for sides in ('LLL','RRR','RLR','RRL','LRL'):
            stacks = {'L': [], 'R': list(reversed(word))}
            q = ()
            for pop, w in zip(sides, '101'):
                read = stacks[pop].pop() if stacks[pop] else '0'
                q += ((pop, w, read),)
                stacks['L' if pop=='R' else 'R'].append(w)
            b = Builder('01', '0', word)
            original = b.run(q, script_move)
            T = b.T
            bad = []
            for i, (d,w,s) in enumerate(q):
                wrong = q[:i]+((d,w,str(1-int(s))),)+q[i+1:]
                qs = [wrong[k:] for k in range(4)] + ['loop']
                bad.append(Automaton('01','0',qs,script_move,wrong,guarded=True))
            todo = [(original, ())]
            while todo:
                t, path = todo.pop()
                if T.arity[t] >= 0:
                    continue
                f,z = T.node[t]
                todo.extend(((f,path+(0,)),(z,path+(1,))))
                if f and T.node[f][0] and T.node[T.node[f][0]][0]==0:
                    if T.arity[f] == 2 and T.arity[z] >= 0:
                        continue
                    b.t = original
                    b.fire(path,inner=False)
                    assert all(not a.accepts(T,b.t) for a in bad)
                    changed=b.t
                    for start in (path, ()):
                        b.t=changed
                        for _ in range(12):
                            # Random active descent. Stop at a non-innermost
                            # redex with probability 1/4 when available.
                            p=start
                            x=b.at(p)
                            if T.arity[x]>=0:break
                            while True:
                                l,r=T.node[x]
                                inner=T.arity[l]==2 and T.arity[r]>=0
                                redex=l and T.node[l][0] and T.node[T.node[l][0]][0]==0
                                if inner or (redex and rng.randrange(4)==0):break
                                step=rng.choice([j for j,c in enumerate((l,r)) if T.arity[c]<0])
                                p=p+(step,)
                                x=T.node[x][step]
                            b.fire(p,inner=inner)
                            further_outer+=int(not inner)
                            extra+=1
                            assert all(not a.accepts(T,b.t) for a in bad)
                    trials += 1
    assert trials
    print(trials, 'single outer mutations,', 3*trials, 'false histories rejected')
    print(extra, 'follow-up steps,',further_outer,'non-innermost,',3*extra,'false histories rejected')


def transducer():
    from demo import addition, compile_tm, decode
    table = addition()
    qs, move = compile_tm(table)
    detector = Automaton('01_', '_', qs, move, ('scan',0), guarded=True)
    for x in (0, 3, 5):
        b = Builder('01_', '_', bin(x)[2:])
        b.run(('scan',0),move)
        b.replay()
        assert detector.accepts(b.T,b.t)
        # The ordinary path reader is also valid on these innermost witnesses.
        assert decode(table,'scan','01_','_',b.T.shape,b.t)==(True,bin(x+1)[2:])
        print('Increment',x,'accepted after',len(b.moves),'individual steps')


if __name__ == '__main__':
    counterexample()
    scripts()
    outer_steps()
    transducer()
