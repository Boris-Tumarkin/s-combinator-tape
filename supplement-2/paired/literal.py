"""Immutable binary S trees. Each step changes one occurrence in a zipper."""


class Literal:
    def __init__(self):
        self.index = {}
        self.raw = [None]       # S is tree number zero.
        self.arity = [0]        # -1 means that the tree is not normal.
        self.leaves = [1]
        self.steps = 0
        self.context = []
        self.G = self.m(0, 0)
        self.O = self.emit(self.m(self.G, self.G))

    def app(self, u, v):
        if (u, v) not in self.index:
            self.index[u, v] = len(self.raw)
            self.raw.append((u, v))
            self.leaves.append(self.leaves[u] + self.leaves[v])
            a = self.arity[u]
            self.arity.append(a+1 if a in (0, 1) and self.arity[v] >= 0 else -1)
        return self.index[u, v]

    def h(self, t):
        return self.app(0, t)

    def p(self, u, v):
        return self.app(self.h(u), v)

    def m(self, a, t):
        return self.p(self.h(a), self.h(t))

    def emit(self, a):
        return self.p(self.h(a), 0)

    def F(self, t):
        return self.p(self.G, self.h(t))

    def tower(self, n):
        t = 0
        for _ in range(n):
            t = self.h(t)
        return t

    def verify(self, f, z):
        assert self.raw[self.focus] == (f, z)
        assert self.arity[f] == 2 and self.arity[z] >= 0

    def contract(self, t):
        f, z = self.raw[t]
        assert self.arity[f] == 2 and self.arity[z] >= 0
        left, y = self.raw[f]
        s, x = self.raw[left]
        assert s == 0
        self.steps += 1
        return self.app(self.app(x, z), self.app(y, z))

    def follow(self, side):
        # Keep the unevaluated sibling in the context.
        children = self.raw[self.contract(self.focus)]
        self.context.append((side, children[1-side]))
        self.focus = children[side]

    def after(self, side):
        self.focus = self.contract(self.focus)
        self.follow(side)

    def path(self, f, target):
        todo = [(f, ())]
        seen = set()
        for q, prefix in todo:
            if q == target:
                return prefix
            if q in seen or self.arity[q] != 2:
                continue
            seen.add(q)
            left, y = self.raw[q]
            x = self.raw[left][1]
            todo.extend(((x, prefix+(0,)), (y, prefix+(1,))))
        return None

    def exposed(self, f, target):
        return self.path(f, target) is not None

    def pick(self, target):
        f, z = self.raw[self.focus]
        route = self.path(f, target)
        assert route is not None
        for side in route:
            self.follow(side)
        self.verify(target, z)

    def selfcheck(self, *targets):
        for operand in self.raw[self.focus]:
            assert all(self.exposed(operand, t) for t in targets)

    def open(self, z, t):
        self.verify(self.F(t), self.h(z))
        left, right = self.raw[self.contract(self.focus)]
        # Normalize G on [z] using the two literal contractions of Local §2.
        returned = self.contract(self.contract(left))
        self.focus = self.app(returned, right)
        self.follow(1)
        self.follow(0)
        d = self.p(t, self.h(z))
        self.verify(z, d)
        return d

    def rebuild(self):
        t = self.focus
        for side, sibling in reversed(self.context):
            t = self.app(sibling, t) if side else self.app(t, sibling)
        assert self.arity[t] == -1
        return t
