"""A guarded reserve, exact data writes and a terminal test on pure S trees."""
from literal import Literal


class Supply(Literal):
    def power(self, op, n, t):
        for _ in range(n):
            t = op(t)
        return t

    def V(self, t):
        return self.m(self.O, t)

    def marked(self, t):
        return self.m(self.marker, t)

    def signs(self, w, t):
        for a in reversed(w):
            t = {"+": self.V, "-": self.F, "m": self.marked}[a](t)
        return t

    def compile(self, w):
        k = self.G
        for c in w:
            k = self.emit(self.m(k, c))
        return k

    def instructions(self, w):
        codes = {"+": self.h(self.O), "-": self.G, "m": self.h(self.marker)}
        return [codes[a] for a in w]

    def run_compiler(self, c):
        self.verify(self.compile(c), self.raw[self.focus][1])
        t = self.raw[self.focus][1]
        for u in reversed(c):
            self.after(0)
            self.after(0)
            t = self.p(u, self.h(t))
        self.verify(self.G, t)
        self.after(1)
        self.selfcheck(t)
        return t

    def __init__(self, k=8, words=("--------+-+--", "--------++---"),
                 terminal="--------", launch="++---------------", d=None):
        super().__init__()
        assert k >= 2
        assert all(w.startswith("-"*k) and w.endswith("-") and set(w) <= set("+-m")
                   for w in (*words, terminal))
        self.k, self.d = k, k-5 if d is None else d
        assert self.d >= 2
        self.B, self.tag = (self.p(self.O, self.tower(i)) for i in (9, 8))
        self.marker = self.p(self.O, self.tower(10))
        self.words, self.launch = words, launch
        self.codes = [self.instructions("+"*(w.count("-")+self.d+2) + "-" + w)
                      for w in words] + [self.instructions(launch)]
        self.writers = list(map(self.compile, self.codes))
        self.L = self.writers[0]
        for t in self.writers[1:]:
            self.L = self.p(self.L, t)
        self.code = self.instructions("+"*(self.d+1)+"-") + [self.h(self.L)] + [self.G]*self.d
        self.H = self.m(self.compile(self.code), self.tag)
        self.end = self.signs(terminal, self.B)
        self.start = self.V(self.F(self.end))
        self.base = self.p(self.H, self.p(self.O, self.start))
        self.seed = self.focus = self.app(self.G, self.base)
        self.after(1)
        self.selfcheck(self.H, self.start, self.O)
        self.reserves, self.cells = [], [self.end]

    def guard(self, z):
        return self.power(self.F, self.d, z)

    def raw_successor(self, x):
        # Right, left, right in the unparsed application tree.
        return self.raw[self.raw[self.raw[x][1]][0]][1]

    def peel(self, t):
        for _ in range(2):
            self.pick(t)
            self.after(1)

    def request(self, v=None):
        if v is not None:
            self.pick(v)
            self.after(0)
        self.pick(self.O)
        self.after(1)

    def consume(self, t, v):
        """Open F(t) with v, use the second branch of v, return its real tail."""
        self.request(v)
        self.pick(self.F(t))
        br = self.raw[self.focus][1]
        d = self.open(self.raw[br][1], t)
        self.pick(v)
        tail = self.raw[self.raw[v][1]][1]
        assert v == self.V(tail)
        self.after(1)
        self.verify(d, self.p(tail, d))
        return tail

    def restore(self, t):
        if self.exposed(t, self.G):
            self.pick(self.G)
            self.after(1)
        elif self.exposed(t, self.H):
            self.pick(self.H)
            self.after(1)
        else:
            self.peel(t)

    def grow(self):
        self.pick(self.H)
        z = self.p(self.tag, self.raw[self.focus][1])
        self.after(0)
        T = self.m(self.L, self.guard(z))
        R = self.F(T)
        v = self.run_compiler(self.code)
        assert v == self.power(self.V, self.d+1, R)
        for i in reversed(range(1, self.d+2)):
            self.peel(self.power(self.V, i, R))
        self.selfcheck(R, v)
        v = self.consume(T, v)
        self.restore(T)
        self.selfcheck(T, self.guard(z), v)
        for i in reversed(range(self.d)):
            t = self.power(self.F, i, z)
            v = self.consume(t, v)
            self.restore(t)
            self.selfcheck(t, v)
        assert v == R
        self.reserves.append((z, T, R))
        self.selfcheck(self.H, self.start, self.O, *(r for _, _, r in self.reserves))

    def deliver(self, v, body):
        """Use one reserve and give L just a guard and this body."""
        z, T, R = self.reserves.pop()
        self.selfcheck(v, R)
        assert self.consume(T, v) == self.F(body)
        self.restore(T)
        self.selfcheck(T, self.F(body))
        self.pick(T)
        self.after(0)
        self.pick(self.writers[0])
        self.after(1)
        self.pick(self.F(body))
        br = self.raw[self.focus][1]
        d = self.open(self.raw[br][1], body)
        self.pick(T)
        self.after(0)
        x = self.p(self.guard(z), d)
        self.verify(self.L, x)
        assert self.exposed(x, body)
        assert self.raw_successor(x) == body
        assert not self.exposed(x, self.H) and not self.exposed(x, T)
        assert all(not self.exposed(x, q) for q in self.cells if q != body)
        self.x, self.z = x, z

    def deposit(self, j):
        x, w = self.x, self.words[j]
        self.pick(self.writers[j])
        v = self.run_compiler(self.codes[j])
        body = self.signs(w, x)
        f = self.F(body)
        h = w.count("-")+self.d+2
        assert v == self.power(self.V, h, f)
        for i in reversed(range(1, h+1)):
            self.peel(self.power(self.V, i, f))
        self.selfcheck(f, v)
        for i, sign in enumerate("-"+w):
            t = self.signs(w[i:], x)
            if sign != "-":
                self.peel(self.signs(sign, t))
            else:
                v = self.consume(t, v)
                self.restore(t)
            self.selfcheck(t, v)
        assert v == self.power(self.V, self.d+1, f)
        self.selfcheck(v, self.guard(self.z), self.cells[-1])
        self.cells.append(body)
        return v, body

    def write(self, j):
        v, body = self.deposit(j)
        for i in reversed(range(self.d)):
            t = self.power(self.F, i, self.z)
            v = self.consume(t, v)
            self.restore(t)
            self.selfcheck(t, v)
        assert v == self.V(self.F(body))
        self.deliver(v, body)

    def history(self, n):
        for _ in range(n+1):
            self.grow()
        self.deliver(self.start, self.end)
        for i in range(n):
            self.write((i ^ (i >> 1)) % len(self.words))
        assert not self.reserves
        self.pick(self.writers[-1])
        assert self.run_compiler(self.codes[-1]) == self.signs(self.launch, self.x)
        self.rebuild()
        print(n, "writes, guard", self.d, "steps", self.steps)

    def terminal_test(self):
        # The test terminal is deliberately too short to be secure.
        self.grow()
        self.deliver(self.start, self.end)
        assert self.words == ("---+++++m--",) and self.k == 3
        x = self.x
        self.pick(self.writers[0])
        v = self.run_compiler(self.codes[0])
        m = self.marked(self.F(self.F(x)))
        segment = self.power(self.V, 5, m)
        f = self.power(self.F, 4, segment)
        for i in reversed(range(1, self.d+8)):
            self.peel(self.power(self.V, i, f))
        for i in reversed(range(4)):
            t = self.power(self.F, i, segment)
            v = self.consume(t, v)
            self.restore(t)
        for i in reversed(range(6)):
            self.peel(self.power(self.V, i, m))
        v = self.power(self.V, 4, m)
        for t in (self.F(x), x):
            v = self.consume(t, v)
            self.restore(t)
        for i in reversed(range(1, self.k)):
            t = self.power(self.F, i, self.B)
            v = self.consume(t, v)
            self.restore(t)
        assert v == m
        self.pick(v)
        self.after(0)
        self.pick(self.marker)
        self.follow(0)
        self.pick(self.O)
        self.after(1)
        self.pick(self.F(self.B))
        br = self.raw[self.focus][1]
        d = self.open(self.raw[br][1], self.B)
        self.pick(v)
        self.verify(v, d)
        self.rebuild()
        print("short terminal reached with the marked partner in", self.steps, "steps")


if __name__ == "__main__":
    for n in (0, 1, 4, 16, 64):
        Supply().history(n)
    Supply(k=14, words=("-"*14+"+-+---",), terminal="-"*14).history(16)
    w = "-"*8 + "+"*7 + "-"*6 + "+"*24 + "-"*7 + "+"*6 + "-"*16
    Supply(words=(w, w.replace("+-", "m-", 1)), terminal=w, launch="++"+w).history(8)
    Supply(k=3, d=5, terminal="---", words=("---+++++m--",)).terminal_test()
