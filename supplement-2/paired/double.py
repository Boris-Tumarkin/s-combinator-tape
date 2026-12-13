"""Literal two-visit test of the supply, using short artificial verifier words."""
from supply import Supply


class Double(Supply):
    def __init__(self, k, extra=False):
        self.a, self.c, self.ell = 2*k, 3*k, k-1
        A = "-"*k + "+"*self.ell + "-+"
        grant = "+"*self.c + "-"*self.ell + "+-"
        last = "-"*self.a
        y = A + "m" + last
        self.extra = extra
        self.Z = "+--+"
        r = k-2
        early = self.Z + "+"*r + "-"*self.c + "+"*self.ell + "-+"
        terminal = A + (early if extra else "") + grant + "-"
        self.head = last + "+"*self.ell + "-+" + grant
        if extra:
            self.head += grant + self.Z.translate(str.maketrans("+-", "-+")) + "-"*r
        self.I = self.head + grant + last
        self.pads = self.head.count("-")
        super().__init__(k=k, words=(y,), terminal=terminal, launch="+"*self.pads+self.I)

    def tail(self, t):
        return self.raw[self.raw[t][1]][1]

    def pay(self, v, f, n):
        for _ in range(n):
            self.selfcheck(v, f)
            t = self.tail(f)
            assert f == self.F(t)
            v = self.consume(t, v)
            f = t
            self.restore(t)
            self.selfcheck(v, f)
        return v, f

    def prelude(self, v, f):
        f, v = self.pay(f, v, self.ell)
        v, f = self.pay(v, f, 1)
        f, v = self.pay(f, v, 1)
        return f, v

    def test(self):
        self.grow()
        self.grow()
        self.deliver(self.start, self.end)
        terminal_base = self.x
        self.write(0)
        y = self.cells[-1]
        launch_base = self.x
        self.pick(self.writers[-1])
        v = self.run_compiler(self.codes[-1])
        t = self.signs(self.I, launch_base)
        for i in reversed(range(1, self.pads+1)):
            self.peel(self.power(self.V, i, t))
        for a in self.head:
            if a == "+":
                self.peel(t)
                t = self.tail(t)
            else:
                v, t = self.pay(v, t, 1)
        assert v == self.signs(self.I, launch_base)
        # The two readings are now at the last grant and the start of I.
        t, v = self.pay(t, v, self.a)
        for _ in range(self.k):
            self.peel(t)
            t = self.tail(t)
        v, t = self.prelude(t, v)
        v, t = self.pay(v, t, self.a)
        assert t == launch_base
        self.selfcheck(v, y)
        # First visit to the marked block, using the first launch grant.
        v, t = self.pay(v, y, self.k)
        t, v = self.prelude(v, t)
        mark = self.marked(self.power(self.F, self.a, terminal_base))
        assert t == mark
        self.peel(mark)
        v, t = self.pay(v, self.tail(mark), self.a)
        assert t == terminal_base
        self.selfcheck(v, self.end)
        # The second launch grant now meets the terminal block.
        v, t = self.pay(v, self.end, self.k)
        t, v = self.prelude(v, t)
        if self.extra:
            # Pair Z with its complement, then P^r against N^r and
            # the whole internal N^c against the third launch grant.
            for sign in self.Z:
                if sign == "+":
                    t, v = self.pay(t, v, 1)
                else:
                    v, t = self.pay(v, t, 1)
            t, v = self.pay(t, v, self.k-2)
            v, t = self.pay(v, t, self.c)
            t, v = self.prelude(v, t)
        t, v = self.pay(t, v, self.a)
        assert v == launch_base
        self.selfcheck(t, y)
        # The terminal grant brings back the very same marked block.
        t, y_again = self.pay(t, y, self.k)
        left, right = self.prelude(t, y_again)
        assert left == mark and right == self.F(self.B)
        self.pick(mark)
        self.after(0)
        self.pick(self.marker)
        self.follow(0)
        self.pick(self.O)
        self.after(1)
        self.pick(right)
        br = self.raw[self.focus][1]
        d = self.open(self.raw[br][1], self.B)
        self.pick(left)
        self.verify(mark, d)
        # From the observed left operand read the actual continuation.
        p = self.tail(self.raw[self.focus][0])
        for _ in range(self.a):
            p = self.tail(p)
        assert p == terminal_base and self.raw_successor(p) == self.end
        self.rebuild()
        print("two visits to one marked block, k", self.k,
              "separator", self.extra, "steps", self.steps)


if __name__ == "__main__":
    for k in (7, 8, 16, 32):
        Double(k).test()
    for k in (7, 16, 32):
        Double(k, extra=True).test()
