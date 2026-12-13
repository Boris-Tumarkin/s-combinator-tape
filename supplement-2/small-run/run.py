"""A pure-S route from the only initial redex to an occurrence of D.

The schedule letters 0,1,2 and 3 take exactly one innermost step each.
0/1 also descend to a child, 2 stays at the root, and 3 contracts
the left child with the current root retained. Discarding the outside
context is optional. It never changes any later redex on this path.
"""
from collections import deque
from hashlib import sha256
from example import Small, letters, signs
from guide import Reading, BOTH
import sys

S = (0,)


def app(u,v):
    # The first field records the normal form's arity, or -1 for nonnormal.
    return (u[0]+1 if 0<=u[0]<2 and v[0]>=0 else -1, u, v)


def bracket(x): return app(S,x)
def pair(x,y): return app(bracket(x),y)
def M(x,y): return pair(bracket(x),bracket(y))
def emit(x): return pair(bracket(x),S)
def tower(n):
    q = S
    for _ in range(n): q = bracket(q)
    return q


G = M(S,S)
O = emit(M(G,G))
A = pair(O,tower(10))
B = pair(O,tower(9))
TAG = pair(O,tower(8))
CODES = {"-":G, "+":bracket(O), "m":bracket(A), "u":bracket(pair(O,tower(11)))}


def build(code):
    u = G
    for b in code: u = emit(M(u,b))
    return u


def digest(t):
    h, stack, buf = sha256(), [t], bytearray()
    while stack:
        u = stack.pop()
        if u is S:
            buf.append(83)
        else:
            buf.append(96)
            stack.extend((u[2],u[1]))
        if len(buf)>32768:
            h.update(buf)
            buf.clear()
    h.update(buf)
    return h.hexdigest()


class Seed:
    def __init__(self, r):
        self.r = r
        self.writers = []
        self.lengths = []
        d = r.d
        def writer(w):
            self.lengths.append(len(w))
            self.writers.append(build(CODES[c] for c in w))
        for w in r.menu:
            writer("+"*(w.neg+d+2)+"-"+letters(w))
        writer(letters(r.start))
        menu = self.writers[-1]
        for t in reversed(self.writers[:-1]): menu = pair(t,menu)
        self.h = build([CODES["+"]]*(d+1)+[G,bracket(menu)]+[G]*d)
        self.H = M(self.h,TAG)
        end = B
        for c in letters(r.end)[::-1]:
            end = pair(CODES[c],bracket(end))
        self.start = M(O,pair(G,bracket(end)))
        self.root = app(G,pair(self.H,pair(O,self.start)))
        assert self.root[1][0]==2 and self.root[2][0]==2
        expected = sha256()
        for text in signs.seed(r.menu,r.end,r.start,r.d):
            expected.update(text.encode("ascii"))
        self.hash = digest(self.root)
        assert self.hash == expected.hexdigest()


def contract(t):
    f,z = t[1:]
    assert f[0]==2 and z[0]>=0 and f[1][1] is S
    return app(app(f[1][2],z),app(f[2],z))


def match(t):
    # Compare only the displayed pattern nodes, ignoring both holes.
    assert t[1][0]==2 and t[2][0]==2
    f,z = t[1:]
    assert f[1] == bracket(bracket(A)) and f[2][0]==1
    assert z[1] == bracket(B) and z[2][0]==1


def replay(root,schedule):
    t = root
    for c in schedule:
        if c<2: t = contract(t)[1+c]
        elif c==2: t = contract(t)
        else:
            assert c==3
            t = app(contract(t[1]),t[2])
    match(t)


def tail(t):
    assert t[0]==2 and t[2][0]==1
    return t[2][2]


class Route:
    def __init__(self,seed):
        self.seed = seed
        self.schedule = bytearray()
        self.focus = seed.root
        self.reserves = []
        self.after(1)

    def follow(self,c):
        self.focus = contract(self.focus)[c+1]
        self.schedule.append(c)

    def after(self,c):
        self.focus = contract(self.focus)
        self.schedule.append(2)
        self.follow(c)

    def pick(self,t):
        # Find a field reachable through ordinary S splits only.
        root = self.focus[1]
        if root is t: return
        queue = deque([(root,1)])
        seen = set()
        while queue:
            f,p = queue.popleft()
            if f is t: break
            if f[0]!=2 or id(f) in seen: continue
            seen.add(id(f))
            queue.append((f[1][2],2*p))
            queue.append((f[2],2*p+1))
        else:
            raise ValueError("field is not exposed")
        for bit in bin(p)[3:]:
            self.follow(int(bit))
        assert self.focus[1] is t

    def compiler(self,n):
        for _ in range(n):
            self.after(0)
            self.after(0)
        assert self.focus[1] is G
        t = self.focus[2]
        self.after(1)
        return t

    def peel(self,v):
        for _ in range(2):
            self.pick(v)
            self.after(1)
        return tail(v)

    def open_negative(self,f):
        self.pick(f)
        q = contract(self.focus)
        self.focus = app(contract(contract(q[1])),q[2])
        self.schedule.extend(b"\x02\x03\x03")
        self.follow(1)
        self.follow(0)

    def payment(self,f,v,last=False):
        self.pick(v)
        self.after(0)
        if self.focus[1] is A:
            self.follow(0)
        self.pick(O)
        self.after(1)
        self.open_negative(f)
        self.pick(v)
        if last:
            match(self.focus)
            return
        self.after(1)
        return tail(f),tail(v)

    def reflect(self):
        self.pick(G)
        self.after(1)

    def next_reserve(self):
        d = self.seed.r.d
        self.pick(self.seed.H)
        self.after(0)
        v = u = self.compiler(2*d+3)
        for _ in range(d+1): u = self.peel(u)
        self.reserves.append(u)
        t,v = self.payment(u,v)
        self.peel(t)
        self.unguard(tail(t),v)

    def unguard(self,f,v):
        for j in range(self.seed.r.d,0,-1):
            f,v = self.payment(f,v)
            if j != 1: self.reflect()
        self.pick(self.seed.H)
        self.after(1)
        return v

    def deliver(self,v):
        t,f = self.payment(self.reserves.pop(),v)
        self.peel(t)
        self.pick(t)
        self.after(0)
        self.pick(self.seed.writers[0])
        self.after(1)
        self.open_negative(f)
        self.pick(t)
        self.after(0)
        self.base = self.focus[2]

    def write(self,j):
        w = self.seed.r.menu[j]
        self.pick(self.seed.writers[j])
        v = u = self.compiler(self.seed.lengths[j])
        for _ in range(w.neg+self.seed.r.d+2):
            u = self.peel(u)
        for s in "-"+letters(w):
            if s!="-":
                u = self.peel(u)
            else:
                u,v = self.payment(u,v)
                if u is self.base or u[1][2] is G:
                    self.reflect()
                else:
                    self.peel(u)
        assert u is self.base
        self.deliver(self.unguard(u[1][2],v))

    def run(self,guide):
        n = len(self.seed.r.route)
        for _ in range(n+1): self.next_reserve()
        self.deliver(self.seed.start)
        for j in reversed(self.seed.r.choices):
            self.write(j)
        self.pick(self.seed.writers[-1])
        t = self.compiler(self.seed.lengths[-1])
        self.written = len(self.schedule)
        # Strip each actual saved base by looking through its right field.
        chain = []
        for w in [self.seed.r.start,*self.seed.r.route,self.seed.r.end]:
            for _ in range(w.length):
                chain.append(t)
                t = tail(t)
            if w is not self.seed.r.end:
                t = t[2][1][2]
        assert t is B
        pos = [0,0]
        for ix,c in enumerate(guide.ops):
            if c!=BOTH:
                self.peel(chain[pos[c-1]])
                pos[c-1] += 1
                continue
            neg = int(guide.word[pos[0]]!="-")
            i,j = pos[neg],pos[1-neg]
            f,v = chain[i],chain[j]
            if ix+1==len(guide.ops):
                self.payment(f,v,True)
                return
            u,_ = self.payment(f,v)
            if u is not chain[i+1] or u[1][2] is G:
                self.reflect()
            else:
                self.peel(u)
            pos[0] += 1
            pos[1] += 1
        raise ValueError("missing marked endpoint")


if __name__ == "__main__":
    if not __debug__: raise SystemExit("Use standard Python without -O.")
    r = Small()
    print(r.size())
    seed = Seed(r)
    print("seed sha256",seed.hash,flush=True)
    route = Route(seed)
    route.run(Reading(r))
    print("writing",route.written,"total",len(route.schedule),flush=True)
    print("schedule sha256",sha256(route.schedule).hexdigest())
    replay(seed.root,route.schedule)
    print("D replayed")
    if "--save" in sys.argv:
        from base64 import encodebytes
        from pathlib import Path
        from zlib import compress
        path = Path(__file__).with_name("schedule.b64")
        path.write_bytes(encodebytes(compress(route.schedule,9)))
        print("compressed certificate",path.stat().st_size,"bytes")
