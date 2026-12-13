"""Small absorbing machines, their packet palettes, and constructive sign readings."""
from itertools import product
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

# Load a private instance so ordinary imports keep the full-length locks.
source = Path(__file__).resolve().parents[1] / "crossing" / "signs.py"
spec = spec_from_file_location("short_signs", source)
signs = module_from_spec(spec)
spec.loader.exec_module(signs)

J, H, Z = "+--++--+", "+--+-+", "+--+-+-+"
def bar(x):
    return x.translate(str.maketrans("+-","-+"))


def align(a, b, old, ok, n):
    # Stop a branch immediately at a good cut. No bad branch may finish
    # either new lock. No lag assumption and no bound on the number of steps.
    x, y = len(a)-n, len(b)-n
    todo = [(i, i) for i in range(old+1)]
    seen = set()
    while todo:
        i, j = todo.pop()
        if (i, j) in seen:
            continue
        seen.add((i, j))
        if ok and 2 <= i-x == j-y <= n-2:
            continue
        assert i < len(a) and j < len(b), (a,b,i,j)
        if a[i] == "+": todo.append((i+1,j))
        if b[j] == "+": todo.append((i,j+1))
        if a[i] != b[j]: todo.append((i+1,j+1))
    return len(seen)


def certificate():
    total = 0
    for w in (J,H,Z):
        assert len(w) in (6,8) and w[0] == w[-1] == "+"
        assert all(w[i] != w[i+1] for i in range(0,len(w),2))
        assert w.count("-") == len(w)//2
    assert J.count("-") == Z.count("-") == 4 > 3
    for p,a,b in product(("-+","-++"), (J,Z), (J,Z)):
        total += align(p+a, "+-"+bar(b), 0, a == b, len(a))
    for w,s,t in product((J,H), "+-", "+-"):
        total += align(w+s+H, bar(w)+t+bar(H), len(w), (s,t) != ("-","-"), len(H))
    return total


def letters(word):
    return "".join({10:"m", 11:"u"}[n] if s=="m" else s*n for s,n in word)


class Small(signs.Rails):
    """Use the original packet() and launch() with parameterized lengths."""
    def __init__(self, halts=True, large=False):
        self.width, self.halts = 12, halts
        self.rows = [range(self.width+i) for i in range(5)]
        self.slots = 8
        self.b = len(J) + (1+len(H))*self.slots
        self.q = 20
        self.maxneg = 7
        self.m0 = (2*self.q + 3 + Z.count("-") + J.count("+")
                   + H.count("+")*self.slots + self.maxneg)
        k = self.k = 100*(self.b+100) if large else max(10+self.b, 8+self.m0)
        self.L, self.r, self.d, self.a, self.c = k-1, k-2, k-5, 2*k, 3*k
        P,N,W = signs._positive, signs._negative, signs._Runs
        signs.J,signs.H,signs.Z = map(signs._text, (J,H,Z))
        signs.JBAR,signs.HBAR,signs.ZBAR = map(signs._text, map(bar,(J,H,Z)))
        self.apre = W(P(self.L), N(1), P(1))
        self.bpre = W(N(self.L), P(1), N(1))
        self.grant = W(N(self.r), P(self.c), self.bpre)
        self.bsep = W(self.grant, signs.ZBAR)
        self.asep = W(self.apre, signs.Z, P(self.r), N(self.c))
        self.U = W(P(self.r), N(self.q), self.apre, signs.Z,
                   P(self.r), N(self.q), P(self.L), N(1), P(self.m0))
        self.tail1 = W(P(self.r), N(self.a))
        self.tail2 = W(P(self.r), N(self.c), self.apre, signs.Z, self.tail1)
        self.verify_slots()
        # A one-state empty-stack transducer. Each permitted transition
        # preserves the empty stacks, head and zero cells. The stopping
        # instance has an absorbing stop, the other an identity loop.
        tuples = [[self.label(i,j) for j in row if (j+i)%2==0]
                  for i,row in enumerate(self.rows)]
        self.start = self.launch(tuples[0])
        variable = sum(tuples[1:], [])
        self.end = self.packet(*variable.pop())
        unique = list(dict.fromkeys(variable))
        self.menu = [self.packet(*p) for p in unique]
        self.choices = [unique.index(p) for p in variable]
        self.route = [self.menu[j] for j in self.choices]
        self.padding = next(iter(self.start))[1]
        self.check_bounds()

    # For each row the A list covers header/first, interior, penultimate.
    # The B list covers first/header, interior, last. A header is in an
    # even row and a B header in an odd row. First cells have reversed roles.
    TABLE = (
        (("-+-++--","--++---","--++---"), ("-+-++-+","--++-++","--+++-+")),
        (("+-+--+-","++--+--","++---+-"), ("+-+--++","++--+++","+--+-++")),
        (("-+-+++-","--+++--","-++-+--"), ("-+-++++","--+++++","-++--++")),
        (("+-+---+","++-+---","+--++--"), ("+-+-+-+","++-+-++","+--++-+")),
        (("-+-+-+-","--+-+--","-++--+-"), ("-+-+++-","-++-+++","-------")),
    )

    def slot(self,i,j):
        side = (i+j)%2
        which = 0 if j<2 else 2 if j+2>=len(self.rows[i]) else 1
        flag = "+" if side or (i,j)==(4,0) else "-"
        return flag + self.TABLE[i][side][which]

    def place(self,i,j):
        if not j: return "header"
        if j==1: return "first"
        if j+1==len(self.rows[i]): return "last"
        if j+2==len(self.rows[i]): return "pen"
        return "cell"

    def verify_slots(self):
        A,B = [],[]
        for i,row in enumerate(self.rows):
            for j in row:
                (A,B)[(i+j)%2].append((i,self.place(i,j),self.slot(i,j)))
        places = {("header","header"),("first","first"),("cell","cell"),
                  ("pen","cell"),("last","pen")}
        for (i,p,a),(h,q,b) in product(A,B):
            pair = (p,q) if i<h else (q,p)
            assert all(s+t!="--" for s,t in zip(a,b)) == (pair in places and abs(i-h)==1)
        assert all(b[0]=="+" for _,_,b in B)
        assert max(b.count("-") for _,p,b in B if p=="last")==self.maxneg

    def label(self,i,j):
        last = j+2 == len(self.rows[i])
        color = 1 + (i//2)%2
        mark = (10 if self.halts else 11) if (i,j)==(4,0) else None
        kind,tc,head = "ordinary",color,None
        if last:
            kind = "terminal" if i==4 else "D" if i%2 else "Q"
            if kind == "Q":
                head = self.slot(i+1,0)
                tc = 1 + ((i+1)//2)%2
        return kind, color if j else 2, self.slot(i,j), self.slot(i,j+1), tc, mark, head

    def check_bounds(self):
        k,d,L,m,q = self.k,self.d,self.L,self.m0,self.q
        assert k>=7 and 3<=self.r<L<k and k+2 < self.a
        assert self.c-self.a==k and k-(L-1)==2
        assert q < d-1 and m+1 < d-1 < d+1 < L-1
        assert k-q < d-1 and k>=max(self.b,8)+10
        assert L>4 and 4>k-(L-1)
        for w in [*self.menu, self.end, self.start]:
            runs = list(w)
            if w is self.start:
                assert runs.pop(0)==("+",self.padding)
                assert w.neg > self.padding
            assert runs[0][0]=="-" and runs[0][1]>=k
            assert runs[-1][0]=="-" and runs[-1][1] >= (1 if w is self.end else self.a)
            # A mark contributes one positive even next to a long run.
            merged = []
            for s,n in runs:
                if s=="m": s,n = "+",1
                if merged and merged[-1][0]==s: n += merged.pop()[1]
                merged.append((s,n))
            for h,(s,n) in enumerate(merged):
                if s=="+" and n>=self.a:
                    assert n==self.c and merged[h+1]==("-",L)
                    assert merged[h-1][0]=="-" and merged[h-1][1]>=self.r
                    if w is not self.end:
                        assert h+1<len(merged)-1
                    seen = paid = 0
                    for sym,count in merged[h+2:]:
                        if sym=="-": seen += count
                        else: paid += count
                        if seen>=3: break
                    assert paid<=4<L
        assert [n for w in [self.start,*self.menu,self.end] for s,n in w if s=="m"]==[10 if self.halts else 11]

    def size(self):
        data = sum(w.length for w in [self.start,*self.menu,self.end])
        write = sum(w.neg+self.d+3 for w in self.menu)
        total = data+write+2*self.d+3
        leaves = sum(n*unit.count("S") for unit,n in
                     signs.seed_grammar(self.menu, self.end, self.start, self.d))
        return dict(width=self.width, slots=self.slots, k=self.k, b=self.b, m0=self.m0,
                    menu=len(self.menu), writes=len(self.route),
                    data=data, instructions=total, leaves=leaves)


if __name__ == "__main__":
    if not __debug__: raise SystemExit("Use standard Python without -O.")
    print("local certificate states", certificate())
    for large in (False,True):
        print(Small(large=large).size())
