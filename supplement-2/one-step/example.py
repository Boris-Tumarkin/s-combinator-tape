"""Nine-row witness for a genuine transition from q to halt."""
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
    return "".join("m" if s=="m" else s*n for s,n in word)


RUN, STOP = 0, 1


def step(state):
    """Stack 1 has alphabet {1}. Empty or occupied, preserve the stack and stop."""
    control,left,right = state
    if control == STOP:
        return state
    assert control == RUN
    top = left[0] if left else 0
    new_control, replacement = {0:(STOP, ()), 1:(STOP,(1,))}[top]
    return new_control,replacement+left[1:],right


def history():
    state = (RUN,(),())
    rows = []
    for i in range(9):
        predicted = step(state) if i >= 4 and i%4 == 0 else state
        assert state[1:] == predicted[1:] == ((),())
        rows.append((state[0],predicted[0]))
        state = predicted
    assert rows == [(RUN,RUN)]*4 + [(RUN,STOP)] + [(STOP,STOP)]*4
    return rows


def color(i):
    return (i//2)%2


class OneStep(signs.Rails):
    """Use the original packet() and launch() with parameterized lengths."""
    def __init__(self):
        self.width = 12
        self.controls = history()
        self.rows = [range(self.width+i) for i in range(len(self.controls))]
        self.slots = 16
        self.b = len(J) + (1+len(H))*self.slots
        self.q = 20
        self.maxneg = 8
        self.m0 = (2*self.q + 3 + Z.count("-") + J.count("+")
                   + H.count("+")*self.slots + self.maxneg)
        k = self.k = max(10+self.b, 8+self.m0)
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
        # Supply the fixed launch and only the packet types on this trace.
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

    # Nine edges of K3,3. For each row, its two neighbors' edges
    # share an endpoint, so their union contains no other edge.
    codes = ((0,3),(1,3),(0,4),(2,3),(0,5),(2,4),(1,5),(2,5),(1,4))

    def slot(self,i,j,controls=None):
        p = self.place(i,j)
        old,new = self.controls[i] if controls is None else controls
        b = (i+j)%2
        neg = [not b and (i,j)!=(8,0)]
        # Enforce adjacency of time indices.
        if b:
            neighbors = {v for u,e in enumerate(self.codes) if abs(i-u)==1 for v in e}
            neg.extend(v not in neighbors for v in range(6))
        else:
            neg.extend(v in self.codes[i] for v in range(6))
        # Five position types on A. A penultimate cell can face the
        # previous last B or a later interior B. Their colors differ.
        positions = ("header","first","cell",0,1)
        if b:
            neg.extend(not (q==p or (q in (0,1) and
                p==("last" if color(i)==q else "cell"))) for q in positions)
        else:
            pos = color(i-1) if p=="pen" else p
            neg.extend(q==pos for q in positions)
        # B headers are holds. A compares its old control with the
        # preceding B color, and predicted control with the later B color.
        for c,t in product(range(2),range(2)):
            if p!="header": neg.append(False)
            elif b:
                assert old==new
                neg.append(c==color(i) and t==old)
            else:
                needed = old if c==color(i-1) else new
                neg.append(t!=needed)
        assert len(neg)==self.slots
        return "".join("-" if bit else "+" for bit in neg)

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

        # Negative controls: corrupt only header data, including the
        # prediction of the unique nontrivial step. Test every pair of
        # neighboring header slots for every alternate control assignment.
        for i in range(0,9,2):
            for j in range(1,9,2):
                if abs(i-j)!=1: continue
                for old,new,t in product((RUN,STOP),repeat=3):
                    a = self.slot(i,0,(old,new))
                    b = self.slot(j,0,(t,t))
                    assert all(x+y!="--" for x,y in zip(a,b)) == (t==(old if j<i else new))
        wrong = self.slot(4,0,(RUN,RUN))
        actual = self.slot(5,0)
        assert any(x+y=="--" for x,y in zip(wrong[-4:],actual[-4:]))

    def label(self,i,j):
        last = j+2 == len(self.rows[i])
        color = 1 + (i//2)%2
        mark = 10 if (i,j)==(8,0) and self.controls[i][0]==STOP else None
        kind,tc,head = "ordinary",color,None
        if last:
            kind = "terminal" if i==8 else "D" if i%2 else "Q"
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
        assert [n for w in [self.start,*self.menu,self.end] for s,n in w if s=="m"]==[10]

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
    print(OneStep().size())
