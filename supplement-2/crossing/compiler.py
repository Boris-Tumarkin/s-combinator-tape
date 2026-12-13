"""Two-stack machines to a lazy finite closed S tree. Python 3.10+.

An action is (stack_index, branches). branches[x] = (new_state, replacement).
States are 0..len(actions); the last one is an absorbing stop. Top is at
the left, 0 means empty. Input stacks are tuples over 1..alphabet.
"""
from collections import defaultdict, deque
from dataclasses import dataclass
from itertools import product, chain
from signs import Rails, seed, seed_grammar, detector

# I,S special initial and second, P penultimate, F final.
PH = dict(I=1, S=2, R3=3, R0=0, R1=1, R2=2, P=0, F=1)
NEXT = dict(I=("S",), S=("R3",), R3=("R0","P"), R0=("R1",),
            R1=("R2",), R2=("R3",), P=("F",), F=())
PLACES = {("h","h"), ("first","first"), ("cell","cell"),
          ("pen","cell"), ("last","pen")}
Z = (0,0)
END = None


def color(r):
    return 1 if PH[r] in (1,2) else 2


def role(r, j):
    return "AB"[(PH[r]-1+j) % 2]


@dataclass(frozen=True)
class Edge:
    row: str
    side: str
    place: str
    src: tuple | None
    dst: tuple | None
    old: object
    new: object
    mark: int | None = None

    def incoming(self):
        return (self.row,self.src) if self.src is not None else END

    def outgoing(self):
        return (self.row,self.dst) if self.dst is not None else END

    def data(self):
        return self.row, self.place, self.old, self.new, self.mark


class Compiler:
    def __init__(self, alphabet, actions):
        self.n, self.actions = alphabet, actions
        self.stop = len(actions)
        self.sym = range(alphabet+1)
        if alphabet < 1:
            raise ValueError("Empty alphabet")
        for i,branches in actions:
            if i not in (0,1) or len(branches) != alphabet+1:
                raise ValueError("Missing transition")
            for x,(q,u) in enumerate(branches):
                if not (0 <= q <= self.stop and len(u) <= 1+bool(x)
                        and all(1 <= v <= alphabet for v in u)):
                    raise ValueError("Bad action")
        self.edges = {r:list(self.graph(r)) for r in PH}
        self.by_start = defaultdict(list)
        self.joins = {c:{END} for c in (1,2)}
        self.keys = set()
        for r,edges in self.edges.items():
            for e in edges:
                self.by_start[r,e.side,e.src].append(e)
                if e.side=="A":
                    self.joins[color(r)].add(e.incoming())
                    self.keys.add(("data",e.data()))
                    if e.src is not None:
                        self.keys.add(("link",e.incoming()))
                else:
                    self.keys.add(("B",e.data()))
        self.joins = {i:tuple(sorted(s,key=repr)) for i,s in self.joins.items()}
        for i in (1,2):
            self.keys.update(("guess",i,g) for g in self.joins[i])
        self.keys = tuple(sorted(self.keys,key=repr))
        self.rails = Rails(1+len(self.keys))
        A, = [e for e in self.edges["F"] if e.place=="pen"]
        B, = [e for e in self.edges["F"] if e.place=="last"]
        self.bottom = self.layout(A,B,(END,END))

    def instruction(self, q, x):
        if q == self.stop:
            return 0,q,(x,) if x else ()
        i,branches = self.actions[q]
        nxt,u = branches[x]
        return i,nxt,tuple(u)

    def tag(self, q, x):
        return 10 if q == self.stop else 11+q*(self.n+1)+x

    def headers(self,r):
        for q,x in product(range(self.stop+1),self.sym):
            i,nxt,u = self.instruction(q,x)
            if r not in ("R1","F"):
                nxt,u = q, (x,) if x else ()
            mark = self.tag(q,x) if r=="F" else None
            yield Edge(r,role(r,0),"h",None,("first",i,x,u),q,nxt,mark)

    def transition(self,src,old):
        # Yield new column and finite carry for the next position.
        if src[0]=="first":
            _,i,x,u = src
            if old[i]!=x:
                return
            if len(u)==2:
                yield self.replace(old,i,u[0]), ("push",i,u[1])
            elif len(u)==1:
                yield self.replace(old,i,u[0]), ("copy",)
            elif x==0:
                yield old, ("copy",)
            else:
                for v in self.sym:
                    yield self.replace(old,i,v), ("pop",i,v)
            return
        carry = src[3]
        if carry[0]=="copy":
            yield old,carry
        else:
            op,i,v = carry
            if op=="push":
                yield self.replace(old,i,v), (op,i,old[i])
            elif old[i]==v:
                for y in self.sym:
                    yield self.replace(old,i,y), (op,i,y)

    @staticmethod
    def replace(old,i,v):
        return (v,old[1]) if i==0 else (old[0],v)

    def graph(self,r):
        todo,seen = deque(),set()
        for h in self.headers(r):
            yield h
            todo.append((role(r,1),h.dst))
        while todo:
            side,src = todo.popleft()
            if (side,src) in seen:
                continue
            seen.add((side,src))
            first = src[0]=="first"
            j,mask = (1,0) if first else src[1:3]
            for old in product(self.sym,repeat=2):
                if any(mask & (1<<i) and old[i] for i in (0,1)):
                    continue
                m = (old[0]==0) + 2*(old[1]==0)
                for new,carry in self.transition(src,old):
                    dst = ("mid",min(9,j+1),m,carry)
                    loc = "first" if first else "cell"
                    yield Edge(r,side,loc,src,dst,old,new)
                    todo.append(("BA"[side=="B"],dst))
                    if (side=="B" and j==9 and old==new==Z and
                            (carry[0]=="copy" or carry[-1]==0)):
                        yield Edge(r,side,loc,src,("pen",),old,new)
        yield Edge(r,"A","pen",("pen",),("last",),Z,Z)
        yield Edge(r,"B","last",("last",),None,Z,Z)

    @staticmethod
    def compatible(data,b):
        r,pos,old,new,_ = data
        if b.row in NEXT[r]:
            return (pos,b.place) in PLACES and new==b.old
        return r in NEXT[b.row] and (b.place,pos) in PLACES and b.new==old

    @staticmethod
    def a_negative(key,e,g):
        if key[0]=="data":
            return key[1]==e.data()
        if key[0]=="link":
            return key[1]==e.incoming()
        if key[0]=="guess":
            return key[2]==g[key[1]-1]
        return False

    def b_negative(self,key,e,g):
        if key[0]=="data":
            return not self.compatible(key[1],e)
        if key[0]=="link":
            r,_ = key[1]
            return key[1]!=g[color(r)-1]
        if key[0]=="guess":
            return color(e.row)==key[1] and e.outgoing()!=key[2]
        return key[1]==e.data()

    def slots(self,e,g):
        f = self.a_negative if e.side=="A" else self.b_negative
        s = "-" if e.side=="A" and e.mark is None else "+"
        return s+"".join("-" if f(key,e,g) else "+" for key in self.keys)

    def layout(self,a,b,g,head=None):
        r = a.row
        assert a.side=="A" and b.side=="B" and a.outgoing()==b.incoming()
        kind = "ordinary"
        if b.place=="last":
            kind = "terminal" if r=="F" else ("Q" if PH[r]%2 else "D")
        assert (kind=="Q")==(head is not None)
        if head:
            assert head.row in NEXT[r] and head.place=="h" and head.side=="B"
        return (kind,2 if a.place=="h" else color(r),self.slots(a,g),
                self.slots(b,g),color(head.row if head else r),a.mark,
                self.slots(head,(END,END)) if head else None)

    def palette(self):
        # Restrict each guessed join to a neighboring row of that color.
        for r,edges in self.edges.items():
            if r=="I":
                continue
            opts = []
            for i in (1,2):
                opts.append([g for g in self.joins[i] if g is END or
                             g[0] in NEXT[r] or r in NEXT[g[0]]])
            for a in edges:
                if a.side!="A" or (a.place=="pen" and r=="F"):
                    continue
                for b in self.by_start[r,"B",a.dst]:
                    heads = [None]
                    if b.place=="last" and PH[r]%2:
                        heads = chain.from_iterable(self.headers(s) for s in NEXT[r])
                    for head in heads:
                        for g in product(*opts):
                            yield self.layout(a,b,g,head)

    def step(self,config):
        q,x,y = config
        i = self.actions[q][0] if q!=self.stop else 0
        stacks = [x,y]
        v = stacks[i]
        top = v[0] if v else 0
        _,nxt,u = self.instruction(q,top)
        stacks[i] = u+v[1:]
        return nxt,*stacks

    @staticmethod
    def column(config,j):
        return tuple(v[j] if j<len(v) else 0 for v in config[1:])

    def row(self,r,w,config):
        q,x,y = config
        if not (0 <= q <= self.stop and all(1<=v<=self.n for v in x+y)):
            raise ValueError("Invalid input")
        assert w>=12 and w%2 != PH[r]%2 and max(len(x),len(y))<=w-4
        i = self.actions[q][0] if q!=self.stop else 0
        top = self.column(config,0)[i]
        nxt = self.step(config) if r in ("R1","F") else config
        h, = [h for h in self.headers(r) if h.old==q and h.dst[2]==top]
        row = [h]
        for j in range(1,w):
            old,new = self.column(config,j-1),self.column(nxt,j-1)
            e, = [e for e in self.by_start[r,role(r,j),row[-1].dst]
                  if e.old==old and e.new==new and
                  (e.dst==("pen",))==(j==w-3)]
            row.append(e)
        return row

    @staticmethod
    def width(config):
        w = max(12,7+max(map(len,config[1:])))
        return w+w%2

    def initial(self,config):
        w = self.width(config)
        row = self.row("I",w,config)
        second = self.row("S",w+1,config)
        packets = []
        for j in range(0,w,2):
            g = (second[j].outgoing(),END)
            packets.append(self.layout(row[j],row[j+1],g,second[0] if j==w-2 else None))
        return packets

    def components(self,config):
        launch = self.rails.launch(self.initial(config))
        terminal = self.rails.packet(*self.bottom)
        ordinary = (self.rails.packet(*p) for p in self.palette())
        return ordinary,terminal,launch,self.rails.d

    def tree(self,config):
        return seed(*self.components(config))

    def compressed(self,config):
        return seed_grammar(*self.components(config))
