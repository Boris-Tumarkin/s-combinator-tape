"""Compile deterministic single-tape machines to pure S application trees.
Only the encoder knows the transition table. Dag sharing is optional.
"""
from itertools import product
from functools import lru_cache
from star import Trees

TAGS = 'ELR'   # other pointer only. No stored symbol or tail in this tag.
CODE={'E':'10','L':'00','R':'01'}
SLOTS = tuple(product('LR','01','01','ELR')) # pop, read, write, other
WIDTH=5  # pad to a full menu, so every action begins at a fixed distance from L
def flip(d):return 'R' if d=='L' else 'L'

class Compile:
    def __init__(self, states, alphabet, table, start, halt):
        self.T=T=Trees()
        p,h,d=T.p,T.h,T.d
        self.g=G=p(h(0),h(0))
        B=p(h(0),0)
        fork=p(G,G)
        trap=p(h(G),h(G))
        self.gates=(p(h(trap),0),fork)
        self.offer=(p(h(p(B,h(G))),0),B)
        self.stop=d(fork)
        self.jump=d(self.stop)
        self.missing=d(G)
        # An initial cell's instruction is never used on the selected path.
        def tagged(j,action):
            tag=p(action,G)
            for _ in range(j):tag=d(tag)
            return tag
        def menu(slots):
            if len(slots)==1:return slots[0]
            cut=len(slots)//2
            return p(menu(slots[:cut]),menu(slots[cut:]))
        @lru_cache(None)
        def instruction(pop, orient, alternatives):
            side='R' if pop==orient else 'L'
            leaves=[]
            for direction,old,new,other in SLOTS:
                route=alternatives[int(old)]
                if direction!=side or route is None or route[0]!=new:
                    leaves.append(self.missing)
                    continue
                tag=tagged(TAGS.index(other),route[1])
                commit=p(h(p(B,h(h(tag)))),0)
                body=self.record(new,flip(side),commit)
                for b in reversed(old+CODE[other]):
                    body=p(h(self.offer[int(b)]),h(body))
                leaves.append(body)
            return menu(leaves+[self.missing]*((1<<WIDTH)-len(leaves)))

        def codes(xs):
            assert xs and len(set(xs))==len(xs)
            width=max(1,(len(xs)-1).bit_length())
            return width,{x:format(i,'0%db'%width) for i,x in enumerate(xs)}
        k,self.state=codes(states)
        r,self.data=codes(alphabet)   # first symbol = blank
        self.k,self.r,self.start=k,r,start
        assert start in states and halt in states
        self.blank=alphabet[0]
        for q in states:
            if q!=halt:
                for s in alphabet:
                    b,direction,nxt=table[q,s]
                    assert b in alphabet and direction in 'LR' and nxt in states
        # Instructions are (physical pop, write 0/1 or '=' for copy).
        @lru_cache(None)
        def straight(actions,o):
            if not actions:
                assert o=='R'
                return self.jump
            (pop,value),*tail=actions
            nxt=straight(tuple(tail),flip(pop))
            return instruction(pop,o,tuple((s if value=='=' else value,nxt) for s in '01'))
        def effect(q,s):
            write,direction,nxt=table[q,s]
            actions=[('L','=')]*r+[('R',b) for b in self.data[write]]
            if direction=='L':actions += [('L','=')]*(2*(k+r))
            actions += [('R',b) for b in self.state[nxt]]+[('L','=')]*k
            return straight(tuple(actions),'L')
        def readcode(pairs,i,wipe,o,cont):
            if not pairs:return None
            if i==len(pairs[0][0]):return cont(pairs[0][1])
            alts=[]
            for b in '01':
                after=readcode([x for x in pairs if x[0][i]==b],i+1,wipe,'L',cont)
                alts.append(None if after is None else ('0' if wipe else b,after))
            return instruction('R',o,tuple(alts))
        def scan(q):
            if q==halt:return self.stop
            return readcode([(v,s) for s,v in self.data.items()],0,False,'L',lambda s:effect(q,s))
        self.entry=readcode([(v,q) for q,v in self.state.items()],0,True,'R',scan)
        self.root=p(self.record('0','E',self.stop),p(G,self.entry))
        self.base=d(d(self.root))
        # Store the data width in the unused initial-cell continuation.
        header=fork
        for _ in range(r):header=d(header)
        self.initial=tagged(0,header)

    def record(self,bit,tail,k):
        for b in reversed(bit+CODE[tail]):k=self.T.p(self.gates[int(b)],k)
        return k

    def seed(self,word):
        T=self.T
        payload=''.join(('0'*self.k if i else self.state[self.start])+self.data[s]
                        for i,s in enumerate(word or [self.blank]))
        def wrap(bit,x):
            # Inert initial link with the same r l 1 projection as a live link.
            for c in (self.stop,self.stop,self.record(bit,'R',self.stop)):
                x=T.d(T.p(T.p(c,x),T.h(0)))
            return x
        x=self.base
        for b in reversed(payload):
            cell=T.p(T.h(self.initial),T.h(wrap('0',x)))
            x=T.p(wrap(b,self.base),T.p(wrap('0',self.base),cell))
        return T.a(self.root,x)

def measure(T,t):
    todo=[t]
    seen=set()
    while todo:
        v=todo.pop()
        if v and v not in seen:
            seen.add(v)
            todo.extend(T.node[v])
    leaves={0:1}
    height={0:0}
    for v in sorted(seen):
        a,b=T.node[v]
        leaves[v]=leaves[a]+leaves[b]
        height[v]=1+max(height[a],height[b])
    return leaves[t],len(seen)+1,height[t]
