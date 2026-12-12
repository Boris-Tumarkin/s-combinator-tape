"""Compile a tape controller into a bottom-up tree automaton.
Each state is a bit. A clause (k, label, l, r) puts k at the parent
if its label matches and the indicated child bits are present. Bit 0
is true everywhere. Nonrecursive same-node implications are inlined
when compiling the clauses. No tape, time, term identity or depth in a state.
"""
from tape import catalogue
from functools import lru_cache

class Automaton:
    def __init__(self,alphabet,blank,controls,move,start,guarded=False):
        self.guarded=guarded
        self.bits={'true':0}
        self.rules=set()
        self.tags=catalogue(alphabet)
        def new(key):return self.bits.setdefault(key,len(self.bits))
        if guarded:
            self.redex=new(('innermost',))
            self.special=new(('cell-witness',))
        def put(k,label,l=0,r=0):
            # In certificate mode keep every unused fork arm unopened.
            if guarded and label=='F':
                l=l or self.redex
                r=r or self.redex
            self.rules.add((k,label,l,r))
        @lru_cache(None)
        def up(label,child,right):
            v=new(('up',label,child,right))
            if right:put(v,label,r=child)
            else:put(v,label,l=child)
            return v
        @lru_cache(None)
        def cell(i,target):
            # Exactly i right-unary nodes between two forks.
            a=up('F',target,False)
            for _ in range(i):a=up('R',a,True)
            b=new(('bare',i,target))
            witness=self.special if guarded else 0
            put(b,'F',a,witness)
            c=new(('cell',i,target))
            put(c,'F',a,witness)
            put(c,'R',r=b)
            return c
        def go(q,o):return new(('go',q,o))
        def back(q,o):return new(('back',q,o))
        self.start=go(start,'R')
        for q in controls:
            for o in 'LR':
                root=go(q,o)
                resume=back(q,o)
                put(resume,'R',r=up('F',resume,False))
                act=move(q)
                if act is None:
                    put(root,'F')
                    put(resume,'F')
                    continue
                physical,rule=act
                side='R' if physical==o else 'L'
                dest='L' if physical=='R' else 'R'
                for i,(w,tail,other) in enumerate(self.tags):
                    if tail==side:continue
                    seek={d:new(('seek',q,o,i,d)) for d in 'LRE'}
                    for d in 'LRE':
                        fork=new(('fork',q,o,i,d))
                        put(seek[d],'R',r=fork)
                        if d=='E':
                            put(fork,'F',l=seek['E'])
                        for j,(symbol,ptr,alt) in enumerate(self.tags):
                            if d=='L':
                                put(fork,'F',seek[alt],cell(j,0))
                            if d=='R' and ptr==other:
                                act2=rule(symbol)
                                if act2 and act2[0]==w:
                                    g=up('R',up('F',back(act2[1],dest),False),True)
                                    put(fork,'F',r=cell(j,g))
                        miss=rule(blank)
                        if other=='E' and miss and miss[0]==w:
                            g=up('R',up('F',back(miss[1],dest),False),True)
                            put(seek[d],'F',l=up('R',cell(i,g),True))
                    a=up('F',up('R',up('L',seek[side],False),True),False)
                    j,size=i,len(self.tags)
                    route=[]
                    while size>1:
                        route.append(j>=size//2)
                        if route[-1]:j,size=j-size//2,size-size//2
                        else:size//=2
                    for right in reversed(route):a=up('F',a,right)
                    put(root,'F',r=a)
                    put(resume,'F',r=a)
        self.bylabel={c:[] for c in 'FRL-'}
        for k,label,l,r in self.rules:
            self.bylabel[label].append((1<<k,1<<l,1<<r))
    @lru_cache(None)
    def delta(self,label,left,right):
        mask=1
        for k,l,r in self.bylabel[label]:
            if left&l and right&r:mask|=k
        return mask
    def accepts(self,T,t):
        # Evaluate on the RAW application tree. Sharing identical subtrees
        # only saves work. Normality and arity computed by this pass alone.
        # Normal arity, Boolean vector, and normal arity of the first
        # argument of a bracket/pair (used only by the local guard).
        found={0:(0,1,-1)}
        stack=[t]
        while stack:
            v=stack.pop()
            if v in found:continue
            a,b=T.node[v]
            if a not in found or b not in found:
                stack.extend([v,a,b])
                continue
            l,left,first=found[a]
            r,right,second=found[b]
            ar=l+1 if l in (0,1) and r>=0 else -1
            label=('F' if r<0 else 'L') if l<0 else ('R' if r<0 else '-')
            mask=self.delta(label,left,right)
            if self.guarded and l==2 and r>=0:
                mask|=1<<self.redex
                # The frozen function is M_i(X) on an ordinary pop,
                # D(M_i(X)) on an empty pop. The first field is [I_i] or S.
                if first in (0,1) and r==2 and second==2:
                    mask|=1<<self.special
            found[v]=ar,mask,(r if ar==1 else first if ar==2 else -1)
        return bool(found[t][1] & (1<<self.start))
