"""Encoder and regular projection. Directions are physical sides of a gap.
The program is finite control, with no access to term ids, ages or stacks."""
from itertools import product

def catalogue(alphabet):
    return list(product(alphabet,'LR','ELR')) # symbol, tail, other

def seed(T,alphabet,word):
    p,h,d=T.p,T.h,T.d
    g=p(h(0),h(0))
    b=p(h(0),0)
    tags=[]
    tag=p(g,g)
    for _ in catalogue(alphabet):
        tags.append(tag)
        tag=d(tag)
    def menu(ts):
        if len(ts)==1:return p(h(p(b,h(h(ts[0])))),0)
        k=len(ts)//2
        return p(menu(ts[:k]),menu(ts[k:]))
    program=p(g,menu(tags))
    x=program
    for s in reversed(word):
        i=catalogue(alphabet).index((s,'R','E'))
        x=d(p(program,p(h(tags[i]),h(x))))
    return T.a(program,x)

class Early(Exception):pass

class Read:
    """Only calls shape(cursor) -> (finite label, left cursor, right cursor).
    The iterative scan implements finite control over downward paths.
    A failed probe is equivalent to a missing bottom-up automaton state."""
    def __init__(self,shape,alphabet,blank):
        self.shape=shape
        self.tags=catalogue(alphabet)
        self.blank=blank
    def at(self,v,k):
        label,l,r=self.shape(v)
        if label!=k:raise Early
        return l,r
    def menu(self,v,i):
        v=self.at(v,'F')[1]
        size=len(self.tags)
        while size>1:
            l,r=self.at(v,'F')
            if i<size//2:v,size=l,size//2
            else:v,i,size=r,i-size//2,size-size//2
        v=self.at(v,'F')[0]
        v=self.at(v,'R')[1]
        return self.at(v,'L')[0]
    def cell(self,v):
        if self.shape(v)[0]=='R':v=self.at(v,'R')[1]
        v=self.at(v,'F')[0]
        for t in self.tags:
            if self.shape(v)[0]=='F':return t,self.at(v,'F')[0]
            v=self.at(v,'R')[1]
        raise Early
    def seek(self,v,side):
        while self.shape(v)[0]!='F':
            a=self.at(v,'R')[1]
            l,r=self.at(a,'F')
            if side!='E':
                (s,tail,other),g=self.cell(r)
                if side=='R':return s,tail,g
                side=other
            v=l
        # Empty stack. G.W reaches W.D(W), then the fresh cell is opened.
        g=self.at(v,'F')[0]
        w=self.at(g,'R')[1]
        _,g=self.cell(w)
        return self.blank,'E',g
    def restart(self,g):
        a=self.at(g,'R')[1]
        v=self.at(a,'F')[0]
        while self.shape(v)[0]!='F':
            v=self.at(v,'R')[1]
            v=self.at(v,'F')[0]
        return v
    def step(self,v,side,rule):
        """rule(symbol) = (written symbol, next finite control) or None.
        Each candidate is an independent regular path test from v."""
        for i,(w,tail,other) in enumerate(self.tags):
            if tail==side:continue
            try:
                x=self.menu(v,i)
                s,nextptr,g=self.seek(x,side)
                action=rule(s)
                if nextptr!=other or action is None or action[0]!=w:continue
                end=self.restart(g)
                return end,s,action[1]
            except Early:pass
        return None
    def trace(self,v,control,move):
        # Iterate the unique compatible path. Output is write-only.
        orient='R'
        while True:
            command=move(control)
            if command is None:return
            physical,rule=command
            side='R' if physical==orient else 'L'
            ans=self.step(v,side,rule)
            if ans is None:return
            v,s,control=ans
            orient='L' if physical=='R' else 'R'
            yield s,control
