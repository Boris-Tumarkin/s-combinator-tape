"""One fixed path test. It never receives a machine description or a state.
Edges reported by shape are the only access to the observed tree."""
from inline import TAGS,SLOTS,flip,WIDTH

class Wait(Exception):pass

class Read:
    def __init__(self,shape):
        self.shape=shape
    def edge(self,x,want,side):
        lab,l,r=self.shape(x)
        if lab!=want:raise Wait
        return r if side else l
    def L(self,x):return self.edge(x,'L',0)
    def R(self,x):return self.edge(x,'R',1)
    def left(self,x):return self.edge(x,'F',0)
    def right(self,x):return self.edge(x,'F',1)
    def tag(self,x):
        for j in TAGS:
            if self.shape(x)[0]=='F':return j,self.left(x)
            x=self.R(x)
        raise Wait
    def slot(self,x,i):
        m=1<<WIDTH
        while m>1:
            if i<m//2:x,m=self.left(x),m//2
            else:x,i,m=self.right(x),i-m//2,m-m//2
        return self.L(self.R(self.left(x)))
    def seek(self,x,d):
        # x is an environment applied to the fresh cell W.
        while True:
            if self.shape(x)[0]=='R':
                x=self.R(x)
                if self.shape(x)[0]=='R':
                    # base. P0.W -> G.W -> W.D(W)
                    fresh=self.R(self.left(self.R(x)))
                    return '0','E',self.tag(self.left(fresh))
            if d=='E':
                x=self.left(x)
                continue
            rest=self.right(x)
            if self.shape(rest)[0]=='R':
                if d=='L':
                    x,d=self.left(x),'E'
                    continue
                cell=self.R(rest)
            else:
                cell=self.right(rest)
            (s,b,c),_=self.tag(self.left(cell))
            if d=='L':
                x,d=self.left(rest),c
                continue
            # When reading the old tag out of the left child, keep
            # the right child W.Z for the new instruction.
            return s,b,self.tag(self.left(self.right(cell)))
    def restart(self,y):
        # y = Y.D(Y), first Y is a nonbase, unwrapped environment.
        y=self.left(y)
        while True:
            if self.shape(y)[0]=='R':
                y=self.R(y)
                if self.shape(y)[0]=='R':return self.right(self.R(y))
            y=self.left(y)
    def run(self,root,emit=None):
        try:
            action=self.right(root)
            while True:
                if self.shape(action)[0]=='R':
                    tail=self.R(action)
                    if self.shape(tail)[0]=='F':
                        if emit:emit('halt')
                        return True
                    g=self.left(self.R(tail))
                    action=self.restart(self.R(g))
                    if emit:emit('reset')
                    continue
                for i,(d,s,w,a) in enumerate(SLOTS):
                    try:
                        old,b,(tag,nxt)=self.seek(self.slot(action,i),d)
                    except Wait:continue
                    if s==old and a==b and tag==(w,flip(d),a):
                        if emit:emit((d,s,w))
                        action=nxt
                        break
                else:return False
        except Wait:
            return False
