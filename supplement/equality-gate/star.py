"""Pure S trees, full parallel innermost contraction, and a lazy evaluation
of the same observation on large snapshots. No machine alphabet here."""
from functools import lru_cache

class Trees:
    def __init__(self):
        self.node=[None]
        self.cache={}
        self.arity=[0] # -1 means not normal, else 0,1,2
        self.q=[False]
        self.good=[True]
        self.seal=[False]
    def a(self,l,r):
        k=(l,r)
        if k in self.cache:return self.cache[k]
        i=len(self.node)
        self.cache[k]=i
        self.node.append(k)
        ar=self.arity[l]+1 if self.arity[l] in (0,1) and self.arity[r]>=0 else -1
        self.arity.append(ar)
        self.q.append(ar==2 or self.q[l] or self.q[r])
        g=ar in (0,1)
        s=False
        if ar==2:
            u=self.node[l][1]
            g=u==0 and self.good[r]
            s=self.q[u] or self.seal[r]
        self.good.append(g)
        self.seal.append(s)
        return i
    def h(self,x):return self.a(0,x)
    def p(self,x,y):return self.a(self.h(x),y)
    def d(self,x):return self.p(0,x)
    def contract(self,l,r):
        v,y=self.node[l]
        _,x=self.node[v]
        return self.a(self.a(x,r),self.a(y,r))
    @lru_cache(None)
    def tick(self,t):
        if self.arity[t]>=0:return t
        l,r=self.node[t]
        if self.arity[l]>=0 and self.arity[r]>=0:
            return self.contract(l,r)
        return self.a(self.tick(l),self.tick(r))
    def shape(self,t):
        # For an ordinary explicit tree, classify children by normality.
        if self.arity[t]>=0:return '-',None,None
        l,r=self.node[t]
        return self.kind(self.arity[l]<0,self.arity[r]<0),l,r
    @staticmethod
    def kind(l,r):return ('F' if r else 'L') if l else ('R' if r else '-')
    @lru_cache(None)
    def finish(self,t,n):
        """Return (value, exact latency) if normal by tick n, else None.
        The two divergence shortcuts never supply any observation label."""
        if self.arity[t]>=0:return t,0
        if n<=0:return None
        l,r=self.node[t]
        a=self.finish(l,n)
        if a is None:return None
        b=self.finish(r,n)
        if b is None:return None
        f,i=a
        z,j=b
        k=max(i,j)
        if self.arity[f]<2:return self.a(f,z),k
        if k==n:return None
        if self.seal[f] and self.q[z] or self.seal[z] and not self.good[f]:return None
        ans=self.finish(self.contract(f,z),n-k-1)
        if ans is None:return None
        v,d=ans
        return v,k+1+d
    @lru_cache(None)
    def view(self,handle):
        """Same shape at a node of a snapshot without expanding other nodes."""
        t,n=handle
        while self.arity[t]<0:
            l,r=self.node[t]
            a,b=self.finish(l,n),self.finish(r,n)
            if a is None or b is None:
                return self.kind(a is None,b is None),(l,n),(r,n)
            f,i=a
            z,j=b
            k=max(i,j)
            if self.arity[f]<2 or k==n:break
            t=self.contract(f,z)
            n-=k+1
        return '-',None,None
