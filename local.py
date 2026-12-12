"""Standalone literal symbolic derivations. No imports from the simulator.
X,U,W are arbitrary normal trees. Stop before firing any redex headed by
one of them. Every indicated step only needs syntactically normal operands.
"""
S='S'
def h(a):return S,a
def p(a,b):return (h(a),b)
def d(a):return p(S,a)
def root(t):
    args=[]
    while isinstance(t,tuple):
        t,r=t
        args.append(r)
    return t,args[::-1]
def normal(t):
    f,args=root(t)
    if f!=S:return not args
    return len(args)<3 and all(map(normal,args))
def step(call):
    head,args=root(call)
    assert head==S and len(args)==3 and all(map(normal,args))
    a,b,c=args
    return (a,c),(b,c)
def verify():
    X,U,W='X','U','W'
    G=p(h(S),h(S))
    B=p(h(S),S)
    assert step(step((G,X)))==(h(d(X)),(X,d(X)))
    assert step((d(U),W))==(h(W),(U,W))
    assert step((p(U,X),W))==((U,W),(X,W))
    tag=p(G,G)
    for i in range(36):
        J=p(B,h(h(tag)))
        K=p(h(J),S)
        cell=lambda v:p(h(tag),h(v))
        left,right=step(step((K,X)))
        assert (left,right)==((J,h(X)),(X,h(X)))
        a,b=step(left)
        assert b==cell(X)
        a=step(step(a))
        assert a==p(h(h(X)),p(X,h(h(X))))
        c,e=step((a,b))
        assert normal(c)
        assert step(e)==((X,cell(X)),c)
        f,g=step(step((cell(U),W)))
        z=p(U,W)
        assert (f,g)==((tag,z),(W,z))
        for _ in range(i):
            l,f=step(f)
            assert l==h(z)
        assert step(f)==((G,z),(G,z))
        tag=d(tag)
    print('Local symbolic S derivations passed, tag indices 0 through 35')
if __name__=='__main__':verify()
