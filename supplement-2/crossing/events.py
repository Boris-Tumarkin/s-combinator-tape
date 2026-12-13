"""Independent checks of the row relation, sign slots, observation and decoder."""
from bisect import bisect_right
from functools import lru_cache
from itertools import product,chain
from pathlib import Path
import sys
from compiler import Compiler,color,PH,END,Z
from read import output,table,match,parse,occurrences
from signs import G,O,_br,_tag,detector
sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"paired"))
from double import Double


def literal():
    d=Double(7,extra=True)
    d.test()
    kids=d.raw.__getitem__
    assert match(d.focus,kids,parse(detector()))
    assert not match(d.focus,kids,parse(detector(11)))
    print("matched genuine S redex and rejected different action")


def plan(c,config,n):
    height=5+4*n
    kinds=["I","S"]+["R"+str(j%4) for j in range(3,height-1)]+["P","F"]
    w=c.width(config)
    rows=[]
    for i,r in enumerate(kinds):
        row=c.row(r,w+i,config)
        rows.append(row)
        if r=="R1":
            config=c.step(config)
    return rows


def certify(c,rows):
    # Choose both horizontal witnesses from the displayed actual rows.
    words=[]
    previous=None
    for i,row in enumerate(rows):
        labels=[]
        if i%2:
            labels.append(c.slots(row[0],(END,END)))
        packets=[]
        for j in range(i%2,len(row),2):
            g=[END,END]
            for z in (i-1,i+1):
                if 0<=z<len(rows):
                    b=rows[z][j]
                    assert b.side=="B"
                    g[color(b.row)-1]=b.outgoing()
            head = rows[i+1][0] if j==len(row)-2 and i%2==0 and i+1<len(rows) else None
            p=c.layout(row[j],row[j+1],tuple(g),head)
            packets.append(p)
            labels.extend(p[2:4])
        if i==0:
            words=packets
        else:
            assert len(labels)==len(previous)+1
            for a,b in zip(previous,labels):
                assert all(x+y!="--" for x,y in zip(a,b))
        previous=labels
    assert packets[-1]==c.bottom
    return words,packets


def compact_event(c,packets):
    # Synthetic reached-shape fixture for the decoder, with exact locks/powers.
    rails=c.rails
    words=[rails.packet(*p) for p in packets]
    @lru_cache(None)
    def ends(w):
        es,n=[],0
        for p in w.pieces:
            n+=p.length if hasattr(p,"length") else (1 if p[0]=="m" else p[1])
            es.append(n)
        return es

    def letter(w,i):
        while hasattr(w,"pieces"):
            es=ends(w)
            j=bisect_right(es,i)
            if j:
                i-=es[j-1]
            w=w.pieces[j]
        return w[0]

    def P(a,b):
        return (("S",a),b)
    def br(x):
        return ("S",x)
    def pointer(j,i):
        if i==words[j].length:
            return P("S",P(pointer(j+1,0),br("S")))
        assert 0<=i<words[j].length
        return ("pos",j,i)
    def advance(x,n):
        k,j,i=x
        assert k=="pos"
        return pointer(j,i+n)
    code={"+":parse(_br(O)),"-":parse(G)}
    def children(t):
        if t=="S":
            return None
        if t[0]=="pos":
            _,j,i=t
            return P(code[letter(words[j],i)],br(advance(t,1)))
        return t
    tag=packets[0][5]
    offset=rails.k+rails.apre.length
    assert letter(words[0],offset)=="m"
    t=pointer(0,offset+1)
    call=(P(br(parse(_tag(tag))),br(t)),P(parse(_tag(9)),br("S")))
    assert match(call,children,parse(detector(tag)))
    return list(output(call,children,table(c),advance))


def inspect(c,config,n):
    rows=plan(c,config,n)
    first,last=certify(c,rows)
    assert first==c.initial(config)
    assert compact_event(c,last)==[e.data() for e in rows[-1]]
    return len(rows),sum(map(len,rows)),last[0][5]


def wrong(c):
    # Wrong proposed top: the first-cell edge cannot be used.
    bad=0
    for h in c.headers("F"):
        x=h.dst[2]
        i=h.dst[1]
        branches=c.by_start["F","B",h.dst]
        assert branches
        for a in c.sym:
            if a!=x:
                assert not any(b.old[i]==a for b in branches)
                bad+=1
    # A changed incoming state, even when its old data are identical.
    r=c.row("F",16,(0,(1,),()))
    a=r[2]
    b=c.row("P",15,(0,(1,),()))[2]
    assert b.side=="B" and a.side=="A"
    g=[END,END]
    g[color(b.row)-1]=b.outgoing()
    f=[END,END]
    def ok():
        return not any(x==y=="-" for x,y in zip(c.slots(a,g),c.slots(b,f)))
    assert not ok()
    f[color(a.row)-1]=a.incoming()
    assert ok()
    g[color(b.row)-1]=END
    assert not ok()
    print("excluded wrong first-column tops",bad,"and two wrong joins")


def check_local(c):
    # Independent finite comparison against a direct prefix replacement.
    count=0
    words=[tuple(v) for n in range(4) for v in product(range(1,c.n+1),repeat=n)]
    for q,x,y in product(range(c.stop+1),words,words):
        config=q,x,y
        row=c.row("F",16,config)
        stacks=[x,y]
        nq=q
        if q!=c.stop:
            i,branches=c.actions[q]
            top=stacks[i][:1]
            nq,repl=branches[top[0] if top else 0]
            stacks[i]=tuple(repl)+stacks[i][1:]
            assert row[0].mark==c.tag(q,top[0] if top else 0)
        else:
            assert row[0].mark==10
        assert row[0].new==nq
        assert [e.new for e in row[1:]]==[c.column((nq,*stacks),j) for j in range(15)]
        count+=1
    print("direct stack replacements and checked columns",count)


if __name__=="__main__":
    literal()
    # Pop left until empty, then push a symbol on the right and stop.
    c=Compiler(2,[(0,[(1,()),(0,()),(0,())]),
                  (1,[(2,(1,)),(2,(2,1)),(2,(1,2))])])
    check_local(c)
    wrong(c)
    config=(0,(1,2),(1,))
    print("slots, k, activation pattern prefix length",c.rails.slots,c.rails.k,len(detector()))
    components=c.components(config)
    print("sample packet, terminal and launch lengths",next(components[0]).length,
          components[1].length,components[2].length)
    assert next(c.compressed(config))[1]==1
    observed=[inspect(c,config,n) for n in range(5)]
    print("rows, tokens, recovered event tag",observed)
    assert [i[-1] for i in observed]==[12,13,11,15,10]
    u=Compiler(1,[(0,[(0,(1,)),(0,(1,1))])])
    assert inspect(u,(0,(),()),3)[2]!=10
    print("nonhalting push example at step 3 has no stop tag in its true row")
