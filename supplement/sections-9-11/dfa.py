"""DFA over a fixed decorated edge alphabet. Compute the entire transition monoid."""
from inline import SLOTS,TAGS,flip
from collections import Counter
ALPH=('r','l','0','0W','0E','0L','0R','1','10L','10R','11L','11R')
START='start'
END='end'
DEAD=None
def step(q,letter):
    c=letter[0]
    if q is None:return
    if q==START:return ('bits','') if c=='1' else None
    if q=='act':
        if c=='r':return END
        q=('bits','')
    if q==END:return 'jump0' if c=='r' else None
    if q=='jump0':return 'jumpr' if c=='0' else None
    if q=='jumpr':return 'history0' if c=='r' else None
    if q=='history0':return 'history' if c=='0' else None
    if q=='history':return {'0':'history','r':'hr'}.get(c)
    if q=='hr':return {'0':'history','r':'reset'}.get(c)
    if q=='reset':return ('bits','') if c=='1' else None
    state,i=q
    if state=='bits':
        if c not in '01':return
        bits=i+c
        if len(bits)<5:return 'bits',bits
        n=int(bits,2)
        return ('launch',n) if n<len(SLOTS) else None
    if state=='tag':
        if i:return ('tag',i-1) if c=='r' else None
        return 'act' if c=='0' else None
    d,s,w,a=SLOTS[i]
    j=TAGS.index((w,flip(d),a))
    if state=='launch':return ('mid',i) if c=='0' else None
    if state=='mid':return ('last',i) if c=='r' else None
    if state=='last':return (d,i) if c=='l' else None
    if state=='base0':return ('baser',i) if c=='0' else None
    if state=='baser':return ('fresh',i) if c=='r' else None
    if state=='fresh':return ('tag',j) if c=='0' else None
    if state=='cell':return ('fresh',i) if letter=='1'+s+a else None
    if state=='rest':return ('cell',i) if c in '1r' else None
    if state=='other':
        return (letter[1],i) if letter in ('0L','0R','0E') else None
    if state.startswith('r'):
        if c=='r':return ('base0',i) if (s,a)==('0','E') else None
        state=state[1]
    elif c=='r':return 'r'+state,i
    if state=='E':return ('E',i) if c=='0' else None
    if state=='R':return ('rest',i) if c=='1' else None
    if state=='L':
        if c=='1':return 'other',i
        if letter=='0W':return 'E',i
        return
    raise ValueError(q)

def minimize():
    states=[START]
    ids={START:0}
    rows=[]
    for q in states:
        row=[]
        for a in ALPH:
            v=step(q,a)
            if v not in ids:ids[v]=len(states);states.append(v)
            row.append(ids[v])
        rows.append(row)
    cls=[int(q==END) for q in states]
    while True:
        parts={}
        nxt=[parts.setdefault((cls[i],*(cls[j] for j in row)),len(parts))
             for i,row in enumerate(rows)]
        if nxt==cls:break
        cls=nxt
    n=len(parts)
    trans=[None]*n
    for i,row in enumerate(rows):trans[cls[i]]=tuple(cls[j] for j in row)
    print('alphabet',len(ALPH),'reachable',len(states),'minimal',n)
    return trans

def monoid(rows):
    n=len(rows)
    assert n<=256
    identity=bytes(range(n))
    tables=[bytes(col)+bytes(256-n) for col in zip(*rows)]
    seen={identity}
    todo=[identity]
    powers=Counter()
    while todo:
        x=todo.pop()
        prod=x+bytes(256-n)
        y=x
        for i in range(1,n+1):
            z=y.translate(prod)
            if z==y:break
            y=z
        else:raise ValueError('nontrivial cycle',x)
        powers[i]+=1
        for a in tables:
            v=x.translate(a)
            if v not in seen:
                seen.add(v)
                todo.append(v)
    print('monoid order',len(seen),'least stable powers',sorted(powers.items()))
if __name__=='__main__':monoid(minimize())
