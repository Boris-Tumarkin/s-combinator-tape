"""Independent checker for the recorded short reduction.

No imports from the route finder or its S-term representation. Parse the
ordinary crossing/signs.py grammar and its two-hole detector directly.
"""
from base64 import b64decode
from hashlib import sha256
from pathlib import Path
from zlib import decompress
from example import Small, signs

S = (None,None,True)
HOLE = (None,None,False)


def make(u,v):
    # A normal application has normal children and a left child of
    # the form S or S x. A tree is its two children plus this one bit.
    return u,v,u[2] and v[2] and (u is S or u[0] is S)


def parse(stream, pattern=False):
    stack = []
    for char in reversed(stream):
        if char=="S": stack.append(S)
        elif char=="*":
            assert pattern
            stack.append(HOLE)
        else:
            assert char=="`"
            stack.append(make(stack.pop(),stack.pop()))
    assert len(stack)==1
    return stack[0]


def matches(p,t):
    if p is HOLE: return True
    if p is S or t is S: return p is t
    return matches(p[0],t[0]) and matches(p[1],t[1])


def step(t):
    f,z,_ = t
    assert f[2] and z[2] and f is not S and f[0] is not S and f[0][0] is S
    x,y = f[0][1],f[1]
    return make(make(x,z),make(y,z))


def verify(halts):
    r = Small(halts=halts)
    stream = "".join(signs.seed(r.menu,r.end,r.start,r.d))
    t = parse(stream)
    assert t[0][2] and t[1][2] and not t[2]
    print("seed sha256",sha256(stream.encode("ascii")).hexdigest())
    buf = Path(__file__).with_name("schedule.b64").read_bytes()
    schedule = decompress(b64decode(buf))
    print("schedule sha256",sha256(schedule).hexdigest())
    for c in schedule:
        if c==3:
            t = make(step(t[0]),t[1])
        else:
            assert c in (0,1,2)
            t = step(t)
            if c!=2: t = t[c]
    tag = 10 if halts else 11
    assert matches(parse(signs.detector(tag),True),t)
    assert matches(parse(signs.detector(10),True),t) == halts
    assert not t[2] and t[0][2] and t[1][2]
    print("verified",len(schedule),"innermost steps to enabled detector",tag)
    return r, t


if __name__=="__main__":
    if not __debug__: raise SystemExit("Use standard Python without -O.")
    verify(True)
    verify(False)
