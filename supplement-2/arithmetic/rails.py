"""Finite sign checks for Rails.md. The run lengths are encoded as integers."""
from itertools import product


def bar(word):
    return word.translate(str.maketrans("+-","-+"))


def lock(seed):
    pieces = ["+-"]
    for _ in range(2998):
        seed=(1664525*seed + 1013904223) % 2**32
        pieces.append("+-" if seed >= 2**31 else "-+")
    return "".join(pieces)+"-+"


J,H,Z = lock(1),lock(2),lock(3)


def certificate():
    factors=set()
    for word in (J,bar(J),H,bar(H),Z,bar(Z)):
        assert len(word)==6000
        assert all(word[i]!=word[i+1] for i in range(0,len(word),2))
        for i in range(len(word)-127):
            part=word[i:i+128]
            assert part not in factors
            factors.add(part)
    return len(factors)


def body(role, slots):
    j, h = (J,H) if role == "A" else (bar(J),bar(H))
    return j + "".join(s+h for s in slots)


def weight(word):
    return word.count("+") - word.count("-")


def parameters():
    assert certificate() == 35238
    # Travel through one sample slot table. B_last has the fewest
    # header-only negative slots. Extra slots demonstrate the margin.
    last = body("B", "+-+" + "+"*48)
    header = body("B", "+-+" + "-"*48)
    b = len(last)
    assert b == len(header)
    q = 20
    m = 2*q+3 + Z.count("-") + last.count("-")
    assert last.count("-")+40 < header.count("-")
    k = 100*(b+100)
    return b,q,m,k,last


def barriers():
    b,q,m,k,last = parameters()
    a,c,r,L,d = 2*k,3*k,k-2,k-1,k-5
    assert q < d-1 and m+1 < d-1 < d+1 < L-1
    assert c-a == k and k-(L-1) == 2
    assert k-q < d-1
    assert bar(Z).endswith("-")
    assert r < L < k < a and k+2 < a
    assert m == 1 + last.count("-") + 2*q+2 + Z.count("-")
    assert abs(weight(last)) < 100
    # All cases of a leading reserve or guard, including one discounted F.
    for initial in (k,k-1,k-q-2,0):
        for debt in (k+1,d+1,d,d-1):
            residual = initial-debt
            assert residual < k and residual < L-1
        # A second long debt on the opposite side sees at most two
        # remaining positives of its grant. The next B lock has 3000
        # negatives, or the terminal dummy has no further grant.
        for first in (L,L-1):
            assert initial-first <= 2 < J.count("-")
    return b,k,c,m


def transition_table(height, width):
    """Whole packet grouping, directed join guesses and final mark."""
    assert height >= 5 and height%4 == 1
    assert width >= 12 and width%2 == 0
    role = lambda i,j: "AB"[(i+j)%2]
    w = [width+i for i in range(height)]
    packet = {}
    packet_id = 0
    for i,n in enumerate(w):
        assert role(i,n-2) == "A" and role(i,n-1) == "B"
        for j in range(n):
            if role(i,j) == "A":
                packet_id += 1
            packet[i,j] = packet_id
            if j == 0 and i%2:
                assert packet[i,j] == packet[i-1,w[i-1]-1]
    assert all(p > 0 for p in packet.values())
    guesses = {}
    joins = set()
    checked = set()
    for i in range(height-1):
        for j in range(w[i]):
            assert role(i,j) != role(i+1,j)
            for x,y in ((i,i+1),(i+1,i)):
                checked.add((x,j))
                if role(x,j) != "A":
                    continue
                assert packet[x,j] == packet[x,j+1]
                guess = (y,j+1) if j+1 < w[y] else "end"
                key = (packet[x,j], (y//2)%2)
                assert guesses.setdefault(key,guess) == guess
                assert ((x-1)//2)%2 != ((x+1)//2)%2
                if guess != "end":
                    assert j+1 < w[i]
                    assert role(y,j+1) == "A"
                    joins.add((y,j+1))
        assert role(i+1,w[i]) == "B"
        assert packet[i+1,w[i]] == packet[i+1,w[i]-1]
    # All physical cells except the extra final B are actually compared.
    assert set(packet)-checked == {(height-1,w[-1]-1)}
    for i,n in enumerate(w):
        for j in range(1,n):
            if packet[i,j-1] != packet[i,j]:
                assert (i,j) in joins
    return len(checked),len(joins)


def local():
    # Every outgoing orientation at a full or extra-cell crossing.
    # Tuples contain the runs until the next body.
    b,q,m,k,last = parameters()
    a,c,r,L,d = 2*k,3*k,k-2,k-1,k-5
    pairs = 0
    deleted = 0
    def pair(n,h):
        nonlocal pairs
        assert n == -h
        pairs += abs(n)
    def discard(n):
        nonlocal deleted
        assert n >= 0
        deleted += n
    # First grants up to the paired separator locks.
    pair(r,-r)
    pair(-q,q)
    discard(c-q)
    pair(L,-L)
    pair(-1,1)
    pair(1,-1)
    for s,t in zip(Z,bar(Z)):
        pair(1 if s=="+" else -1,1 if t=="+" else -1)
    # The second grant and the extra body.
    pair(r,-r)
    pair(-q,q)
    discard(c-q)
    pair(L,-L)
    pair(-1,1)
    minus = 1 + last.count("-") + 2*q+2 + Z.count("-")
    pair(m, -minus)
    discard(last.count("+") + 2*r + 2*L +1 + Z.count("+") + m)
    # The D end and Q end continuations.
    pair(-1,1)
    pair(r,-r)
    pair(-a-k,c)
    pair(L,-L)
    pair(-1,1)
    pair(1,-1)
    pair(1,-1)  # the mark against the genuine terminal sign
    return pairs,deleted


def tiny_word(noise="",bad=None,wrong=None):
    # Genuine signs with deliberately smaller constants for exhaustive search.
    # The flags separate headers and the special initial header. No state
    # guessing or tape-machine implementation is assumed by this small test.
    k,q = 107,20
    a,c,r,L = 2*k,3*k,k-2,k-1
    j,h,z = J[:18]+"-+", H[:14]+"-+",Z[:20]+"-+"
    sep = "-"*r+"+"*c+"-"*L+"+-"+bar(z)
    turn = "+"*L+"-+"+z+"+"*r
    def token(row,col):
        first = col == 0
        marked = first and row == 4
        side = (row+col)%2
        x,y = (bar(j),bar(h)) if side else (j,h)
        def s(flag):
            return "-" if flag else "+"
        if side:
            bits = "+"+s(not first)+s(first)+s(row!=1 or not first)
            lead = ("" if first else sep)+"-"*r+"+"*c+"-"*L+"+-"
        else:
            bits = s(not marked)+s(first)+s(not first)+s(row==0 and first)
            color2 = ((row//2)%2 == 1) ^ ((row,col)==wrong)
            lead = "-"*k+("" if first or color2 else turn+"-"*c)
            lead += "+"*L+"-+"+("+" if marked else "")
        if (row,col) == bad:
            bits = "----"
        return lead + x + "".join(bit+y for bit in bits)
    b = len(j)+4*(1+len(h))
    m = 2*q + 3 + z.count("-") + (b+4)//2
    assert m+1<k-5
    U = "+"*r+"-"*q+turn+"-"*q+"+"*L+"-"+"+"*m
    tail = "+"*r+"-"*a
    tail2 = "+"*r+"-"*c+turn+"-"*a
    text = "-"*a
    for row in range(5):
        width = 4+row
        for col in range(width):
            if row == 1 and col == 0:
                padding = text.count("-")+r
            if row == 4 and col == 0:
                mark = len(text)+k+L+2
            if row == 2 and col == 2:
                # A true entry on the verified path.
                text += noise
            text += token(row,col)
            if col == width-1:
                text += U
                if row == 4:
                    text += "+"+"-"*r+"+"*c+"-"*L+"+--"
                elif row%2:
                    text += "-" + tail
                else:
                    text += "+"
            elif (row+col)%2:
                color2 = ((row//2)%2 == 1) ^ ((row,col)==wrong)
                text += tail2 if color2 else tail
    assert text[mark] == "+" and text[-1] == "-"
    return "+"*padding+text, padding+mark, padding


def starts(word,mark):
    # Bit j represents a pair of positions (i,j). The last pair is
    # compulsory. Close under deleting runs of positives on tape two
    # using powers of two. All other transitions consume tape one.
    positive = int("".join("1" if c=="+" else "0" for c in reversed(word)),2)
    negative = ((1<<len(word))-1)^positive
    spans=[]
    mask,span = positive,1
    while mask:
        spans.append((mask,span))
        mask = mask & (mask>>span)
        span*=2
    active=1<<(len(word)-1)
    common=[]
    for i in range(mark,-1,-1):
        if i < mark:
            if word[i]=="+":
                active |= (active>>1)&negative
            else:
                active = (active>>1)&positive
        for mask,span in spans:
            active |= (active>>span)&mask
        if (active>>i)&1:
            common.append(i)
        if not active:
            break
    return common


def literal():
    w,mark,pad = tiny_word()
    common = starts(w,mark)
    assert common == [0],(pad,common[:4])
    # One extra negative, a guard, a long prefix before an extra
    # negative, a reserve and a discounted B gate.
    k,d,L = 107,102,106
    trials = ("-", "-"*(d-1), "+"*(d+1)+"-",
              "+"*d+"-+"+"-"*d, "+"*k+"-"*L+"+-",
              "-"*(L-1)+"+-")
    for noise in trials:
        u,t,p = tiny_word(noise)
        assert not starts(u,t)
    for bad in ((1,2),(2,0),(3,2),(4,2)):
        u,t,p = tiny_word(bad=bad)
        assert not starts(u,t)
    changes = ((1,0),(1,1),(2,1),(2,2),(3,0),(3,1),(4,1),(4,2))
    for pos in changes:
        u,t,p = tiny_word(wrong=pos)
        assert not starts(u,t),pos
    return len(w),pad,len(trials),4,len(changes)


if __name__ == "__main__":
    print("body, k, c, m0",barriers())
    print("pairs and deletions through an extra cell and terminal",local())
    checks = [transition_table(h,w) for h,w in product(range(5,46,4),range(12,60,2))]
    print("row tables, checked tokens, checked joins",len(checks),*map(sum,zip(*checks)))
    print("literal signs, padding, rejected noises, rejected defects, rejected color flips",literal())
