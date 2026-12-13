"""An explicit synchronized reading. Two cursors over ONE physical word."""
from example import Small, letters, J,H,Z,bar

LEFT, RIGHT, BOTH = 1,2,3


class Reading:
    def __init__(self, r):
        self.word = "".join(letters(w) for w in (r.start,*r.route,r.end))
        self.cursor = [0,0]
        self.ops = bytearray()
        s = self.word
        p,k,q,L,R,c,m = r.padding,r.k,r.q,r.L,r.r,r.c,r.m0
        # Spend the faster copy's padding, then pay every negative until
        # that copy's fixed second-header grant from the other padding.
        self.solo(1,p)
        pay = p
        while pay:
            if s[self.cursor[1]]=="-":
                pay -= 1
                self.pairs(1)
            else:
                self.solo(1,1)
        self.pairs(c)
        self.pairs(L+2)

        for i,row in enumerate(r.rows[:-1]):
            for j in row:
                # During one pass through a pair of rows, the slower
                # reader remains on row i and the faster on row i+1.
                A = (i+j)%2
                B = 1-A
                a,b = (r.slot(u,j) for u in (i+A,i+B))
                if (i+A,j)==(4,0):
                    self.solo(A,1)
                self.pairs(len(J))
                for x,y in zip(a,b):
                    if x==y=="+":
                        self.solo(A,1)
                        self.solo(B,1)
                    else:
                        self.pairs(1)
                    self.pairs(len(H))
                if j+1 != len(row):
                    # The two colors put the separator on opposite sides
                    # of the packet boundary. Both use these same pairings.
                    self.pairs(2*(R+c+L+2)+len(Z))
            # The old last B is on the slower copy. The faster copy has
            # the extra B after its new penultimate A.
            for turn in range(2):
                self.pairs(R+q)
                self.solo(1,c-q)
                self.pairs(L)
                self.pairs(2+len(Z) if turn==0 else 1)
            # Meet just after both U segments, paying the extra B and U
            # out of the old U's final positive run.
            payment = 1+r.b+r.U.length
            due = s[self.cursor[1]:self.cursor[1]+payment].count("-")
            assert due <= m
            for _ in range(payment):
                if s[self.cursor[1]]=="-": self.pairs(1)
                else: self.solo(1,1)
            self.solo(0,m-due)
            self.pairs(1+R+c+L+2)
        assert self.cursor == [s.index("m"),len(s)-1]
        self.pairs(1)

    def pairs(self,n):
        a,b = self.cursor
        s = self.word
        assert a+n<=len(s) and b+n<=len(s)
        assert bar(s[a:a+n].replace("m","+")) == s[b:b+n].replace("m","+"), (a,b,n)
        self.ops.extend(bytes([BOTH])*n)
        self.cursor = [a+n,b+n]

    def solo(self,i,n):
        a = self.cursor[i]
        assert self.word[a:a+n].replace("m","+") == "+"*n, (i,a,n)
        self.ops.extend(bytes([i+1])*n)
        self.cursor[i] += n


if __name__ == "__main__":
    if not __debug__: raise SystemExit("Use standard Python without -O.")
    for large in (False,True):
        g = Reading(Small(large=large))
        print("signs",len(g.word),"reading moves",len(g.ops))
