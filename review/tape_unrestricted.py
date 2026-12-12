"""Hostile check of revision 3, Theorem 2: ARBITRARY S reductions, not only innermost.

Question decided exactly, for a start term t, a detector bit k and a depth bound D:
    is there ANY reduct of t, by S contractions at any address with any operands,
    within the budget D, on which the bottom-up automaton sets bit k at the root?

Why this is exact.  Write Red(t) for the set of all reducts of t.  For an application l r:
    Red(l r) =  { l' r' : l' in Red(l), r' in Red(r) }                     (no step at the root)
             +  Red((a r)(b r))   if head reduction of l stops at  S a b    (a step at the root)
Second line: a root step needs the left child in the form S a' b'.  By standardization the
head reduction of l reaches S a b with a ->* a', b ->* b', and it is the unique least
developed such form.  The contractum (a' r')(b' r') of any later root step is a reduct of
(a r)(b r), so its reducts are covered.  S a b cannot take a head step, so the choice is
unique.  Steps inside a, b, r commute with the root step and are done afterwards.
The automaton sets a bit at a node from the label (which children are normal), one bit of
each child, and for the guarded detector the two local predicates IR and IR+ of section 7.1.
Children reduce independently, so "some reduct has bit k" splits into separate questions.
Normal forms are unique and a term has one iff innermost reduction finds it (the rule copies
every operand), so the innermost normaliser below is enough for "this child is normal".

The budget: each contraction AT a position costs one, the two children of a contractum
inherit what is left.  A larger D covers a superset of reductions.

usage: tape_unrestricted.py <draft dir> <alphabet> <L> <D> <guarded 0|1> <word> [<word> ...]
       (the word "-" is the empty word)
"""
import os
import sys
import threading
import time

sys.path.append(os.path.dirname(os.path.abspath(__file__)))
from tape_modelcheck import Terms, encode, scripts, make_move, truth   # noqa: E402  (appends the draft dir)

sys.setrecursionlimit(10 ** 7)
threading.stack_size(200 * 1024 * 1024)


class Any:
    def __init__(self, T, aut, guarded):
        self.T = T
        self.by = {}
        for k, label, l, r in aut.rules:
            self.by.setdefault(k, []).append((label, l, r))
        self.redex = aut.redex if guarded else None
        self.special = aut.special if guarded else None
        self.nf_yes, self.nf_no = {}, {}
        self.yes, self.no = {}, {}
        self.wh = {}
        self.headsteps = 0
        self.cut = 0
        self.headcap = int(os.environ.get('HEADCAP', '64'))

    # ---- innermost normal form within the budget (monotone in d)
    def nf(self, t, d):
        T = self.T
        if T.ar[t] >= 0:
            return t
        y = self.nf_yes.get(t)
        if y is not None and d >= y[1]:
            return y[0]
        n = self.nf_no.get(t, -1)
        if d <= n:
            return None
        l, r = T.node[t]
        res = None
        f = self.nf(l, d)
        if f is not None:
            z = self.nf(r, d)
            if z is not None:
                if T.ar[f] < 2:
                    res = T.a(f, z)
                elif d >= 1:
                    res = self.nf(T.contract(f, z), d - 1)
        if res is None:
            self.nf_no[t] = max(n, d)
        elif y is None or d < y[1]:
            self.nf_yes[t] = (res, d)
        return res

    # ---- head reduction to the form S a b
    def whnf2(self, t):
        """(a, b) if head reduction of t stops at S a b, else None.  Head reduction of a term
        without normal form can run for ever, so it is cut after HEADCAP steps; the number of
        cuts is reported (a cut can only hide reductions, never invent one)."""
        T = self.T
        if t in self.wh:
            return self.wh[t]
        args, x = [], t                       # spine, last argument first
        while x != 0:
            l, r = T.node[x]
            args.append(r)
            x = l
        steps = 0
        while len(args) >= 3 and steps < self.headcap:
            x1, x2, x3 = args.pop(), args.pop(), args.pop()
            args.append(T.a(x2, x3))          # S x1 x2 x3 rest  ->  x1 x3 (x2 x3) rest
            args.append(x3)
            x = x1
            while x != 0:
                l, r = T.node[x]
                args.append(r)
                x = l
            steps += 1
        self.headsteps += steps
        if len(args) >= 3:
            self.cut += 1
        res = (args[1], args[0]) if len(args) == 2 else None
        self.wh[t] = res
        return res

    def local(self, t, d, k):
        """IR / IR+ at an unreduced root: both children must reach normal forms."""
        T = self.T
        l, r = T.node[t]
        f = self.nf(l, d)
        if f is None or T.ar[f] != 2:
            return None
        z = self.nf(r, d)
        if z is None:
            return None
        if k == self.special:
            first = T.node[T.node[f][0]][1]
            if T.ar[first] not in (0, 1) or T.ar[z] != 2 or T.ar[T.node[T.node[z][0]][1]] != 2:
                return None
        return T.a(f, z)

    def nonnormal_with(self, x, d, b):
        if self.T.ar[x] >= 0:
            return False
        return True if b == 0 else self.has(x, d, b)

    def clause(self, t, d, k):
        """First clause of bit k that some reduct  l' r'  (no root step) satisfies, or None."""
        T = self.T
        l, r = T.node[t]
        for label, bl, br in self.by.get(k, ()):
            if label == 'F':
                ok = self.nonnormal_with(r, d, br) and self.nonnormal_with(l, d, bl)
            elif label == 'R':
                ok = bl == 0 and self.nonnormal_with(r, d, br) and self.nf(l, d) is not None
            elif label == 'L':
                ok = br == 0 and self.nonnormal_with(l, d, bl) and self.nf(r, d) is not None
            else:
                ok = False
            if ok:
                return label, bl, br
        return None

    def rootstep(self, t):
        w = self.whnf2(self.T.node[t][0])
        if w is None:
            return None
        r = self.T.node[t][1]
        c = self.T.a(self.T.a(w[0], r), self.T.a(w[1], r))
        return c if self.T.ar[c] < 0 else None

    def has(self, t, d, k):
        """Some reduct of the non-normal term t (budget d) carries bit k at its root."""
        key = (t, k)
        y = self.yes.get(key)
        if y is not None and d >= y:
            return True
        n = self.no.get(key, -1)
        if d <= n:
            return False
        if k == self.redex or k == self.special:
            res = self.local(t, d, k) is not None
        else:
            res = self.clause(t, d, k) is not None
        if not res and d >= 1:
            c = self.rootstep(t)
            if c is not None:
                res = self.has(c, d - 1, k)
        if res:
            if y is None or d < y:
                self.yes[key] = d
        else:
            self.no[key] = max(n, d)
        return res

    # ---- an explicit reduct that carries the bit (only called when has() is True)
    def build(self, t, d, k):
        T = self.T
        l, r = T.node[t]
        if k == self.redex or k == self.special:
            v = self.local(t, d, k)
            if v is not None:
                return v
        else:
            c = self.clause(t, d, k)
            if c is not None:
                label, bl, br = c
                left = self.nf(l, d) if label == 'R' else (l if bl == 0 else self.build(l, d, bl))
                right = self.nf(r, d) if label == 'L' else (r if br == 0 else self.build(r, d, br))
                return T.a(left, right)
        return self.build(self.rootstep(t), d - 1, k)


def main():
    from automaton import Automaton        # the draft's detector, the object under test
    alphabet, L, D, guarded = sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), sys.argv[5] == '1'
    words = ['' if w == '-' else w for w in sys.argv[6:]]
    blank = alphabet[0]
    qs = scripts(alphabet, L)
    aut = Automaton(alphabet, blank, qs + ['dead'], make_move(blank), (), guarded=guarded)
    print('alphabet %r, scripts up to %d crossings: %d machines; %s detector, %d bits, %d clauses'
          % (alphabet, L, len(qs), 'GUARDED' if guarded else 'plain', len(aut.bits), len(aut.rules)),
          flush=True)
    false_pos = missed = 0
    for word in words:
        t0 = time.time()
        T = Terms()
        root = encode(T, alphabet, word)
        chk = Any(T, aut, guarded)
        yes = no = 0
        for q in qs:
            bit = aut.bits[('go', q, 'R')]
            want = truth(word, q, blank)
            got = chk.has(root, D, bit)
            if got and not want:
                false_pos += 1
                tree = chk.build(root, D, bit)
                aut.start = bit
                print('  FALSE POSITIVE word %r script %r; explicit reduct built, the draft\'s own '
                      'accepts() on it says %s' % (word, q, aut.accepts(T, tree)), flush=True)
            if want and not got:
                missed += 1
                print('  true script not reached: word %r script %r' % (word, q), flush=True)
            yes += got
            no += not got
        print('word %-6r budget %d: accepted in some reduct %d, in no reduct %d; terms %d, questions %d, '
              'head steps %d (cut %d), %.0f s' % (word, D, yes, no, len(T.node), len(chk.yes) + len(chk.no),
                                                  chk.headsteps, chk.cut, time.time() - t0), flush=True)
    print('TOTAL false positives %d, true scripts not reached within the budget %d' % (false_pos, missed))


if __name__ == '__main__':
    th = threading.Thread(target=main)
    th.start()
    th.join()
