"""Check the finite premises of the all-depth no-D invariant in README.md."""
from run import S, A, Seed, Small, bracket


def check(seed):
    root = seed.root
    assert root[1][0]==2 and root[2][0]==2
    # Traverse the actual expanded tree, counting repeated occurrences.
    # A bracket of an application equal to A would already be too small
    # to be produced by any later S step.
    forbidden = bracket(A)
    def walk(t):
        leaves = 0
        stack = [t]
        while stack:
            u = stack.pop()
            assert u != forbidden
            if u is S:
                leaves += 1
            else:
                stack.extend((u[1],u[2]))
        return leaves
    left,right = walk(root[1]),walk(root[2])
    size = walk(A)
    assert left+right==seed.r.size()["leaves"] and size<right
    print("seed sha256",seed.hash)
    print("checked",left+right,"S leaves, no [A]")
    print("A leaves",size,"minimum new right-child leaves",right)


if __name__=="__main__":
    if not __debug__: raise SystemExit("Use standard Python without -O.")
    check(Seed(Small(halts=False)))
