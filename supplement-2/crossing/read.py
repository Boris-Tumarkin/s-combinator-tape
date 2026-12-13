"""Fixed raw pattern matching and output extraction. Independent of reduction.

The argument 'children' is a function from a node to None for S, or to a
(left, right) pair for application. Node IDs need not be hashable.
"""
from signs import detector, G, O, _br


def parse(pattern):
    stack=[]
    for c in reversed(pattern):
        if c=="`":
            stack.append((stack.pop(),stack.pop()))
        else:
            assert c in "S*"
            stack.append(c)
    root,=stack
    return root


def match(t,children,pattern):
    todo=[(t,pattern)]
    while todo:
        x,p=todo.pop()
        if p=="*":
            continue
        lr=children(x)
        if p=="S":
            if lr is not None:
                return False
        else:
            if lr is None:
                return False
            todo.extend(zip(lr,p))
    return True


def occurrences(t,children,tag=10):
    """Return every matching subtree root. No comparison of hole contents."""
    pattern=parse(detector(tag))
    todo=[t]
    while todo:
        x=todo.pop()
        if match(x,children,pattern):
            yield x
        lr=children(x)
        if lr is not None:
            todo.extend(reversed(lr))


def table(compiler):
    """Static decoder constants for a fixed machine. No transition simulation."""
    return (compiler.rails, [(i+1,k[0],k[1]) for i,k in enumerate(compiler.keys)
                              if k[0] in ("data","B")])


def output(event,children,constants,advance=None):
    """For a reached event, yield header then the old and predicted columns.

    Decoding is separate from the raw observer. Its precondition is a
    genuine match on this compiler's history. It does not decide validity.
    """
    sizes,columns=constants
    minus,plus=parse(G),parse(_br(O))

    def path(node,directions):
        for move in directions:
            node=children(node)[move=="R"]
        return node

    x=path(event,"LRR")

    def skip(n):
        nonlocal x
        if advance is not None:  # Optional compressed representation of (RR)^n.
            x=advance(x,n)
            return
        for _ in range(n):
            x=path(x,"RR")

    def token(side):
        slots=[]
        skip(6000)
        for _ in range(sizes.slots):
            field=path(x,"LR")
            if match(field,children,minus):
                slots.append("-")
            elif match(field,children,plus):
                slots.append("+")
            else:
                raise ValueError("Unknown slot sign")
            skip(6001)
        item,=[data for i,key,data in columns if key==side and slots[i]=="-"]
        return item

    # The final row is Q of phase one (color 1). Its header uses plain A2.
    yield token("data")
    while True:
        skip(sizes.bsep.length+sizes.grant.length)
        b=token("B")
        yield b
        if b[1]=="last":
            return
        skip(sizes.tail1.length)
        x=path(x,"RLR")
        skip(sizes.k+sizes.asep.length+sizes.apre.length)
        yield token("data")
