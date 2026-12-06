"""Independent finite checks from explicit orders and full congruence lattices."""


def boolean_fibres():
    elements = [(m,x,y) for m in range(8)
                for x in (range(4) if m in (1,3) else [-1])
                for y in (range(4) if m in (1,5) else [-1])]

    def le(a,b):
        return a[0] & b[0] == a[0] and all(
            u == -1 or v == -1 or u & v == u for u,v in zip(a[1:],b[1:]))

    return elements, le, (6,-1,-1)


def tables(elements, le):
    n = len(elements)
    upper = [{j for j,y in enumerate(elements) if le(x,y)} for x in elements]
    lower = [{i for i in range(n) if j in upper[i]} for j in range(n)]
    assert all(i in upper[i] and (upper[i] & lower[i]) == {i} for i in range(n))
    assert all(upper[j]<=upper[i] for i in range(n) for j in upper[i])

    def unique(bound, directions):
        possible = [x for x in bound if bound <= directions[x]]
        assert len(possible) == 1
        return possible[0]

    join = [[unique(upper[i] & upper[j], upper) for j in range(n)] for i in range(n)]
    meet = [[unique(lower[i] & lower[j], lower) for j in range(n)] for i in range(n)]
    edges = [(i,j) for i in range(n) for j in upper[i]-{i} if len(upper[i]&lower[j])==2]
    return upper, edges, join, meet


def partition(n, pairs):
    classes = list(range(n))
    for x,y in pairs:
        a,b = sorted((classes[x],classes[y]))
        if a != b:
            classes = [a if v == b else v for v in classes]
    return tuple(classes)


def collapse(x,y,join,meet):
    n = len(join)
    p = partition(n,[(x,y)])
    while True:
        eqs = [(i,p[i]) for i in range(n) if i!=p[i]]
        pairs = eqs + [(op[i][k],op[j][k]) for i,j in eqs
                       for op in (join,meet) for k in range(n)]
        new = partition(n,pairs)
        if new == p:
            return p
        p = new


def check_order(instance, expected):
    elems, le, m = instance
    n = len(elems)
    upper, edges, join, meet = tables(elems,le)
    covers_down = [[i for i,b in edges if b==j] for j in range(n)]
    covers_up = [[j for a,j in edges if a==i] for i in range(n)]
    jir = [j for j,c in enumerate(covers_down) if len(c)==1]
    mir = [i for i,c in enumerate(covers_up) if len(c)==1]
    assert sorted(len(upper[j]) for j in jir) == expected
    witness = [j for j in jir if 2*len(upper[j])<=n]
    combined = witness[0]
    for j in witness[1:]:
        combined = join[combined][j]
    assert elems[combined] == m and len(covers_up[combined]) == 1
    principal = {(i,j):collapse(i,j,join,meet) for i,j in edges}

    # Every congruence is the join of its collapsed covers: its classes are
    # convex sublattices, and any two equivalent elements connect by cover
    # chains in the class through their meet. Joins of congruences are the
    # transitive closure of their union, by compatibility with both operations.
    parts = {tuple(range(n))}
    for p in set(principal.values()):
        parts |= {partition(n,[(i,p[i]) for i in range(n)]+[(i,q[i]) for i in range(n)])
                  for q in parts}
    all_parts = sorted(parts)
    def refines(p,q):
        return all(q[i] == q[p[i]] for i in range(n))
    con_lower = [{i for i,p in enumerate(all_parts) if p!=q and refines(p,q)}
                 for q in all_parts]
    con_jir = {q for iq,q in enumerate(all_parts)
               if len([i for i in con_lower[iq]
                       if not any(i in con_lower[j] for j in con_lower[iq])]) == 1}
    for images in ([principal[covers_down[j][0],j] for j in jir],
                   [principal[i,covers_up[i][0]] for i in mir]):
        assert set(images) == con_jir and len(images) == len(con_jir)
    assert (n, len(edges), len(parts), len(con_jir)) == (29, 58, 29, 7)
    upper_edges = {principal[i, covers_up[i][0]]: (i, covers_up[i][0]) for i in mir}
    print("Covers generating the same irreducible congruence (join side / meet side):")
    for j in jir:
        e = (covers_down[j][0], j)
        print(e, "/", upper_edges[principal[e]])
    print("Elements, covers, congruences, join-irreducible congruences:",
          n,len(edges),len(parts),len(con_jir))
    print("Principal filter sizes:",expected,"; join of all half witnesses:",m)
