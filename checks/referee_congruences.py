"""Independent exhaustive equality/disequality search; reads only the Hasse edges."""

import json
from functools import reduce
from itertools import combinations
from pathlib import Path


def main():
    data = json.loads(Path(__file__).with_name("lattice29.json").read_text())
    n = len(data["nodes"])
    vertices = range(n)
    edges = list(map(tuple, data["covers"]))
    upper = [{x} for x in vertices]
    for lo, hi in edges:
        upper[lo].add(hi)
    for _ in vertices:
        upper = [{b for a in reach for b in upper[a]} for reach in upper]
    lower = [{x for x in vertices if y in upper[x]} for y in vertices]

    def lattice_op(pool, key):
        table = []
        for x in vertices:
            row = []
            for y in vertices:
                bounds = sorted(pool[x] & pool[y], key=lambda z: len(key[z]))
                assert bounds and all(z in pool[bounds[0]] for z in bounds)
                row.append(bounds[0])
            table.append(row)
        return table

    join, meet = lattice_op(upper, lower), lattice_op(lower, upper)
    trans = [lambda x, y=y, op=op: op[x][y] for y in vertices for op in (join, meet)]
    pairs = list(combinations(vertices, 2))
    identity = tuple(vertices)

    def force(partition, equalities):
        p = list(partition)
        todo = list(equalities)
        while todo:
            x, y = todo.pop()
            if p[x] == p[y]:
                continue
            small, big = sorted([p[x], p[y]])
            p = [small if label == big else label for label in p]
            todo.extend((t(x), t(y)) for t in trans)
        return tuple(p)

    def generate(p, at, forbidden):
        for pos in range(at, len(pairs)):
            x, y = pairs[pos]
            if p[x] == p[y]:
                continue
            trial = force(p, [(x, y)])
            if all(trial[a] != trial[b] for a, b in forbidden):
                yield from generate(trial, pos+1, list(forbidden))
            forbidden.append((x, y))
        yield p

    all_con = list(generate(identity, 0, []))
    assert len(all_con) == len(set(all_con))
    relations = {frozenset((x,y) for x,y in pairs if p[x] == p[y]): p for p in all_con}
    for relation, p in relations.items():
        assert all(p[t(x)] == p[t(y)] for x,y in relation for t in trans)
    irreducible_con = {rel for rel,p in relations.items() if p != identity
                       and force(identity, set().union(*(r for r in relations if r < rel))) != p}
    assert (n, len(edges), len(all_con), len(irreducible_con)) == (29, 58, 29, 7)

    def principal(x, y):
        return reduce(frozenset.intersection,
                      (r for r in relations if (min(x,y),max(x,y)) in r))

    jir = [(j,lo) for j in vertices if len(neighbours := [a for a,b in edges if b==j]) == 1
           for lo in neighbours]
    mir = [(j,hi) for j in vertices if len(neighbours := [b for a,b in edges if a==j]) == 1
           for hi in neighbours]
    for irreducibles in [jir, mir]:
        images = [principal(x,y) for x,y in irreducibles]
        assert len(images) == len(set(images)) and set(images) == irreducible_con
    witnesses = [x for x,_ in jir if 2*len(upper[x]) <= n]
    assert witnesses == [17, 22]
    w = join[witnesses[0]][witnesses[1]]
    assert w == 27 and upper[w] == {27, 28}
    print("Vertices, order covers, all congruences, join-irreducible congruences:",
          n, len(edges), len(all_con), len(irreducible_con))
    print("Filters by node:", [(x, len(upper[x])) for x,_ in jir])
    print("Coordinate witnesses:", [data["nodes"][x] for x in witnesses],
          "join:", data["nodes"][w], "filter of join:", sorted(data["nodes"][x] for x in upper[w]))
    print("Each of the two principal-congruence maps is bijective.")


def law_sashes():
    """Law's tilings of length four, in the orientation of Sage's cover list."""
    layers = [{""}]
    for width in range(1, 5):
        row = {w+t for w in layers[-1] for t in "bw"}
        if width >= 2:
            row.update(w+"d" for w in layers[-2])
        layers.append(row)
    words = layers[-1]
    edges = set()
    for w in words:
        for i,t in enumerate(w):
            if t == "d":
                edges.add((w,w[:i]+"bb"+w[i+1:]))
            if t == "w":
                if w[i+1:i+2] == "b":
                    edges.add((w,w[:i]+"d"+w[i+2:]))
                else:
                    edges.add((w,w[:i]+"b"+w[i+1:]))
    for direction in [edges, {(v,u) for u,v in edges}]:
        upper = {x: {x} | {b for a,b in direction if a==x} for x in words}
        for _ in words:
            upper = {x:{b for a in reach for b in upper[a]} for x,reach in upper.items()}
        jir = [x for x in words if sum(b==x for a,b in direction)==1]
        witnesses = [x for x in jir if 2*len(upper[x]) <= len(words)]
        common = set.intersection(*(upper[x] for x in witnesses))
        assert len(words) == 29 and len(edges) == 58 and len(common) == 1
        assert set(common) == {x for x in words if len(upper[x])==1}
        assert all(sum(x in edge for edge in direction)==4 for x in words)
        print("Law sash example:", len(jir), "irreducibles,", len(witnesses),
              "witnesses; filter sizes", sorted(len(upper[x]) for x in jir),
              "join of witnesses is the top", sorted(common))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled.")
    main()
    law_sashes()
