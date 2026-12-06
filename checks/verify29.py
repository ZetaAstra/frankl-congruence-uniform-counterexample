"""Read the frozen Hasse diagram and compare it to a fresh four-doubling model."""
import argparse
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import check_congruences as con


def day_model():
    labels = [(m,) for m in range(8)]
    order = {(x, y) for x in labels for y in labels if x[0] & y[0] == x[0]}
    for base in ((1, 3), (1, 3), (1, 5), (1, 5)):
        active = {x for x in labels if x[0] in base}
        lo, = [x for x in active if all((x, y) in order for y in active)]
        hi, = [x for x in active if all((y, x) in order for y in active)]
        assert active == {x for x in labels if (lo, x) in order and (x, hi) in order}
        # The Day construction is the induced order in the product with 0<1.
        below = {x for x in labels if (x, hi) in order}
        labels = [x + (d,) for x in labels for d in (0, 1)
                  if x in active or d == int(x not in below)]
        order = {(x, y) for x in labels for y in labels
                 if (x[:-1], y[:-1]) in order and x[-1] <= y[-1]}
    def coordinate(x):
        m, i, j, k, l = x
        return (m, i+2*j if m in (1, 3) else -1, k+2*l if m in (1, 5) else -1)
    return {(coordinate(x), coordinate(y)) for x, y in order}


def get_data():
    rows, le, target = con.boolean_fibres()
    upper, covers, join, _ = con.tables(rows, le)
    generators = [j for j in range(len(rows)) if sum(y == j for _, y in covers) == 1]
    witnesses = [j for j in generators if 2*len(upper[j]) <= len(rows)]
    b, c = witnesses
    assert rows[join[b][c]] == target
    return dict(nodes=[list(row) for row in rows], covers=sorted(map(list, covers)),
                filters={str(j):len(upper[j]) for j in generators}, witnesses=witnesses,
                witness_join=rows.index(target), top=rows.index((7, -1, -1)))


def audit(data):
    rows = list(map(tuple, data['nodes']))
    assert len(set(rows)) == len(rows) == 29
    reach = {(j, j) for j in range(29)} | set(map(tuple, data['covers']))
    for k in range(29):
        reach |= {(i, j) for i in range(29) if (i, k) in reach
                  for j in range(29) if (k, j) in reach}
    assert {(rows[i], rows[j]) for i, j in reach} == day_model()
    assert get_data() == data
    indices = {row:i for i, row in enumerate(rows)}
    def le(x, y):
        return (indices[x], indices[y]) in reach
    upper, _, joins, meets = con.tables(rows, le)
    assert upper[data['witness_join']] == {data['witness_join'], data['top']}
    for op, dual in ((joins, meets), (meets, joins)):
        assert all(op[x][y] != op[x][z] or op[x][dual[y][z]] == op[x][y]
                   for x in range(29) for y in range(29) for z in range(29))
    con.check_order((rows, le, (6, -1, -1)), [7, 7, 15, 15, 15, 15, 25])
    print('Four interval doublings, explicit coordinates and JSON Hasse order agree.')
    print('Both semidistributive laws checked on all triples. The witness join is a coatom.')


def prior_figure():
    # Bruhn--Schaudt, arXiv:1309.3297v2, Figure 2, all rows by inclusion.
    diagram = ["", "1", "2", "3", "4", "5", "6", "12", "13", "23",
               "45", "46", "56", "123", "124", "135", "236", "456",
               "1234", "1235", "1236", "12345", "12346", "12356", "123456"]
    rows = list(map(frozenset, diagram))
    upper, covers, joins, meets = con.tables(rows, lambda x, y: x <= y)
    irr = [j for j in range(len(rows)) if sum(y == j for _, y in covers) == 1]
    counts = {diagram[j]:len(upper[j]) for j in irr}
    assert set(counts) == set('123456')
    good = [j for j in irr if 2*len(upper[j]) <= len(rows)]
    assert {diagram[j] for j in good} == set('456')
    gen_join = joins[joins[good[0]][good[1]]][good[2]]
    assert diagram[gen_join] == '456'
    failure = next((x, y, z) for x in range(len(rows)) for y in range(len(rows))
                   for z in range(len(rows)) if joins[x][y] == joins[x][z]
                   and joins[x][meets[y][z]] != joins[x][y])
    print('Survey Figure 2:', len(rows), 'points; upper filters', counts,
          '; witness join', diagram[gen_join])
    print('Join semidistributivity fails at the triple', tuple(diagram[i] for i in failure))


def other_prior_examples():
    # From Sarvate--Renaud's 27-row table transcribed on MO 138567.
    sarvate = ('123 1236789 12346789 123456789 1234589 12345689 1234567 '
               '12345678 6789 46789 456789 4589 45689 4567 45678 '
               '16789 146789 1456789 24589 245689 2456789 34567 345678 '
               '3456789 12456789 13456789 23456789').split()
    # Van der Hout--Roos, Figure 1, read as supports of matrix rows.
    hout = [''] + ('123 457 1457 123457 467 2467 123467 567 3567 '
                   '123567 4567 14567 24567 124567 34567 134567 234567 1234567').split()
    for name, words in [('Sarvate--Renaud with empty row adjoined', ['']+sarvate),
                        ('Van der Hout--Roos', hout)]:
        rows = list(map(frozenset, words))
        assert len(set(rows)) == len(rows)
        assert all(x | y in rows for x in rows for y in rows)
        _, _, joins, meets = con.tables(rows, lambda x, y: x <= y)
        failures = [(law, x, y, z) for law, op, dual in
                    [('join', joins, meets), ('meet', meets, joins)]
                    for x in range(len(rows)) for y in range(len(rows)) for z in range(len(rows))
                    if op[x][y] == op[x][z] and op[x][dual[y][z]] != op[x][y]]
        assert failures
        law, x, y, z = failures[0]
        print(name, len(rows), 'points in inclusion order;', law, 'semidistributivity fails at',
              (words[x], words[y], words[z]))

    hughes = [
        [(129, 0), (131, 6), (133, 5), (145, 3), (255, 7)],
        [(129, 0), (131, 6), (131, 5), (213, 3), (255, 7)],
        [(129, 0), (131, 62), (133, 61), (145, 59), (131, 55), (133, 47),
         (145, 31), (255, 63), (128, 127)]]
    for expected, spec in zip([19, 21, 29], hughes):
        rows = [inner | (outer << 3) for mask, outer in spec for inner in range(8)
                if mask & (1 << inner)]
        assert len(set(rows)) == len(rows) == expected
        assert all(x | y in rows for x in rows for y in rows)
        assert all(sum(bool(x & (1 << j)) for x in rows) == expected//2 for j in range(3))
        _, _, joins, meets = con.tables(rows, lambda x, y: x & y == x)
        x, y, z = next((x, y, z) for x in range(len(rows)) for y in range(len(rows))
                       for z in range(len(rows)) if joins[x][y] == joins[x][z]
                       and joins[x][meets[y][z]] != joins[x][y])
        print('Hughes', expected, 'in inclusion order: join semidistributivity fails at masks',
              (rows[x], rows[y], rows[z]))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run Python with assertions enabled.')
    parser = argparse.ArgumentParser()
    parser.add_argument('--export', action='store_true')
    target = HERE / 'lattice29.json'
    if parser.parse_args().export:
        target.write_text(json.dumps(get_data(), indent=2) + '\n', encoding='utf-8')
    audit(json.loads(target.read_text(encoding='utf-8')))
    prior_figure()
    other_prior_examples()
