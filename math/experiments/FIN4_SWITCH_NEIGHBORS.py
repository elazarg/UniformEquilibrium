"""Run python3 math/experiments/FIN4_SWITCH_NEIGHBORS.py from the repository root."""
from fractions import Fraction
from itertools import combinations, permutations, product
from math import prod
from pathlib import Path

from FIN4_JOINING_TREE_CENSUS import cube, face_events, fan_events, hexagon_events, masks, relabel, tree_events
from FIN4_RETURN_TO_A_SURE_FACE_CENSUS import face_possible
from FIN4_SEVERAL_ADVERSE_CORNERS_CENSUS import pack_events
from FIN4_SINGLE_ADVERSE_THREE_RATIOS import ratio_events
from FIN4_SINGLETON_SIGN_CLASSES import EDGES, WITNESSES, det
from FIN4_THREE_RATIO_SURE_OBSTRUCTIONS import PLAYERS, differences, magnitudes, surviving_square, three_mixers_excluded

SEEDS = {29816235: (4189756478, 2), 29816202: (1653271633, 16),
         29816106: (1633130505, 1), 29815978: (1352211747, 1),
         29815210: (567474459, 2), 29818282: (571629558, 8),
         29799850: (4261503153, 16), 29783466: (3229363638, 8),
         30340522: (3690375235, 1), 96925098: (1874450161, 4)}
SECOND = {
    35953851: (1681583558, 2),
    35953841: (3254134080, 16),
    35953833: (1084170054, 4),
    35953817: (685532962, 1),
    35953913: (2692888265, 1),
    35954105: (966662904, 32),
    35949753: (3422776625, 2),
    35962041: (1854618483, 8),
    35921081: (4260538146, 2),
    44342457: (417112396, 4),
    52731065: (1760193910, 1),
    170171577: (815846699, 1),
    127694820: (631725053, 16),
    127694818: (224962919, 128),
    127694758: (2808044772, 8192),
    127694694: (1019277335, 16),
    127694566: (3085180704, 8192),
    127693798: (1722491022, 2),
    127686630: (1365999516, 2),
    127678438: (949994505, 256),
    126646246: (1275434804, 512),
    119306214: (51513103, 8192),
}
SECOND_SMALL = [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 1, 1, 1, 1, 3, 1, 1, 1, 1, 1, 5, 10, 4, 1, 1, 1, 2, 1]
CYCLES = {265517860: (3819758289, 32), 265518884: (724012240, 4),
          265780004: (3519728230, 2048), 265781028: (1634869162, 16),
          251898834: (2586883839, 4096), 251899858: (1351436518, 256),
          252160978: (4134954274, 4), 252162002: (3625955042, 4096),
          66814857: (4023395884, 2), 66815881: (2128754542, 64),
          67077001: (2796146059, 1024), 67078025: (372972892, 256),
          53171071: (3984254079, 4), 53172095: (2568658358, 256),
          53433215: (209952889, 2), 53434239: (483790994, 4)}
SMALL = [2, 1, 3, 1, 2, 1, 1, 1, 1, 1, 1, 1, 3, 1, 1, 1, 1, 1, 1, 1, 3, 1, 1, 1, 3, 2, 1, 2]


def excludes_all_sure(d):
    for s in range(1, 16):
        assert any((1 if s & i else -1)*d[i][s & ~i] < 0 for i in PLAYERS)
    for i in PLAYERS:
        rivals = [j for j in PLAYERS if j != i]
        assert not surviving_square(d, i, rivals) and three_mixers_excluded(d, i, rivals)


def benchmark(edges):
    d = differences(29816235, edges, [12*v for v in SMALL])
    g = {(1 << i, 1 << j): v for (i, j), v in zip(EDGES, WITNESSES[6])}
    for j in PLAYERS:
        assert any(g[i, j] < 0 < d[i][j] for i in PLAYERS if i != j)
    pairs = [(i, j) for i, j in combinations(PLAYERS, 2)
             if g[i, j]*d[i][j] > 0 and g[j, i]*d[j][i] > 0]
    assert pairs == [(2, 8)]

    def residuals(odds, prices):
        result = []
        for i in PLAYERS:
            total = joining = passive = 0
            for m in range(1, 16):
                if m & i:
                    continue
                mass = prod(odds[j] for j in PLAYERS if m & j)
                total += mass
                joining += mass*d[i][m]
                passive += mass*(g[i, m] if m.bit_count() == 1 else prices.get((i, m), 0))
            result.append(passive-total*joining)
        return result

    pair = {1: 0, 2: Fraction(1, 4), 4: 0, 8: Fraction(1, 4)}
    assert residuals(pair, {}) == [Fraction(43, 64), 0, Fraction(81, 64), 0]
    prices = {(4, 10): -30, (1, 10): -37, (2, 9): 79, (8, 3): 26, (4, 11): 24}
    assert residuals(pair, prices)[2] < 0
    triple = {1: Fraction(1, 4), 2: 1, 4: 0, 8: 1}
    assert residuals(triple, prices) == [0, 0, Fraction(1, 4), 0]
    for h, divided_loss in [(1, -60), (8, -4)]:
        floor = min(-1, *(g[h, j] for j in PLAYERS if j != h),
                    *(prices.get((h, m), 0) for m in range(1, 16) if not m & h))
        assert divided_loss < floor


def verify_missed_direction(edges):
    d = differences(37002425, edges, SECOND_SMALL)
    excludes_all_sure(d)
    matrix = [[-d[i].get(j, 0) for j in PLAYERS] for i in PLAYERS]
    assert matrix == [[0, -1, 1, 1], [-1, 0, 3, 1], [1, -1, 0, -1], [1, -1, -1, 0]]
    singular = [s for n in (2, 3, 4) for s in combinations(range(4), n)
                if not det([[matrix[i][j] for j in s] for i in s])]
    assert singular == [(0, 1, 3)]
    assert all(any(row[j] < 0 for row in matrix) for j in range(4))
    assert sum(matrix[2][j] for j in singular[0]) < 0
    identity = [[int(i == j) for j in range(4)] for i in range(4)]
    target = (1000000, 10000, 100, 1)
    degree = 0
    for mask in range(16):
        M = [matrix[k] if mask >> k & 1 else identity[k] for k in range(4)]
        determinant = det(M)
        numerator = [det([[target[i] if j == k else M[i][j] for j in range(4)]
                          for i in range(4)]) for k in range(4)]
        if not determinant:
            assert any(numerator)  # The target is outside this singular range.
            continue
        slack = []
        for k in range(4):
            other = identity[k] if mask >> k & 1 else matrix[k]
            slack.append(determinant*(sum(v*x for v, x in zip(other, numerator))
                                       -determinant*target[k]))
        assert min(slack) != 0
        if min(slack) > 0:
            degree += 1 if determinant > 0 else -1
    assert degree == -1
    singleton = {(1 << i, 1 << j): v for (i, j), v in zip(EDGES, WITNESSES[6])}
    assert all(any(singleton[i, j] < 0 < d[i][j] for i in PLAYERS if i != j)
               for j in PLAYERS)
    pairs = [(i, j) for i, j in combinations(PLAYERS, 2)
             if singleton[i, j]*d[i][j] > 0 and singleton[j, i]*d[j][i] > 0]
    assert pairs == [(2, 4)]
    p, q = Fraction(singleton[4, 2], d[4][2]), Fraction(singleton[2, 4], d[2][4])
    leading = singleton[1, 2]*p+singleton[1, 4]*q - (p+q)*(p*d[1][2]+q*d[1][4])
    assert (p, q, leading) == (1, Fraction(2, 3), Fraction(-29, 9))


def main():
    edges = cube(4)
    lookup = {edge: k for k, edge in enumerate(edges)}

    def orbit(w):
        return {relabel(w, p, edges, lookup) for p in permutations(range(4))}

    events = [masks(e) for e in face_events(4, edges, True)]
    events.extend(masks(e) for e in fan_events(4, edges))
    events.extend((m, v) for _, _, _, m, v in tree_events(edges))
    events.extend(e for _, e in pack_events(edges, True))
    events.extend(e for e, _ in ratio_events(edges))
    events.extend(masks(e) for tri in combinations(range(4), 3) for e in hexagon_events(edges, tri))
    previous = set().union(*(orbit(w) for w in (61845503, 61582335, 61845494, 61582326)))
    for name in ('FIN4_SPARSE_ADVERSE_OBSTRUCTION_SEEDS.txt', 'FIN4_POSITIVE_BLANK_OBSTRUCTION_SEEDS.txt'):
        for row in Path(__file__).with_name(name).read_text().splitlines():
            previous.update(orbit(int(row.split()[0])))
    fresh = set()
    selected = set()
    for k in range(28):
        w = 29816234 ^ (1 << k)
        if w in previous or not face_possible(w, edges) or any(w & m == v for m, v in events):
            continue
        unit = differences(w, edges, [1]*28)
        assert any(surviving_square(unit, h, [i for i in PLAYERS if i != h]) for h in PLAYERS)
        selected.add(w)
        variants = orbit(w)
        assert len(variants) == 24 and fresh.isdisjoint(variants)
        fresh.update(variants)
        seed, factor = SEEDS[w]
        values = [v if w >> j & 1 else factor*v for j, v in enumerate(magnitudes(seed))]
        excludes_all_sure(differences(w, edges, values))
    assert selected == set(SEEDS) and len(fresh) == 240
    excludes_all_sure(differences(29816235, edges, SMALL))
    benchmark(edges)
    volunteers = 1 | 2
    cycles = set()
    new_cycles = set()
    for f, g, bfree, cfree in product((False, True), repeat=4):
        w = 0
        for k, (s, t) in enumerate(edges):
            i = s ^ t
            if i in (1, 2):
                mate = volunteers ^ i
                gain = True if not s & mate else bool(s & 4) ^ f
            elif i == 4:
                gain = bool(s & 8) ^ g if s & volunteers else bfree
            else:
                gain = ((s & volunteers) == volunteers) ^ (not (f ^ g)) if s & volunteers else cfree
            w |= gain << k
        assert not any(w & m == v for m, v in events) and face_possible(w, edges)
        variants = orbit(w)
        assert len(variants) == 12 and variants.isdisjoint(previous | fresh | new_cycles)
        new_cycles.update(variants)
        cycles.add(w)
        unit = differences(w, edges, [1]*28)
        # With either volunteer sure, all rivals at 1/2 is an actual Nash product.
        # The owner's empty centered insertion is zero.
        for h in (1, 2):
            assert all(sum(val for m, val in unit[i].items() if m & h) == 0
                       for i in PLAYERS if i != h)
            assert sum(unit[h].values()) > 0
        seed, factor = CYCLES[w]
        values = [v if w >> j & 1 else factor*v for j, v in enumerate(magnitudes(seed))]
        excludes_all_sure(differences(w, edges, values))
    assert cycles == set(CYCLES) and len(new_cycles) == 192
    second = set()
    more = set()
    for original in (35953849, 127694822):
        for k in range(28):
            w = original ^ (1 << k)
            if w in previous | fresh | new_cycles or not face_possible(w, edges):
                continue
            if any(w & m == v for m, v in events):
                continue
            unit = differences(w, edges, [1]*28)
            if not any(surviving_square(unit, h, [i for i in PLAYERS if i != h]) for h in PLAYERS):
                continue
            variants = orbit(w)
            if more & variants:
                assert variants <= more
                continue
            second.add(w)
            more.update(variants)
            if w == 37002425:
                verify_missed_direction(edges)
            else:
                seed, factor = SECOND[w]
                vals = [v if w >> j & 1 else factor*v for j, v in enumerate(magnitudes(seed))]
                excludes_all_sure(differences(w, edges, vals))
    assert second == set(SECOND) | {37002425}
    print('The second switch roster contributes', len(second), 'orbits and', len(more), 'labels.')
    print('The 16 two-cycle words add 192 further disjoint labels.')
    print('All ten neighbors supply disjoint new obstructions, giving 240 labels.')
    print('29816235 W7 has a two-owner and a separately forced three-owner benchmark.')


if __name__ == '__main__':
    main()
