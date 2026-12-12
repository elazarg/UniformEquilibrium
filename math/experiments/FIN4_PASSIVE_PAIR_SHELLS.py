"""Find sign-uniform pair supports for fixed-increment price exteriors.

Run python3 math/experiments/FIN4_PASSIVE_PAIR_SHELLS.py. Work in the printed
W labels. For each designated set of controlled rows enumerate supports
compatible with nonnegative singleton payoffs at some strict magnitudes with
those signs. A price mark (i,jk) needs i controlled and outside {j,k}.
No degree or equilibrium conclusion is inferred from the computation alone.
"""

from itertools import combinations

from FIN4_SINGLETON_SIGN_CLASSES import EDGES, WITNESSES


def choices(matrix, controlled_count):
    players = tuple(range(4))
    choices_found = []
    for controlled in combinations(players, controlled_count):
        possible = [
            support for support in range(1, 16)
            if all(support == 1 << i or any(
                matrix[i][j] > 0 and support & (1 << j) for j in players
            ) for i in controlled)
        ]
        pairs = [pair for pair in combinations(players, 2)
                 if any(i not in pair for i in controlled)]
        for count in range(1, len(pairs) + 1):
            hit = []
            for selected in combinations(pairs, count):
                if all(any(all(support & (1 << j) for j in pair) for pair in selected)
                       for support in possible):
                    hit.append(tuple((min(i for i in controlled if i not in pair), *pair)
                                     for pair in selected))
            if hit:
                free = tuple(i for i in players if i not in controlled)
                choices_found.append((count, free, min(hit)))
                break
    return min(choices_found) if choices_found else None


def format_choice(choice):
    if choice is None:
        return '-'
    _, free, marks = choice
    return ''.join(map(str, free)) + ' ' + ','.join(f'{i}@{j}{k}' for i, j, k in marks)


def main():
    print('W  free rows and marked passive coordinates (3 controlled; 2 controlled)')
    for label, entries in enumerate(WITNESSES, 1):
        matrix = [[0] * 4 for _ in range(4)]
        for (i, j), value in zip(EDGES, entries):
            matrix[i][j] = value
        print(label, format_choice(choices(matrix, 3)), format_choice(choices(matrix, 2)))


if __name__ == '__main__':
    main()
