"""Compare all feasible slacks with all perfect matchings for the eight binary triples."""
from itertools import combinations, combinations_with_replacement, product

from sympy import Matrix, zeros
from sympy.matrices.normalforms import hermite_normal_form


def matching_supports(triples):
    """With two elements per color, a perfect matching uses exactly two triples."""
    return {
        (i, j) for i, j in combinations(range(len(triples)), 2)
        if all(triples[i][k] != triples[j][k] for k in range(3))
    }


def feasible_slacks(triples):
    """Encode a slack by its two unit positions, allowing them to coincide."""
    size = len(triples)
    demands = [0] * size
    columns = []
    for color, (weight, offset) in enumerate([(15, -15), (10, 20), (6, -6)]):
        for vertex in (0, 1):
            fiber = [i for i, triple in enumerate(triples) if triple[color] == vertex]
            if not fiber:
                # The reduction uses its fixed infeasible instance in this case.
                return set()
            center = fiber[0]
            demands[center] += offset
            for leaf in fiber[1:]:
                col = zeros(size, 1)
                col[leaf], col[center] = weight, -weight
                columns.append(col)
    matrix = Matrix.hstack(*columns) if columns else zeros(size, 0)
    basis = hermite_normal_form(matrix)
    result = set()
    for i, j in combinations_with_replacement(range(size), 2):
        target = Matrix(demands)
        target[i] += 1
        target[j] += 1
        if hermite_normal_form(matrix.row_join(target)) == basis:
            result.add((i, j))
    return result


if __name__ == "__main__":
    triples = list(product((0, 1), repeat=3))
    instances = feasible = witnesses = 0
    for size in range(len(triples) + 1):
        for subset in combinations(triples, size):
            expected = matching_supports(subset)
            actual = feasible_slacks(subset)
            if actual != expected:
                raise AssertionError((subset, actual, expected))
            instances += 1
            feasible += bool(actual)
            witnesses += len(actual)
    print(f"Matched all {instances} instances: {feasible} feasible, {instances-feasible} infeasible.")
    print(f"Compared complete slack sets: {witnesses} matching witnesses.")
