"""Compare perfect matchings and column-lattice certificates for all q=2 instances."""
from itertools import combinations, product
from sympy import Matrix, zeros
from sympy.matrices.normalforms import hermite_normal_form


def perfect_matching(triples):
    return any(all(first[color] != second[color] for color in range(3))
               for first, second in combinations(triples, 2))


def feasible(triples):
    size = len(triples)
    demands = [0] * size
    columns = []
    for color, (weight, offset) in enumerate([(15, -15), (10, 20), (6, -6)]):
        for vertex in (0, 1):
            fiber = [i for i, e in enumerate(triples) if e[color] == vertex]
            if not fiber:
                return False
            center = fiber[0]
            demands[center] += offset
            for leaf in fiber[1:]:
                col = zeros(size, 1)
                col[leaf], col[center] = weight, -weight
                columns.append(col)
    flows = Matrix.hstack(*columns) if columns else zeros(size, 0)
    basis = hermite_normal_form(flows)
    # Every nonnegative integer slack of sum two is e_i + e_j, including i = j.
    for i in range(size):
        for j in range(i, size):
            target = Matrix(demands)
            target[i] += 1
            target[j] += 1
            if hermite_normal_form(flows.row_join(target)) == basis:
                return True
    return False


if __name__ == "__main__":
    all_triples = list(product((0, 1), repeat=3))
    total = 0
    yes = 0
    for size in range(9):
        for triples in combinations(all_triples, size):
            expected = perfect_matching(triples)
            if feasible(triples) != expected:
                raise AssertionError(triples)
            total += 1
            yes += expected
    print(f"Matched all {total} instances: {yes} feasible, {total - yes} infeasible.")
