"""Verify the finite coset-passport calculations for the order-96 subgroup."""

from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement


def partitions(size, minimum=1):
    """Enumerate weakly increasing tuples with the given sum."""
    if size == 0:
        yield ()
    for part in range(minimum, size + 1):
        for rest in partitions(size - part, part):
            yield (part, *rest)


def passports(index):
    """Enumerate all branch orders and compatible sheet cycle profiles."""
    marked = Counter({2: 3, 3: 1})
    profiles = list(partitions(index))

    def search(orders, used, branch_counts):
        if not orders:
            if branch_counts == marked:
                yield used
            return
        order, *remaining = orders
        for profile in profiles:
            if any(order % length or order // length not in (1, 2, 3)
                   for length in profile):
                continue
            counts = branch_counts + Counter(
                order // length for length in profile if length != order
            )
            if counts <= marked:
                yield from search(remaining, (*used, profile), counts)

    for orders in combinations_with_replacement(range(2, 3 * index + 1), 3):
        if any((96 * index) % order for order in orders):
            continue
        if 1 - sum(Fraction(1, order) for order in orders) != Fraction(1, 6 * index):
            continue
        for profiles_for_orders in search(orders, (), Counter()):
            yield orders, profiles_for_orders


def main():
    expected = {
        2: [((2, 4, 6), ((1, 1), (2,), (2,)))],
        3: [((2, 3, 9), ((1, 1, 1), (3,), (3,)))],
        4: [((2, 3, 8), ((1, 1, 2), (1, 3), (4,)))],
        5: [],
        6: [],
        7: [((2, 3, 7), ((1, 1, 1, 2, 2), (1, 3, 3), (7,)))],
    }
    assert {index: list(passports(index)) for index in range(2, 8)} == expected

    # For index 4 the marked points are {0, infinity, u, v} in the
    # transformed coordinate. Express the ordinary elliptic j using
    # the sum and product of the two finite nonzero points.
    total, product = Fraction(-40, 27), Fraction(16, 27)
    quartic_j = 256 * (total ** 2 - 3 * product) ** 3 / (
        product ** 2 * (total ** 2 - 4 * product)
    )
    assert quartic_j == Fraction(-219488, 729)
    actual_j = Fraction(-2725888, 64827)
    candidates_j = (Fraction(1728), Fraction(0), quartic_j)
    assert actual_j not in candidates_j
    residues = [
        value.numerator * pow(value.denominator, -1, 127) % 127
        for value in (actual_j, *candidates_j)
    ]
    assert residues == [72, 77, 0, 51]
    print("All intermediate passports and the first three j obstructions verified.")

if __name__ == "__main__":
    main()
