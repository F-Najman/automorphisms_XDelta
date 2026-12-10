"""Reproduce the exact Fourier samples in Level63HeckeAt127Coefficients.lean."""

DIVISORS = (1, 3, 7, 9, 21, 63)
EXPONENTS = (
    (-1, 4, 1, -1, 0, 1),
    (0, 2, 0, 0, 2, 0),
    (1, 0, -1, 1, 4, -1),
    (0, 1, 0, 0, 0, 3),
    (0, 0, 0, 3, 1, 0),
    (0, 1, 3, 0, 0, 0),
    (3, 0, 0, 0, 1, 0),
)
ORDERS = (3, 2, 1, 8, 2, 1, 1)
PIVOTS = (1, 2, 3, 4, 5, 7, 8, 10, 14)
INDICES = tuple(127 * pivot for pivot in PIVOTS)
EXPECTED = (
    (4, -4, 0, 4, 8, 4, 4, -24, -4),
    (0, 8, 0, 0, -16, 0, -8, 0, 8),
    (4, -4, 0, 4, 8, 4, 4, -24, -4),
    (0, 0, 0, 0, 0, 0, -16, 0, 16),
    (0, -16, 0, 0, 0, 0, 0, 0, 0),
    (-16, 0, 0, 16, 0, 16, 48, 0, -48),
    (-16, 48, 0, -80, 0, 112, 0, 0, 0),
)


def nonconstant_euler_terms(divisor, precision):
    """Return the signed terms in Euler's pentagonal series after q → q^divisor."""
    for k in range(1, precision + 1):
        first = divisor * k * (3 * k - 1) // 2
        if first >= precision:
            break
        sign = 1 if k % 2 == 0 else -1
        yield first, sign
        second = first + divisor * k
        if second < precision:
            yield second, sign


def multiply(series, terms):
    """Truncated product by 1 plus the given nonconstant terms."""
    result = series.copy()
    for shift, sign in terms:
        for n in range(shift, len(series)):
            result[n] += sign * series[n - shift]
    return result


def divide(series, terms):
    """Solve (1 + sum of nonconstant terms) times the result = series."""
    result = []
    for n, value in enumerate(series):
        correction = sum(sign * result[n - shift] for shift, sign in terms if shift <= n)
        result.append(value - correction)
    return result


def eta_samples(exponents, order):
    precision = max(INDICES) + 1
    series = [0] * precision
    series[order] = 1
    for divisor, exponent in zip(DIVISORS, exponents, strict=True):
        terms = tuple(nonconstant_euler_terms(divisor, precision))
        operation = multiply if exponent > 0 else divide
        for _ in range(abs(exponent)):
            series = operation(series, terms)
    return tuple(series[n] for n in INDICES)


def main():
    actual = tuple(eta_samples(row, order) for row, order in zip(EXPONENTS, ORDERS, strict=True))
    for index, (computed, expected) in enumerate(zip(actual, EXPECTED, strict=True)):
        if computed != expected:
            raise SystemExit(f"unexpected Fourier coefficients for eta quotient {index}: {computed}")
    print(f"Verified {len(EXPECTED) * len(INDICES)} exact eta coefficients.")


if __name__ == "__main__":
    main()
