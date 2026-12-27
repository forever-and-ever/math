#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.13"
# ///
"""Cover the real interval for the backward descent in audits/parity-shears.md."""

from fractions import Fraction

# Linear forms at ε = 0 from the right: value, coefficient of ε.
type Form = tuple[int, int]

ZERO = (0, 0)


def mix(m: int, x: Form, n: int, y: Form) -> Form:
    return m * x[0] + n * y[0], m * x[1] + n * y[1]


def last(x: Form, y: Form) -> int:
    """Largest k with x - k y strictly positive at 0+."""
    k = x[0] // y[0]
    return k - int(mix(1, x, -k, y) <= ZERO)


def restrict(width: Fraction, *guards: Form) -> Fraction:
    """Keep all weak inequalities and the strict ones holding at 0+."""
    for g in guards:
        if g < ZERO:
            raise ValueError("invalid descent guard")
        if g[1] < 0:
            width = min(width, Fraction(g[0], -g[1]))
    return width


def sweep(q: int, left: Fraction, slope: int) -> Fraction:
    """Certify a point (slope 0) or an open interval (slope 1)."""
    a0, b0 = (left.denominator, 0), (left.numerator, slope)
    stop = 1 if left < 1 else 2
    bound = Fraction(stop * a0[0] - b0[0])
    height = mix(4 * q, a0, 3, b0)
    best = Fraction(0)

    def search(a: Form, b: Form, spare: int, width: Fraction, depth: int) -> None:
        nonlocal best
        for j in range(spare + 1):
            h = mix(1, b, 2 * j, a)
            small = mix(1, height, -4 * q - 6, h)
            if small > ZERO:
                best = max(best, restrict(width, small))
                continue
            for n in range(last(mix(q, a, 0, b), h), 0, -1):
                t = mix(q, a, -n, h)
                if t <= ZERO:
                    raise ValueError("translation crossed zero")
                if mix(4 * q, t, -4, height) > ZERO:
                    break
                cap = restrict(width, t)
                if cap <= best:
                    continue
                ready = mix(1, h, -1, t)
                low = mix(1, height, -4 * q - 6, t)
                if ready >= ZERO and low > ZERO:
                    best = max(best, restrict(cap, ready, low))
                if t[0] == 0:
                    continue
                k = last(mix(q, h, 0, t), mix(2, t, 0, h))
                u = mix(q, h, -2 * k, t)
                if u <= ZERO:
                    raise ValueError("lower shear crossed infinity")
                cap = restrict(cap, u)
                drop = mix(1, height, -1, mix(4 * q, t, 3, u))
                if ready >= ZERO and drop > ZERO:
                    best = max(best, restrict(cap, ready, drop, mix(2, t, -1, u)))
                if k >= 1 and depth > 1 and cap > best:
                    search(t, u, min(k - 1, q // 2), cap, depth - 1)

    for depth in range(1, 9):
        search(a0, b0, q // 2, bound, depth)
        if best > 0:
            return left + best / a0[0]
    raise ValueError((q, left, slope))


def cover(q: int) -> int:
    left = Fraction(0)
    intervals = 0
    while left < 2:
        if left not in (0, 1):
            sweep(q, left, 0)
        left = sweep(q, left, 1)
        intervals += 1
    return intervals


if __name__ == "__main__":
    for base in (5, 7, 9, 11, 13, 17, 19, 23, 25, 29, 31):
        print(f"{base}: {cover(base)} open intervals")
