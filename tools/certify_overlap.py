#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.13"
# ///
"""Enumerate the trace windows of audits/overlap-trace.md over the rationals."""

from collections.abc import Iterator
from fractions import Fraction as Q
from functools import cache
from itertools import combinations_with_replacement, product
from math import isqrt
from typing import NamedTuple

type Matrix = tuple[int, int, int, int]


def passes(x: Q, sign: int) -> bool:
    d = x.denominator
    return x > 0 and (sign < 0 or x > 4) and d * x >= (d + sign) ** 2


def exceeds(x: Q, bound: Q) -> bool:
    """Is the preserving eigenvalue ratio above the bound?"""
    return bound < 1 or x * bound > (bound + 1) ** 2


def radical(x: Q) -> Q:
    value = Q(isqrt(x.numerator), isqrt(x.denominator))
    assert value**2 == x
    return value


@cache
def square_class(x: Q) -> int:
    n = abs(x.numerator) * x.denominator
    i = 2
    while i * i <= n:
        while n % (i * i) == 0:
            n //= i * i
        i += 1
    return n if x >= 0 else -n


@cache
def spectrum(cap: Q, sign: int) -> tuple[Q, ...]:
    values = {
        Q(n, d)
        for d in range(1, int(cap) + 3)
        for n in range((d + sign) ** 2, int(cap * d) + 1)
    }
    return tuple(sorted(x for x in values if passes(x, sign)))


@cache
def partners(cap: Q, square: int) -> tuple[Q, ...]:
    return tuple(z for z in spectrum(cap, 1) if square_class(z) == square)


def powers(x: Q, sign: int) -> Iterator[tuple[Q, Q, int]]:
    """Cayley–Hamilton coefficients of M^i for tr M = x and det M = sign·x."""
    a, b = Q(1), Q(0)
    for i in range(1, 6):
        yield a, b, i
        a, b = a * x + b, -sign * x * a


class Frame(NamedTuple):
    s: int
    t: int
    x: Q
    y: Q
    z: Q

    @property
    def join(self) -> Q:
        return radical(self.x * self.y * self.z)

    @property
    def defect(self) -> Q:
        return (
            4 * self.s * self.t - self.t * self.x - self.s * self.y - self.z + self.join
        )

    def reflect(self) -> Q:
        return self.x * self.y + self.z - 2 * self.join

    def powers_pass(self) -> bool:
        s, t, x, y, z = self
        if not (passes(x, s) and passes(y, t) and passes(z, s * t)):
            return False
        join = self.join
        for (a, b, i), (c, d, j) in product(powers(x, s), powers(y, t)):
            if i + j > 6:
                continue
            trace = a * c * join + a * d * x + b * c * y + 2 * b * d
            if trace <= 0 or not passes(trace**2 / (x**i * y**j), s**i * t**j):
                return False
        return True

    def rational_test(self) -> bool:
        u = square_class(self.x * (self.x - 4 * self.s))
        v = square_class(-self.x * self.y * self.defect)
        for p, m in ((2, 8), (3, 9)):
            if not any(
                (a % p or b % p or c % p) and (a * a - u * b * b - v * c * c) % m == 0
                for a, b, c in product(range(m), repeat=3)
            ):
                return False
        return True


def first_stop() -> Iterator[Frame]:
    for x, y, z in combinations_with_replacement(spectrum(Q(25, 4), 1), 3):
        if square_class(x * y * z) != 1 or (x == y and z == Q(25, 4)):
            continue
        f = Frame(1, 1, x, y, z)
        if 0 < f.defect < 1 and f.powers_pass():
            yield f


def crossed(q: Q, k: Q) -> bool:
    """Retained from the original pair, or the product at a shortening step."""
    return exceeds(q, 1 / (1 - k)) or passes((q - 2 + k) ** 2, 1)


def preserving() -> Iterator[Frame]:
    for x, y in combinations_with_replacement(spectrum(Q(14), 1), 2):
        if x >= 9:
            break
        for z in partners(Q(32), square_class(x * y)):
            if z < y or 4 * z > x * y:
                continue
            seed = Frame(1, 1, x, y, z)
            k = seed.defect
            if not 0 < k < 1 or not seed.rational_test():
                continue
            for w in {z, seed.reflect()}:
                f = Frame(1, 1, x, y, w)
                r = f.reflect()
                if not all(crossed(u, k) for u in (x, y, r)):
                    continue
                if f.powers_pass() and any(
                    Frame(1, 1, p, r, q).powers_pass() for p, q in ((x, y), (y, x))
                ):
                    yield f


def reversing() -> Iterator[Frame]:
    for x, y in combinations_with_replacement(spectrum(Q(2), -1), 2):
        if x * y >= 1:
            continue
        for z in partners(Q(25, 4), square_class(x * y)):
            f = Frame(-1, -1, x, y, z)
            if x * y * z <= (1 + x * y) ** 2 and f.defect and f.powers_pass():
                yield f


def can_lift(f: Frame) -> bool:
    for _ in range(3):
        _, _, x, y, z = f
        if not exceeds(y, (x + 1) ** 2 / (x * z)):
            return True
        if x * y <= z:
            return False
        f = Frame(-1, 1, f.reflect(), y, x)
        if not f.powers_pass():
            return False
    return True


def mixed() -> Iterator[Frame]:
    for x, z in product(spectrum(Q(9, 2), -1), repeat=2):
        for y in partners(Q(289, 16), square_class(x * z)):
            f = Frame(-1, 1, x, y, z)
            k = f.defect
            if (
                k > 0
                and exceeds(y, k + 1)
                and f.rational_test()
                and f.powers_pass()
                and can_lift(f)
            ):
                yield f


def frame(a: Matrix, b: Matrix) -> Frame:
    u, v, w, h = a
    i, j, k, m = b
    d = u * h - v * w
    e = i * m - j * k
    r = u * i + v * k + w * j + h * m
    assert u + h > 0 and i + m > 0 and r > 0
    return Frame(
        1 if d > 0 else -1,
        1 if e > 0 else -1,
        Q((u + h) ** 2, abs(d)),
        Q((i + m) ** 2, abs(e)),
        Q(r * r, abs(d * e)),
    )


def representatives() -> set[Frame]:
    pairs: list[tuple[Matrix, Matrix]] = [
        ((1, -1, 0, 2), (1, 1, 1, 3)),
        ((1, 0, 0, 2), (4, -5, -2, 4)),
        ((2, -1, -1, 3), (1, 0, 1, 3)),
        ((1, 0, 0, 3), (3, -3, -1, 3)),
        ((3, -2, -1, 8), (6, -4, -2, 5)),
        ((5, -4, -2, 6), (1, -1, 1, 5)),
        ((2, -2, -1, 4), (4, -1, -2, 2)),
        ((-1, -1, 0, 2), (0, -1, -1, 1)),
        ((-1, -1, 0, 2), (2, -1, -1, 1)),
        ((0, -2, -1, 1), (1, 0, 0, 2)),
        ((-1, 0, 0, 2), (2, -2, -1, 2)),
        ((-1, -2, 0, 3), (2, 1, 1, 3)),
        ((-1, 0, 0, 3), (3, -3, -1, 3)),
    ]
    return {frame(a, b) for a, b in pairs}


def orbit(seeds: set[Frame]) -> set[Frame]:
    """Invert the preserving generator, or take (A B, B⁻¹) in the mixed case."""
    found = seeds.copy()
    for _ in range(4):
        for f in tuple(found):
            s, t, x, y, z = f
            if t == 1 and x * y > z:
                found.add(Frame(s, t, x, y, f.reflect()))
            if s == -1 and t == 1:
                found.add(Frame(s, t, z, y, x))
    return found


def main() -> None:
    assert not list(first_stop())
    seeds = representatives()
    cases = {*preserving(), *reversing(), *mixed()}
    assert seeds <= cases <= orbit(seeds), cases - orbit(seeds)
    assert len(seeds) == 13
    print(f"{len(cases)} frames covered by {len(seeds)} pairs")


if __name__ == "__main__":
    main()
