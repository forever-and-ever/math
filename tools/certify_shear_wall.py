#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.13"
# ///
"""Exclude the middle cuts in audits/six-runs.md at parameter 10/11."""

from collections import defaultdict
from dataclasses import dataclass
from itertools import product
from math import isqrt

P, Q = 100, 121
B = Q - P


def offset(a: int) -> int:
    return Q * (B * a - Q)


@dataclass(frozen=True, slots=True)
class End:
    """Second exponents a,c from one end, with h = Q²v(a,c)."""

    a: int
    c: int
    h: int

    def digit(self, k: int) -> int | None:
        d, rem = divmod(k + offset(self.a), self.h)
        if rem or d < 0 or (self.c == 5 and d != 1):
            return None
        return d

    def opposite(self, ell: int) -> int | None:
        return End(self.c, self.a, self.h).digit(ell)


def ends() -> list[End]:
    result = []
    for a, c in product(range(5, 600), repeat=2):
        h = Q**2 + P * (Q * (a + c) - B * a * c)
        if h > 0:
            result.append(End(a, c, h))
    return result


def odd(pairs: list[End]) -> None:
    groups: dict[int, list[End]] = defaultdict(list)
    for end in pairs:
        groups[end.h].append(end)
    for group in groups.values():
        for left, right in product(group, repeat=2):
            d = left.digit(offset(right.c))
            b = left.opposite(offset(right.a))
            if d and b:
                raise ValueError(f"five runs: {left}, {right}, b={b}, d={d}")


def even(pairs: list[End]) -> int:
    # Swap words if needed so |k| ≤ |ell|. Index both ends by k.
    peak = max(end.h for end in pairs)
    cuts: dict[int, list[tuple[End, int]]] = defaultdict(list)
    for end in pairs:
        bound = isqrt(Q * (Q**4 + end.h * peak) // P)
        for d in range((bound + offset(end.a)) // end.h + 1):
            k = end.h * d - offset(end.a)
            if abs(k) <= bound and end.digit(k) == d:
                cuts[k].append((end, d))

    if 0 in cuts:
        raise ValueError(f"zero cut: {cuts[0]}")
    for k, bucket in cuts.items():
        for (left, d), (right, z) in product(bucket, repeat=2):
            ell, rem = divmod(Q * (Q**4 - left.h * right.h), P * k)
            if rem:
                continue
            b, e = left.opposite(ell), right.opposite(ell)
            if b is None or e is None:
                continue
            if (b == 0) == (z == 0) and (d == 0) == (e == 0):
                raise ValueError(f"even runs: {left}, {right}, {b=}, {z=}, {d=}, {e=}")
    return sum(map(len, cuts.values()))


def main() -> None:
    pairs = ends()
    odd(pairs)
    prefixes = even(pairs)
    print(f"10/11: {len(pairs)} end pairs, {prefixes} even prefixes, no collision")


if __name__ == "__main__":
    main()
