#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.13"
# ///
"""Check both descents for x ↦ 3x and x ↦ 1/(1+x) in audits/tripling.md."""

from fractions import Fraction
from heapq import heapify, heappop, heappush
from math import gcd

type Form = tuple[int, int]
type Prices = list[list[Form]]

LEVEL = 3**12


def prices(m: int, coarser: Prices) -> Prices:
    """Pull back height prices on projective classes modulo m, in units of 1/m."""
    rows: Prices = [[] for _ in range(m + m // 3)]
    todo = [(4 * m, i, m, 3 * m) for i in range(2, m, 3)]
    if coarser:
        # Tripling (1,3j) gives (1,j), losing one digit of precision.
        for j in range(m // 3):
            i = m // 3 + j // 3 if j % 3 == 0 else pow(j, -1, m // 3)
            todo.extend((3 * x + y, m + j, 3 * x, y) for x, y in coarser[i])
    heapify(todo)
    while todo:
        _, i, x, y = heappop(todo)
        if any(a <= x and b <= y for a, b in rows[i]):
            continue
        rows[i].append((x, y))

        # (a,b) represents the output. Undo (u,v) ↦ (v,u+v).
        a, b = (i, 1) if i < m else (1, 3 * (i - m))
        if a % 3:
            j = (b * pow(a, -1, m) - 1) % m
        else:
            j = m + a * pow(b - a, -1, m) % m // 3
        heappush(todo, (x + 2 * y, j, y, x + y))

        if a % 3 == 0:
            # All unit-denominator preimages under tripling.
            for k in range(3):
                heappush(todo, (3 * x + y, (a + k * m) // 3, 3 * x, y))
    return rows


def forward() -> int:
    table: Prices = []
    m = 1
    while m < LEVEL:
        m *= 3
        table = prices(m, table)

    checked = 0
    for i in range(2, m, 3):
        if i % 27 == 2:
            continue
        # Intersect the half-lines on which the prices fail strict descent.
        # Near -1, a/b ≥ 1/10 is handled by stripping the entire power of 3.
        low = Fraction(0)
        high = Fraction(1, 10) if i == m - 1 else None
        for x, y in table[i]:
            u, v = x - m, y - 3 * m
            if u > 0:
                low = max(low, Fraction(-v, u))
            elif u < 0:
                bound = Fraction(v, -u)
                high = bound if high is None else min(high, bound)
            elif v < 0:
                high = Fraction(0)
        if high is None or (high > 0 and low <= high):
            raise ValueError((i, low, high))
        checked += 1
    return checked


def cover(left: Fraction, *, point: bool) -> Fraction:
    """Find a witness at left, or on a nonempty open interval to its right."""
    top = Fraction(1, 2)
    best = left
    u, v = left.as_integer_ratio()

    def valid(a: int, b: int, *, strict: bool = False) -> bool:
        value = a * u + b * v
        if value:
            return value > 0
        slope = 0 if point else a
        return slope > 0 if strict else slope >= 0

    def search(a: int, b: int, c: int, d: int, depth: int) -> None:
        nonlocal best
        if not valid(a, b, strict=True):
            return
        # Terminal vector (a x + b y, c x + d y), with 3 dividing y.
        g = gcd(a, 3 * b, c, 3 * d)
        if valid(c - a, d - b) and valid(g - c, -d):
            stop = top
            if not point:
                for k, h in ((a, b), (c - a, d - b), (g - c, -d)):
                    if k < 0:
                        stop = min(stop, Fraction(h, -k))
            best = max(best, stop)
            return
        if depth and best < top:
            search(c - a, d - b, a, b, depth - 1)
            if c * u + d * v < 40 * v:
                search(a, b, 3 * c, 3 * d, depth - 1)

    for depth in range(3, 32, 2):
        search(1, 0, 0, 1, depth)
        if best > left:
            return best
    raise ValueError((left, point))


def backward() -> int:
    left = Fraction(1, 3)
    count = 0
    while left < Fraction(1, 2):
        if count:
            cover(left, point=True)
        left = cover(left, point=False)
        count += 1
    return count


if __name__ == "__main__":
    print(f"Tripling: {backward()} open intervals; {forward()} residue classes")
