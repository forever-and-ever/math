#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.13"
# ///
"""Verify the return rows in audits/rotating-gaps.md."""

from collections import deque
from collections.abc import Iterator
from heapq import heappop, heappush
from math import lcm

type Pair = tuple[int, int]

# Increase the period only for classes still missing a row.
STAGES = (
    (1260, 600),
    (2520, 4000),
    (27720, 7000),
    (27720, 22000),
    (360360, 22000),
    (6126120, 22000),
    (6126120, 60000),
    (116396280, 60000),
    (814773960, 100000),
)


def trace(parent: dict[Pair, Pair], end: Pair) -> list[int]:
    row = [end[1]]
    while end in parent:
        end = parent[end]
        row.append(end[1])
    return row[::-1]


def triples(row: list[int]) -> Iterator[tuple[int, int, int]]:
    return zip(row, row[1:], row[2:])


def check_ends(h: int, row: list[int]) -> None:
    assert row[0] == row[-1] == 1 and row[-2] > 0
    assert row[1] >= h and (row[1] - h) % 4 == 0


def exact(n: int, h: int, row: list[int]) -> None:
    check_ends(h, row)
    for a, b, c in triples(row):
        gap, remainder = divmod(n * a + c, b)
        assert remainder == 0 and gap >= h and (gap - h) % 4 == 0


def periodic(h: int, period: int, residue: int, row: list[int]) -> None:
    check_ends(h, row)
    for a, b, c in triples(row):
        assert a > 0 and 0 < b <= 100000 and c > 0
        assert b % 2 and (h * b - c) % 4 == 0
        assert pow(4, period, b) == 1 % b
        assert (pow(4, residue, b) * a + c) % b == 0


def continuations(n: int, h: int, a: int, b: int) -> Iterator[int]:
    first = h * b - n * a
    if n >= 256:
        if first > 0:
            yield first
            return
        for c in range(first % (4 * b), 15 * b + 1, 4 * b):
            if h * c <= n * b:
                yield c
    else:
        # Keep the two sides of zero, including signed intermediate columns.
        closest = first % (4 * b) if first * b < 0 else first
        if (closest - 4 * b - first) * b >= 0:
            yield closest - 4 * b
        for i in range(3):
            yield closest + 4 * i * b


def small(n: int, h: int) -> list[int]:
    parent: dict[Pair, Pair] = {}
    heap = [(1, 1, 0)]
    for _ in range(100000):
        _, b, a = heappop(heap)
        if b == 1 and a > 0:
            return trace(parent, (a, b))
        for c in continuations(n, h, a, b):
            if (b, c) not in parent:
                parent[b, c] = (a, b)
                price = abs(c) if b * c >= 0 else abs(b) + abs(c)
                heappush(heap, (price, c, b))
    raise AssertionError((n, h))


def search(h: int, cap: int, stock: set[int], n: int) -> list[int] | None:
    todo = deque((1, b) for b in stock if b >= h and b % 4 == h % 4)
    parent: dict[Pair, Pair] = {}
    while todo:
        a, b = todo.popleft()
        # c = -na mod b and c = hb mod 4. Since b is odd it is its own inverse mod 4.
        r = -n * a % b
        start = r + b * ((h - b * r) % 4)
        for c in range(start, cap + 1, 4 * b):
            if c == 1:
                return [1, *trace(parent, (a, b)), 1]
            if c in stock and (b, c) not in parent:
                parent[b, c] = (a, b)
                todo.append((b, c))
    return None


def sieve(h: int) -> list[int]:
    need = [0]
    width = 1
    counts = []
    for period, cap in STAGES:
        assert period % width == 0
        stock = {
            b
            for b in range(1, cap + 1, 2)
            if (h == 63 or b % 4 == 1) and pow(4, period, b) == 1 % b
        }
        modulus = lcm(*stock)
        missed = []
        for r in need:
            for s in range(r, period, width):
                if any(period % d == s % d == 0 for d in (4095, 5355)):
                    continue
                row = search(h, cap, stock, pow(4, s, modulus))
                if row is None:
                    missed.append(s)
                else:
                    periodic(h, period, s, row)
        width, need = period, missed
        counts.append(len(need))
    assert not need
    return counts


def main() -> None:
    assert 63 * 100000 <= 4**13
    for e in range(2, 13):
        for h in (2 ** (e + 1) - 3, 2 ** (e + 1) - 1):
            row = small(4**e, h)
            exact(4**e, h, row)
            print(e, h, len(row) - 1)
    for h in (61, 63):
        print(h, sieve(h))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("certificate checks require assertions")
    main()
