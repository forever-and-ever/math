#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.13"
# ///
"""Check the two finite claims in audits/ternary-transit.md for c = 6."""

from collections.abc import Iterator
from fractions import Fraction
from math import gcd

type Interval = tuple[Fraction, Fraction]
type Point = tuple[int, int]
type Graph = dict[Point, list[Point]]

GRID = 65_537
CAP = 450


def holes() -> Iterator[Interval]:
    """Open arcs giving two positive crossings and a smaller denominator."""
    for f in range(1, 800, 6):
        orbit = [1]
        while (a := 9 * orbit[-1] % (8 * f)) != 1:
            orbit.append(a)
        if len(orbit) % 2 == 0:
            continue
        for a in orbit:
            left = (8 * f + 3 * a) % (24 * f)
            yield Fraction(left, 24 * f), Fraction(left + 1, 24 * f)


def outside() -> set[int]:
    """Retain every cell meeting a closed gap, including singleton gaps."""
    live: set[int] = set()
    end = Fraction(0)
    for left, right in sorted(holes()):
        if end <= left:
            live.update(range(int(GRID * end), int(GRID * left) + 1))
        end = max(end, right)
    live.update(range(int(GRID * end), GRID))
    return live


def images(i: int, d: int) -> Iterator[int]:
    return ((d * i + j) % GRID for j in range(d))


def survivors() -> set[Fraction]:
    live = outside()
    while True:
        keep = {
            i
            for i in live
            if not live.isdisjoint(images(i, 4))
            and not live.isdisjoint(images(i, 9))
            and any((i + j * GRID) // 9 in live for j in range(9))
        }
        if live == keep:
            break
        live = keep
    label = {i: Fraction(2 * i + 1, 2 * GRID).limit_denominator(200) for i in live}
    for i, x in label.items():
        if max(abs(Fraction(i + j, GRID) - x) for j in (0, 1)) >= Fraction(1, 100):
            raise ArithmeticError(f"wide cell {i}")
        for j in images(i, 9):
            if j in live and (9 * x - label[j]) % 1:
                raise ArithmeticError(f"incompatible labels {i} → {j}")
    return {x % 1 for x in label.values()}


def color(p: int, q: int) -> int:
    if q % 2:
        return 0
    if q % 3 == 1:
        p, q = -p, -q
    if q % 8 == 2 or (q % 4 == 0 and p % 4 == (1 + q // 2) % 4):
        return 1
    return 2


def edges(p: int, q: int) -> Iterator[Point]:
    yield 9 * p % q, q
    # In this range test both signs, keeping only the usable outputs.
    for a in range(p - ((CAP + 6 * p) // (6 * q)) * q, (q + CAP) // 6 + 1, q):
        b = q - 6 * a
        if b and abs(b) <= CAP and (8 * a + b) * b < 0:
            yield (3 * a if b > 0 else -3 * a) % abs(b), abs(b)


def flood(graph: Graph) -> set[Point]:
    queue = [(0, 1), (1, 2), (3, 4)]
    if {color(*x) for x in queue} != {0, 1, 2}:
        raise ArithmeticError("roots do not distinguish the colors")
    seen = set(queue)
    for x in queue:
        for y in graph[x]:
            if y not in seen:
                seen.add(y)
                queue.append(y)
    return seen


def check() -> None:
    labels = survivors()
    if 2 * max(x.denominator for x in labels) > CAP:
        raise ArithmeticError("a surviving denominator can exceed the graph")
    forward: Graph = {
        (p, q): []
        for q in range(1, CAP + 1)
        if q % 3
        for p in range(q)
        if gcd(p, q) == 1
    }
    reverse: Graph = {x: [] for x in forward}
    exceptions: set[Point] = set()
    for x, targets in forward.items():
        p, q = x
        if Fraction(2 * p % q, q) in labels:
            exceptions.update((x, (-3 * p % q, q)))
        for y in edges(p, q):
            if color(*x) != color(*y):
                raise ArithmeticError(f"color change at {x} → {y}")
            targets.append(y)
            reverse[y].append(x)
    if missed := exceptions - (flood(forward) & flood(reverse)):
        raise ArithmeticError(f"unconnected exception: {min(missed)}")
    print(f"{len(labels)} labels; {len(exceptions)} exceptions linked both ways")


if __name__ == "__main__":
    check()
