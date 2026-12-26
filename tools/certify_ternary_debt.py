#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.14"
# ///
"""Check the bounded-reserve certificates in audits/ternary-debt.md."""

from collections.abc import Iterator
from itertools import product

CAP = 16
EXCEPTIONS = {2, 4, 245, 484, 725, 727}

type Choice = tuple[int, int, int]
type Lift = list[Choice]
type Game = list[list[Lift]]


def signs(length: int) -> Iterator[tuple[int, ...]]:
    """The first sign has weight one."""
    yield from product((1, -1), repeat=length)


def value(r: int, word: tuple[int, ...]) -> int:
    return sum(sign * r**i for i, sign in enumerate(word))


def short_delay(r: int, delay: int, unit: int, extra: int) -> Game:
    """Full state modulo 3^(delay+extra); try each lift by one trit."""
    n = r**delay * unit - 1
    modulus = 3 ** (delay + extra)
    high = 3 * modulus
    states = {
        (value(r, word) + r**delay * w) % modulus: i
        for i, (word, w) in enumerate(product(signs(delay), range(3**extra)))
    }
    if len(states) != 2**delay * 3**extra:
        raise ValueError("sign addresses collided")
    moves = [(b, pow(n, -b, high)) for b in range(2, -13, -1)]
    game: Game = []
    for x in states:
        rows: list[Lift] = []
        for y in range(x, high, modulus):
            row: Lift = []
            for b, scale in moves:
                t = (y * scale - 1) % high
                if t % r == 0 and (dest := states.get((t // r) % modulus)) is not None:
                    row.append((b, dest, dest))
            rows.append(row)
        game.append(rows)
    return game


def long_delay(r: int, unit: int, extra: int) -> Game:
    """Keep only the front signs, the last sign and the remote trits."""
    modulus = 3**extra
    high = 3 * modulus
    states = {
        state: i
        for i, state in enumerate(product(signs(extra + 1), (1, -1), range(modulus)))
    }
    game: Game = []
    for front, last, w in states:
        gain = unit * value(r, front)
        first = front[0]
        shifted = tuple(first * s for s in front[1:])
        rows: list[Lift] = []
        for t in range(w, high, modulus):
            row: Lift = []
            for b in range(2 - int(first < 0), -13, -2):
                z = (t + b * gain) % high
                if z % 3 == 0:
                    continue
                new = 1 if z % 3 == 1 else -1
                after = (first * new, first * ((z - new) // r) % modulus)
                left = states[(shifted + (1,), *after)]
                right = states[(shifted + (-1,), *after)]
                credit = b + int(first < 0) - int(new != last)
                row.append((credit, left, right))
            rows.append(row)
        game.append(rows)
    return game


def certificate(game: Game) -> bool:
    """A move must pay for both possible successors before the next lift."""
    debt = [0] * len(game)
    while True:
        changed = False
        for i, rows in enumerate(game):
            need = debt[i]
            for row in rows:
                least = CAP + 1
                for credit, left, right in row:
                    least = min(least, max(debt[left], debt[right]) - credit)
                    if least <= need:
                        break
                need = max(need, least)
            if need > CAP:
                return False
            if need > debt[i]:
                debt[i] = need
                changed = True
        if not changed:
            break
    return all(
        any(
            debt[left] <= debt[i] + credit and debt[right] <= debt[i] + credit
            for credit, left, right in row
        )
        for i, rows in enumerate(game)
        for row in rows
    )


def cover(r: int, delay: int | None) -> None:
    """Subdivide only uncovered classes of the unit (n+1)/r^delay."""
    pending = [1, 2]
    leaves = []
    for j in range(6):
        step = 3 ** (j + 1)
        failed = []
        for unit in pending:
            game = (
                short_delay(r, delay, unit, j)
                if delay is not None
                else long_delay(r, unit, j)
            )
            if not certificate(game):
                failed.append(unit)
        leaves.append(len(pending) - len(failed))
        if not failed:
            break
        if j == 5:
            if delay is not None or not EXCEPTIONS.issuperset(failed):
                raise ValueError((r, delay, failed))
            break
        pending = [u + i * step for u in failed for i in range(3)]
    group = f"delay={delay}" if delay is not None else "delay>=6"
    print(f"r={r} {group} leaves={leaves} exceptions={sorted(failed)}")


if __name__ == "__main__":
    for base in (3, -3):
        for length in range(1, 6):
            cover(base, length)
        cover(base, None)
