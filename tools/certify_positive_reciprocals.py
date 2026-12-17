#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.13"
# ///
"""Check the finite descent covers in audits/positive-reciprocals.md."""

from collections.abc import Iterator
from math import gcd, isqrt

type Word = tuple[int, ...]
type Matrix = tuple[int, int, int, int]


def candidates(n: int, deep: bool, s: int, modulus: int) -> Iterator[Word]:
    """Try short lifts first. No pruning decision enters the proof."""
    full = n not in (8, 9, 12)
    span = 3 if n < 8 else 2 if n in (11, 13) else 1
    bound = span * n
    x, y, cost = (n * n + n + 1, 1, n**3) if deep else (1, 1, n)
    layer = [((1, 0, t, 1), (t,)) for t in range(int(deep), bound)]
    for depth in range(10):
        following: list[tuple[Matrix, Word]] = []
        for (a, b, c, d), word in layer:
            u, v = a + b * s, c + d * s
            g = gcd(u, v, modulus)
            # In the prime cases seek one full cancellation per step.
            if full:
                if g * n > modulus or gcd(v // g, n) != 1:
                    continue
                first = (-(u // g) * pow(v // g, -1, n)) % n or n
                shifts = range(first, bound + 1, n)
            else:
                shifts = range(1, bound + 1)
            for k in shifts:
                e, f, h, j = n * c, n * d, a + k * c, b + k * d
                scale = gcd(e, f, h, j)
                e, f, h, j = e // scale, f // scale, h // scale, j // scale
                r = gcd(e + f * s, h + j * s, modulus)
                if (e + n * h) * x + (f + n * j) * y < cost * r:
                    yield (*word, k)
                if (h * x + j * y) > 2 * cost * r * span:
                    continue
                if (depth > 0 and 3 * r * scale < g * n) or (
                    full and r * scale < g * n
                ):
                    continue
                following.append(((e, f, h, j), (*word, k)))
        if not following:
            return
        layer = following


def certify(n: int, deep: bool, s: int, modulus: int) -> tuple[int, int]:
    """Cover c/b = s modulo modulus, or subdivide into all n lifts."""
    if s == 0 and modulus == n**3:
        return 0, 0

    lifts = range(s, n * modulus, modulus)
    pending = list(lifts)
    if s:
        for t, *steps in candidates(n, deep, s, modulus):
            if t < int(deep) or min(steps) < 0:
                raise ValueError("not a positive spelling")
            a, b, c, d = 1, 0, t, 1
            for k in steps:
                a, b, c, d = n * c, n * d, a + k * c, b + k * d
            # Use the unshortened word. Its common content multiplies
            # the modulus before testing divisibility.
            g = gcd(a + b * s, c + d * s, modulus * gcd(a, b, c, d))
            left, right = a + n * c, b + n * d
            if deep:
                if (n * n + n + 1) * left + right >= n**3 * g:
                    raise ValueError("insufficient deep descent")
            elif left + right >= n * g:
                raise ValueError("insufficient descent")
            pending = [r for r in pending if gcd((c + d * r) // g, n) != 1]
            if not pending:
                break
    size = n - len(pending)
    depth = 1
    for r in pending:
        children, height = certify(n, deep, r, n * modulus)
        size += children
        depth = max(depth, 1 + height)
    return size, depth


def differences(p: int) -> None:
    """Prove the directed inverse differences cover every nonzero residue."""
    end = p // 4
    inverses = [0, 1]
    bits = bytearray((p + 7) // 8)
    for j in range(2, end + 1):
        # j * ⌊p/j⌋ ≡ −(p mod j) mod p.
        value = (-(p // j) * inverses[p % j]) % p
        inverses.append(value)
        if j >= 3:
            bits[value // 8] |= 1 << (value % 8)

    suffix = int.from_bytes(bits, "little")
    ring = (1 << p) - 1
    covered = 1
    for i in range(3, end):
        pivot = inverses[i]
        suffix ^= 1 << pivot
        if (8 * i * i) % p in (1, p - 1):
            continue
        # Rotate the remaining inverses to get 1/j − 1/i. Negation is a permutation.
        covered |= ((suffix | (suffix << p)) >> pivot) & ring
        if covered == ring:
            return
    raise ValueError(f"incomplete inverse differences at {p}")


def main() -> None:
    primes = 0
    for n in range(5, 160_000):
        if n in (8, 9, 12) or all(n % p for p in range(2, isqrt(n) + 1)):
            if n >= 200:
                differences(n)
                primes += 1
                continue
            ordinary = [certify(n, False, r, n) for r in range(n) if gcd(r, n) > 1]
            deep = certify(n, True, 0, n)
            print(
                n,
                sum(k for k, _ in ordinary),
                deep[0],
                1 + max(h for _, h in (*ordinary, deep)),
            )
    print(f"Directed inverse differences verified at {primes} primes.")


if __name__ == "__main__":
    main()
