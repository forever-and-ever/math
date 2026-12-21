#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.13"
# ///
"""Check the local prefix exclusions in audits/clock-switch.md."""

from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import isqrt

P = 10009
R = 3 * P + 1
M = R * R + 3 * R * P + P * P
N = R * (R + 2 * P)
r = Q(R, P)
b = 1 / (r + 3)
ratio = 1 + 3 / r
digits = 64
scale = 10**60


@dataclass(frozen=True, slots=True)
class Box:
    """Real interval and a p-adic ball (center, precision)."""

    lo: Q
    hi: Q
    center: Q
    precision: int

    @classmethod
    def point(cls, x: Q) -> "Box":
        return cls(x, x, x, digits)

    def __add__(self, other: "Box") -> "Box":
        return Box(
            self.lo + other.lo,
            self.hi + other.hi,
            self.center + other.center,
            min(self.precision, other.precision),
        )

    def times(self, x: Q) -> "Box":
        lo, hi = self.lo * x, self.hi * x
        return Box(min(lo, hi), max(lo, hi), self.center * x, self.precision)

    def delay(self, k: int) -> "Box":
        s = b**k
        return Box(self.lo * s, self.hi * s, self.center * s, self.precision + k)


zero = Box.point(Q(0))
one = Box.point(Q(1))
dust = Box(-(b**digits), b**digits, Q(0), digits)
code = Box(Q(0), 1 / r, Q(0), 1)


def bounds(n: int, depth: int) -> Box:
    """b^n, or all b^k with k ≥ n when n is the cut."""
    return Box(Q(0), b**n, Q(0), n) if n == depth else Box.point(b**n)


def clamp(x: Q) -> int:
    return x.numerator * scale // x.denominator


# The invariant interval for w. Round outwards, including at each raw step.
right = -clamp(-Q(M, P * P) / Q(348, 25))
left = clamp(-Q(M, P * P) / (r * Q(348, 25)))


def first(x: int) -> int:
    """Lower rounding of the decreasing inverse of letter 0."""
    return scale * M**2 * (scale - x) // (M * N * scale + R * P**3 * x)


def excludes(lo: int, hi: int, z: int, modulus: int, word: str, depth: int) -> bool:
    """Every possible completion must start with word. '!' requires a miss."""
    lo, hi = max(lo, left), min(hi, right)
    if hi < lo or z % P not in (0, 1) or not word:
        return True
    if (lo <= 0 <= hi and not z) or depth == 0:
        return False
    if z % P == 0:
        if modulus == P:
            return False
        if not excludes(
            -R * hi // P,
            -R * lo // P + 1,
            (-R * (z // P)) % (modulus // P),
            modulus // P,
            word[1:] if word.startswith("1") else "!",
            depth - 1,
        ):
            return False
    den = M * N + R * P**3 * z
    v = M**2 * (1 - z) * pow(den, -1, modulus) % modulus
    return excludes(
        first(hi),
        first(lo) + 1,
        v,
        modulus,
        word[1:] if word.startswith("0") else "!",
        depth - 1,
    )


def forces(m: int, g: Box, c: Box, word: str) -> bool:
    """Start at y = c + b^(−m)/g and change to w."""

    def w(t: Q, a: Q) -> Q:
        den = (1 - 2 * b) + ((1 - 2 * b) * a - b) * b**m * t
        if den <= 0:
            raise ArithmeticError("nonpositive chart denominator")
        return (1 - 3 * b + b * b) * (1 - b) * b ** (m - 2) * t / den

    values = [w(t, a) for t in (g.lo, g.hi) for a in (c.lo, c.hi)]
    power = min(g.precision, c.precision + m) + m - 2
    if power < 1:
        return False
    mod = P ** min(32, power)
    x = w(g.center, c.center)
    v = x.numerator * pow(x.denominator, -1, mod) % mod
    return excludes(clamp(min(values)), -clamp(-max(values)), v, mod, word, 160)


@cache
def tails(depth: int) -> tuple[Box, ...]:
    """Intercepts after one or more A,B steps starting at 0 or 1."""
    if depth == 1:
        return (code,)
    out = [one.delay(1), zero, Box.point(1 / r)]
    for c in tails(depth - 1):
        out.extend((c.delay(1), (one + c.times(Q(-1))).times(ratio).delay(1)))
    return tuple(out)


def miss(m: int, g: Box) -> bool:
    """Exclude the whole address interval or refine the last four steps."""
    return forces(m, g, code, "!") or all(forces(m, g, c, "!") for c in tails(4))


def clock() -> int:
    count = 0
    for sign, j in product((1, -1), range(-1, 9)):
        cut = 22 if j == 0 and sign > 0 else 4
        for k in range(1, cut + 1):
            g = (one + bounds(k, cut).times(Q(-1)) + dust).times(
                sign * ratio * (-1 / ratio) ** j
            )
            if j == 0 and sign > 0:
                for h in range(cut + 1):
                    c = bounds(h, cut).times(1 / r) + dust
                    count += 1
                    if not (forces(3, g, c, "0010") and forces(2, g, c, "01010")):
                        raise ArithmeticError("pulse", sign, k, h)
            elif j < 0:
                count += 1
                word = "1" if sign > 0 else "!"
                if not all(forces(3, g, c, word) for c in (one, bounds(1, 1))):
                    raise ArithmeticError("last A", sign, k)
            else:
                count += 1
                if not miss(3, g):
                    raise ArithmeticError("excluded exit", sign, j, k)
    return count


def offsets(shift: int, cut: int) -> tuple[Box, ...]:
    # b^shift (1-b^u) for u positive, also including u infinite
    if shift == cut:
        return (bounds(cut, cut),)
    return tuple(
        (one + bounds(j, cut - shift).times(Q(-1))).delay(shift)
        for j in range(1, cut - shift + 1)
    )


def leading(k: int, cut: int, m: int, s: int) -> tuple[Box, ...]:
    # D ≥ m+k, t ≥ 1. When s = −1, D ≥ 160. Otherwise D+t ≥ 160.
    # Higher order terms are covered by dust.
    if s < 0:
        return tuple(c.times(Q(-1)) for c in offsets(k, cut))
    exact = tuple(Box.point(b**k / (1 - b**d)) for d in range(m + k, cut - k))
    return exact + tuple(
        Box(
            c.lo, c.hi / (1 - b ** max(m + k, cut - k)), c.center, min(c.precision, cut)
        )
        for c in offsets(k, cut)
    )


def recoil() -> int:
    cut = 6
    count = 0
    for m, s in ((2, 1), (3, 1), (3, -1)):
        for a, k in product(range(cut + 1), repeat=2):
            if min(a, k) or m == 2 and (k or not a):
                continue
            for z, u in product(offsets(a, cut), leading(k, cut, m, s)):
                g = z.times(ratio**2) + u + dust
                count += 1
                if not forces(m, g, one, "!"):
                    raise ArithmeticError("initial recoil", m, s, a, k, z, u)
                if m == 3:
                    if not forces(m, g, bounds(1, 1), "!"):
                        raise ArithmeticError("recoil through B", s, a, k, z, u)
                    for j in range(1, 9):
                        if not miss(m, g.times((-1 / ratio) ** j)):
                            raise ArithmeticError("recoil through A", s, a, k, z, u, j)
    return count


if __name__ == "__main__":
    if any(P % d == 0 for d in range(2, isqrt(P) + 1)):
        raise ArithmeticError("composite modulus")
    print(f"Verified {clock()} clock boxes and {recoil()} recoil boxes.")
