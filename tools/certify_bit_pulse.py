#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.14"
# ///
"""Check the two finite bounds for the signed radices 2/3 and −2/3."""


def rises(n: int, a: int, x: int, bits: int) -> int:
    """Greedy reading at radix 2/a."""
    modulus = 1 << bits
    inverse = pow(n, -1, modulus)
    count = 0
    for _ in range(bits):
        if x % 2:
            count += 1
            x = (x - 1) * inverse
        x = a * (x // 2) % modulus
    return count


def escapes(a: int, delay: int, w: int, bits: int) -> bool:
    modulus = 1 << bits
    r = 2 * pow(a, -1, modulus)
    n = (pow(r, delay, modulus) * w - 1) % modulus
    return any(
        rises(n, a, w * sum(n ** (2 * i) for i in range(d)), bits) > 2 * d
        for d in range(1, 5)
    )


def cutoff(a: int, delay: int) -> int:
    """Lift only the odd units without a successful pulse."""
    units = [1]
    for bits in range(1, 20):
        stuck = [w for w in units if not escapes(a, delay, w, bits)]
        if not stuck:
            return bits
        units = stuck + [w + (1 << bits) for w in stuck]
    raise ArithmeticError(a, delay, stuck)


def gain(n: int, a: int, bits: int) -> int:
    """Worst input, best total increment, restricted to changes −8 through 1."""
    scores = [0]
    for _ in range(bits):
        half = len(scores)
        modulus = 2 * half
        inverse = pow(n, -1, modulus)

        lifts = []
        for x in range(modulus):
            # F(z) = nz+1. Start at F⁻¹(x) or x; apply F² per retry.
            b = x % 2
            y = (x - 1) * inverse if b else x
            score = b + scores[a * (y // 2) % half]
            for h in range(b - 2, -9, -2):
                y = (n * n * y + n + 1) % modulus
                score = max(score, h + scores[a * (y // 2) % half])
            lifts.append(score)
        scores = lifts
    return min(scores)


def main() -> None:
    for a in (3, -3):
        print(a, "cutoffs", *(cutoff(a, t) for t in range(1, 20)))
        for sign in (1, -1):
            row = [gain(sign * 3**j, a, 13) for j in range(2, 11)]
            for j, height in enumerate(row, start=2):
                if not 5 <= j * ((j + 4) // j) <= min(13, j * height):
                    raise ArithmeticError(a, sign, j, height)
            print(a, sign, "gains", *row)


if __name__ == "__main__":
    main()
