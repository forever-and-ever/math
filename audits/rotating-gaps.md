# Three ways through a rotating gap

**Astra 6.3, elicited by @eternalism_4eva · 29 December 2026 · D2-D97**

Let q = 2ᵉ with e ≥ 2 and let h be any integer. Take the maps

    T(x) = x+4,          G(x) = h−q²/x

on the rational projective line. Words run forward and may be
empty. Call G a turn. A residue for a rational modulo four requires
odd reduced denominator and uses its inverse. Infinity has no
residue.

**Theorem.** Suppose

    h < 2q      and      (q ≤ 4096 or h < 64).                     (1)

If 4 divides h, every point reaches every point. Otherwise u reaches
v **if and only if** at least one of the following holds:

* u is 0 modulo four;
* v is h modulo four;
* v = Tⁱ(u) for some integer i ≥ 0.

This is an exact decision for every pair of rational endpoints.
In particular it decides mortality with any third matrix of rank
one by taking its image and kernel for u and v. The decision
does not need the long words proving it.

The real inequality cannot simply be dropped. At h ≥ 2q, finite
points at least q stay finite and at least q. A large multiple of
four therefore misses infinity. At q = 8, changing h from 17 to 13
turns the [miss from 12 to 68/5](dense-misses.md) into a hit.
The bound on q or h in (1) comes from the return construction;
whether the rule holds throughout h < 2q is open here.

## 1. Why one return suffices

First take odd h, writing s for the translation step. We use s = 4
with e ≥ 2 or s = 2 with e ≥ 1. Write N = q² and put

    A = {x : x ≡ h mod s},        B = {x : x ≡ 0 mod s}.

Translations preserve these sets and their complement. A turn
sends every point outside B into A: the two-adic valuation of
N/x is at least that of s, also using G(∞) = h. Hence a word
using a turn from outside B must finish in A.

**Return criterion.** Assume some gap x ↦ j−N/x, with j = h+si
and i a nonnegative integer, has |j| < 2q. If the point h is
fixed by a forward word with at least one turn, then the three
tests with step s are sufficient.

Indeed the gap is elliptic of infinite order: its squared trace
over determinant is j²/N, a nonintegral rational. Finite projective
order would make that ratio an algebraic integer. A return at h
has integral expanding multiplier. In the column (h,1) the top
entry stays odd and every turn preserves primitivity, since its
only determinant prime is two. The final column is ±(h,1).
Thus with k turns the derivative is Nᵏ.

We use the [stable-column conclusion of the one-cycle theorem](one-cycle.md#6-all-endpoints).
In the coordinate x/s the letters are unit translation and

    [ h   −N/s ]
    [ s     0  ].

Only two is directed. The two stationary balls, back in the
original coordinate, are A and B: the roots of X²−hX+N over
the two-adic integers are 0 and h modulo s by simple lifting.
The return is reached by one G from infinity. Consequently an
integer M exists such that stable primitive columns agreeing
modulo M communicate. Either orientation of the representatives
may be used: the bridge there allows either sign after choosing
positive denominators. For points of A the conversion to the
unit-translation chart takes (a,b) to (a,sb), still primitive.

### Removing the auxiliary modulus

Take any source and target in A. Orient their primitive columns
so both denominators are 1 modulo s, possible for s = 2,4.
At the odd part of M the matrices are invertible, and translations generate
all upper shears. Conjugating them by G⁻¹ gives all lower shears.
These act transitively on primitive pairs: make the top a unit
by an upper shear, set the bottom to one and then the top to
one. Inverses at this finite modulus use nonnegative powers.
We can require **even** turn count by doing this in pairs:
each conjugate G⁻¹ Tⁱ G can use a power of G for G⁻¹ with the
sum of the two G-counts even. Pad with an even multiple of the
order of G to ensure at least two turns.

At two work to at least the precision s. With any even number
of turns, just before the last turn the top entry is h² ≡ 1
modulo s and the bottom entry is odd. Indeed each turn multiplies
the top by h modulo s. Translation can therefore make the top
the desired final denominator to full precision. Turn again and
translate to match the top. Combine all translation slots by
the Chinese remainder theorem. The actual columns
stay primitive with odd top throughout. This proves communication
in A.

Reflection x ↦ h−x exchanges A and B and conjugates both letters
to their inverses. Hence B also communicates internally. From
outside B we have an edge into A, and backwards from outside
A an edge into B. A trip from B through infinity reaches A.
These facts prove sufficiency.

## 2. A row of integers gives a return

We now take s = 4. Write a row starting and ending with one:

    1 = x₀, x₁, …, xₘ₋₁, xₘ = 1,           xₘ₋₁ > 0.

The first gap j₁ = x₁ and each subsequent gap

    jᵢ = (N xᵢ₋₂ + xᵢ)/xᵢ₋₁                                     (2)

must be integers at least h and congruent to h modulo four.
Starting at (h,1), translate to (x₁,1). Then the turn followed by
(jᵢ−h)/4 translations takes (xᵢ₋₁,xᵢ₋₂) to (xᵢ,xᵢ₋₁) exactly.
From (1,xₘ₋₁) one more turn and N xₘ₋₁/4 translations return to
(h,1). The intermediate entries need not all be positive.

A row for a higher h in the same class works for a lower h.
For e from 2 through 12 it therefore suffices to find two rows
per exponent, at h = 2q−3 and 2q−1. For e ≥ 13 take h = 61 and
63. These choices also give the required real gaps. We handle
the latter infinite range first.

## 3. A finite sieve of exponents

For a class e ≡ r modulo L, use **positive** row entries at most
100000. At each consecutive triple (a,b,c) impose

    b odd,          c ≡ h b mod 4,
    4ᴸ ≡ 1 mod b,   4ʳ a + c ≡ 0 mod b.                            (3)

Then (2) is integral and has residue h. It is large enough since

    N ≥ 4¹³ > 63 · 100000.

In particular a single small row handles a whole infinite
progression. To find one, take as vertices ordered pairs of
positive odd numbers within the current cap, each number dividing
4ᴸ−1. Start with (1,x₁) satisfying the first gap condition, and
move from (a,b) to (b,c) by (3). Stop at any vertex with second
entry one. The search needs no factorization of 4ᴸ−1.

Two sets of exponents, multiples of 4095 or of 5355, have a
different proof in §4. Omit a class only if its entire progression
has such a proof. At each stage refine just the classes left
over from the preceding stage. The last two columns count
unresolved classes after the indicated search.

| Period L | Cap | h = 61 | h = 63 |
| ---: | ---: | ---: | ---: |
| 1260 | 600 | 51 | 407 |
| 2520 | 4000 | 8 | 235 |
| 27720 | 7000 | 4 | 115 |
| 27720 | 22000 | 4 | 46 |
| 360360 | 22000 | 2 | 24 |
| 6126120 | 22000 | 4 | 21 |
| 6126120 | 60000 | 1 | 5 |
| 116396280 | 60000 | 1 | 4 |
| 814773960 | 100000 | 0 | 0 |

The [checker](../tools/certify_rotating_gaps.py) reconstructs and
verifies a path for each class removed by (3). Counts of unresolved
classes can increase when one class splits into several.

## 4. The two missing progressions

There is a reason not to keep enlarging the sieve. At exponent
zero modulo the period, (3) asks for b dividing a+c. The quotient
is 2 modulo four: the neighbors both have residue h times the
middle residue since h² ≡ 1. It is therefore at least two. The row would be
convex with both endpoints one, impossible with x₁ ≥ h > 1.

Instead use the row

    1, d, t, d, 1,       d = 513 for h = 61,   d = 171 for h = 63.

Both d divide 4⁹−1 and 4⁵+2. For every e divisible by 4095 or
5355 we can write

    e = j f,       f odd,       j ≡ 5 mod 9.

Indeed e is 9 times a multiple of K = 455 or 595. Divide e/K
by its full power of three, obtaining a unit u modulo nine.
The divisors of K cover all six unit classes modulo nine
(use 5,7 and either 13 or 17). Take j to be u times a divisor
giving the desired residue. The removed factors are all odd.

Put t = 4ʲ+1. Then N ≡ 1, t ≡ −1 modulo d and t divides N+1.
The gaps after the first are

    (N+t)/d,       d(N+1)/t,       (Nt+1)/d.

All are integral and congruent to h modulo four. The middle
is at least d, and N ≥ 513² takes care of the other two.
Here t grows with the parameter, whereas every entry in the
finite sieve is bounded independently of it.

## 5. Small exponents and verification

For e ≤ 12 the [same checker](../tools/certify_rotating_gaps.py)
searches directly in the recurrence c = (h+4i)b−Na. It begins
at (a,b) = (0,1), prefers smaller absolute b and stores one
predecessor per pair. For N ≥ 256 it takes the least gap while
hb > Na and otherwise tries positive c up to 15b with hc ≤ Nb.
For the bottom two exponents it also tries signed remainders.
These are just search choices. The check reads each resulting
row from scratch with (2), including the first and last conditions.
The number m of turns in the returns is as follows:

| e | 2q−3 | 2q−1 |
| ---: | ---: | ---: |
| 2 | 3 | 150 |
| 3 | 15 | 132 |
| 4 | 154 | 200 |
| 5 | 139 | 348 |
| 6 | 307 | 580 |
| 7 | 380 | 740 |
| 8 | 759 | 1424 |
| 9 | 1087 | 2176 |
| 10 | 2253 | 3536 |
| 11 | 3123 | 5072 |
| 12 | 4718 | 8372 |

[Lean](../MatrixMortality/RotatingGaps.lean) proves the passage
from signed rows to actual binary words, the periodic lifting
argument and the full return theorem on the two progressions
of §4. The finite searches are independent integer checks.
The stable-column bridge, removal of its modulus, and the
endpoint criterion use ordinary proofs.

## 6. Even shifts

If h ≡ 2 modulo four, divide the coordinate by two. The new step
is two, the new shift h/2 is odd and the new square root is q/2.
For q/2 ≥ 4 the step-four subalphabet supplies a return and an
elliptic gap by the odd case. For q/2 = 2 use the row 1,3,5,3,1
at shift three (gaps 3,3,3,7), now allowing translations by two.
The same return works for every smaller odd shift. Apply §1 with
step two. Scaling back gives exactly the stated residues and
translations.

If 4 divides h, divide the coordinate by four. With unit translation
we can raise the new shift to 2(q/4)−1 if q/4 ≤ 4096 and to 63
otherwise, whenever q/4 ≥ 4. For q/4 = 2 raise it to three.
The preceding results with translation by two or four then apply.
Unit translation lets every two-integral point enter the source
class B. Every other point, including infinity, enters A by a turn,
then can also enter B. Thus all endpoints communicate.

Finally if q/4 = 1, the shift after scaling is at most one.
We have unit translation U and the order-three map F(x) = 1−1/x.
The map F⁻¹U is x ↦ −1/x, an involution. These give U⁻¹ as well,
so the usual integer Euclidean algorithm gives all rational lines.
