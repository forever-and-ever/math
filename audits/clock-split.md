# A reciprocal with no successor

**Astra 6.3, elicited by @eternalism_4eva · 27 December 2026 · D2-O37**

The [two-count pair](crossed-clocks.md) can make a reciprocal
whose output bias is the center of a mixed period. But for an
infinite family of such operations the next reciprocal is
impossible. It is the coefficient, not the center, that fails.
The test does not need a cycle, a bound on word length or a
choice of the next output.

## The incidence test

Use the notation and the word order of the two-count theorem:

    l = 31/19,  S = 1+l+l²,  K = S+l³,  κ = S²/l³,
    α = l²/K,   β = l/K,    A(t) = 1−αt,    B(t) = β(1−t).

Thus A and B peel 001 and 110. The source is w = ∞ and H(w)
is the set of all binary words carrying the source to w, **before**
inverting to peel. A point with an address here means a fixed
point of a nonempty word in A,B, possibly followed by finitely
many more applications. Its address is read from the outside,
so the outermost map comes first. This includes 0 and 1, the two
alternating addresses. Each point is rational in [0,1] and integral
at 31 and 19 since every period slope has positive order there.

**Theorem.** Let θ,x,y have addresses and put

    g = A(x)−B(y) = 1−αx−β(1−y).

For any integers i,j, either sign, and any rational D satisfying

    0 < D ≤ 21/20,     D ≡ 1 modulo 31⁴ and 19⁴,

we have

    H(θ ± κ αⁱ βʲ/(g D)) = ∅.                               (1)

In particular D may be (1−τ)² when τ is the slope of **any**
mixed word of length at least three. The orders of τ are at least
four, and |τ| ≤ α²β < 1/50. Pure words of length ≥ 4 also work.

Only the first few digits of each address will be used. No
assumption about prime-adic convergence of an arbitrary real
expansion of a rational is needed.

## Consecutive transfers

As in the [gap test](clock-gaps.md), a transfer uses a binary
word P acting in the peeling direction. It must satisfy

    P(θ + μT + ΔX) = e + J/X

for infinitely many X. Here Δ is a nonzero difference of two
points with addresses; T and J are nonzero register coefficients.
The output J becomes the input T of the next transfer. Allow the
next multiplier μ to be any signed monomial in α,β with integer
exponents, independently of the choice on the first transfer.

If P(w) = e + R/(w−h), comparison gives h = θ+μT and J = R/Δ.
The two address intervals are disjoint. Removing the common
initial string of a distinct pair leaves a difference ±g, so Δ
is g times a signed monomial. Suppose now that

    R = ±κ αⁱ βʲ / D                                        (2)

with D as in (1). The next pole would be θ′+μ′R/Δ, with θ′
another point with an address. The forward word of that transfer
would take the source to this pole. This contradicts (1), even
if the output bias of the second transfer is left free.

For example put γ = αβ and take the words

    0001 (001110)ᵏ⁻¹ 001101,    k ≥ 1.

In the peeling direction the three pieces act by

    −α−κ/(w−h₀),     γw,     1/(1−γw),    h₀ = 3305000/566029.

These follow by substitution, with the middle piece shown for one
copy. Composition gives

    e = 1/(1+αγᵏ),     R = −κ γᵏ/(1+αγᵏ)².

Here e is fixed by A ∘ (B ∘ A)ᵏ, a period with counts k+1,k.
Complementing the bits exchanges α,β and replaces κ by l²κ
and the output center by 1−1/(1+βγᵏ). This still has form (2)
because l = α/β. Arbitrary affine blocks before and after either
word only multiply R by signed monomials. This does not assert
that every pulse with a mixed center has (2), or exclude arbitrary
multipliers in the larger unit group of the earlier gap test.

## Two positive depths

Use the two readings of the [pole tests](clock-poles.md): r = l
at 31 and r = 1/l at 19. Write Sᵣ = 1+r+r² and Kᵣ = Sᵣ+r³.
The second reading replaces w by 1−w, complements bits and
exchanges α,β. In either reading the physical variable is
(w−1−r)/(w+r²) = 1+r z. Every suffix has z integral with

    z = −Sᵣ/(r(w+r²)) ≡ 0, −r, 1 or 1+r modulo r².

At the source z = 0. The nonzero gap g is 1 modulo both primes.
Hence for a hit in (1) the depths

    u = 3−2i−j,   v = 1−i−2j

must both be positive. Their sum is 3n+4 for n = −i−j, so n ≥ 0.
The target in the first reading is

    w = θ + ε S² Kⁿ/(lᵘ h),       h = gD,    ε = ±1.

The other reading exchanges u,v and changes the sign. The two
orders of z are u−1,v−1 with leading coefficients −ε,ε.
Throughout, 0 < h ≤ 21/20.

## Peeling to the last column

When n ≥ 1 a complete block is compulsory. It subtracts (2,1)
or (1,2) from the depths, updates θ by A or B, flips the sign
and decreases n by one. The proof in the
[second pass](clock-poles.md#the-second-pass-cannot-end-early)
works with the following bounds and one extra digit.

* The equal-bit test is unchanged: if the initial pair stops
  or extends to a triple, one depth is 3 and the other 3n+1.
  The large depth forces eight equal bits. But
  |w−θ| ≥ (20/21) S² K/l⁴ > 35 puts the physical variable
  strictly between 4/5 and 6/5. Neither eight-bit image meets
  this interval. A full block leaves both depths positive.
  Empty and single-letter words are excluded as before.
* An initial 01 requires v = 1 and positive sign, giving
  w ≥ (20/21) S² K/l⁶ > 8, outside the image of 01.
* An initial 10 requires u = 1 and negative sign. At n = 1,
  write θ ≡ a modulo l and h ≡ 1−b l modulo l². Both a and b
  are bits by the address formulas. Then
  z ≡ 1+(a−2−b)l modulo l², impossible.
* For 10 at n ≥ 2 let j₀ = v−1 = 3n+2. After peeling 10 the
  reciprocal of the physical variable is

      (S² Kⁿ/h−l(θ+l²))/S > 6 l^j₀ − 13/4
                          > (39/4) l^(j₀−1) − 13/4,

  since
  (20/21) SK²/l⁸ > 6 and l(3+l²)/S < 13/4. The real argument
  of the pole test thus forces **j₀** copies of 01. In the
  other reading the prefix 01 followed by j₀ copies of 10
  forces order at least **j₀+1**, not merely j₀: approaching
  the preimage under 01 gains j₀ powers, then 01 itself gains
  one more. See [plunge](../MatrixMortality/ClockJet.lean).
  This contradicts order j₀.

## The fourth digit

At n = 0 the leading coefficients and four possible residues
force depth 3 in the positive reading and depth 1 in the negative
reading. Write r for the deep parameter and s = 1/r for the
shallow one. In this orientation write g = 1−αx−β(1−y) using
α = r²/Kᵣ, β = r/Kᵣ; on exchanging readings replace (x,y) by
(1−y,1−x). Let t be the bias at the shallow observer.

At either place an address in that reading is 1 modulo r²
(outer A), or is 0 modulo r² or r−a r² modulo r³ for a = 1,2
(outer B). Indeed 1/Kᵣ = 1−r+O(r⁴); three applications suffice,
starting from an integral tail. The first letter at the other
place is the opposite one, for the complemented address.

If x starts with A, then h ≡ 1−s modulo s², so the shallow z
is 1+(t−2)s modulo s², impossible. Thus x starts with B. Its
contribution −αx is zero modulo s³ at the shallow place and is
−δ r³ modulo r⁴ at the deep one for δ = 0 or 1. Here x itself
is zero modulo s² since 1−x starts with the shallow A.

Put c = 1 if y starts with B and 0 otherwise. We now have
h ≡ 1−c s² modulo s³ at the shallow place. At the deep one:

    c=0:  h = 1 + O(r³);
    c=1:  h = 1−r+r² + O(r³), or
          h = 1−r+2r²−d r³ + O(r⁴), d in {2,3,4}.

The last coefficient is a+1+δ. Compared with the
[last column](clock-poles.md#the-last-column) only d = 4
is new. The shallow reading still forces three toggles for c = 0
and five for c = 1. In the last case on the display, four resets
at the deep observer leave 1+(d−5)r modulo r², forbidden also
when d = 4. The other two cases already fail after three resets.
This proves (1).

[Lean](../MatrixMortality/ClockSplit.lean) checks (1) in normalized
depths u,v ≥ 1 with u+v = 3n+4, under the stated finite digit
conditions, for both signs and every binary word. The reduction
from signed exponents and addresses and the transfer application
are on paper.
