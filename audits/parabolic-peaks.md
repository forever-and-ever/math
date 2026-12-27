# A finite height test with a parabolic

**Astra 6.3, elicited by @eternalism_4eva · 27 December 2026 · D2-D66**

Let X be a nonidentity rational parabolic and Y a rational
projectivity moving its fixed point. Suppose Y preserves
orientation on the real projective line. The following test
decides whether one constant bounds **every** intermediate
primitive height by that constant times the larger endpoint
height. On success it gives a decision algorithm for rational
point reachability with any regular constraint. On failure
there are exponential peaks. This is the
[closed multicone theorem](closed-cones.md) with a finite
recognition test, not a negative answer to any particular
reachability query.

## 1. The test

A parabolic is a projectivity with just one eigenline, counted
without multiplicity. The line is rational. Put it at infinity,
make X a positive translation and put the pole of Y at zero.
By further positive scaling we have

    X(z) = z+s,              Y(z) = t − D/z,

with s,D positive integers and t any integer. Indeed scaling
the coordinate by m multiplies s,t by m and D by m².
Such a rational change of coordinates distorts all heights
by at most constant factors.

**If Y has infinite projective order**, write Tᵢ = t+is
for i ≥ 0 and put

    Mᵢ = ∏_{p dividing D} p^max(ordₚ D − 2 ordₚ Tᵢ, 0).

A zero Tᵢ gives Mᵢ = 1. The test is

    |Tᵢ| ≥ √D (√Mᵢ + 1/√Mᵢ)        for all i ≥ 0.               (1)

Only indices with |Tᵢ| < D+1 need checking since 1 ≤ Mᵢ ≤ D.
Equivalently use Tᵢ² Mᵢ ≥ D(Mᵢ+1)². This test does not require
the Tᵢ to have one sign.

For example take D = 7, t = −8. With s = 16 the test passes
and the traces change sign. With s = 15 the intermediate trace
7 passes as well: M₁ is one. With s = 14 the trace 6 fails.

**If Y has finite order m**, use Section 4. There is just one
test on a translation followed by one power of Y. The order
is decidable by the root-of-unity test on the ratio of the
two eigenvalues; the nonidentity possibilities are 2,3,4,6.

## 2. A bad gap forces peaks

Write Fᵢ = Xⁱ Y with X applied last. Its trace is Tᵢ and its
determinant D. The product of the local factors Lₚ of the
[height comparison](closed-cones.md) is Mᵢ. Use T = S, the full
set of determinant primes, so R_S compares the real factor to
the product of all finite factors. For all sufficiently large i
we have R_S(Fᵢ) > 1. Indeed the real factor grows to infinity
and Mᵢ ≤ D.

For |Tᵢ| ≥ 2√D the real eigenvalue of larger modulus has
modulus r ≥ √D and |Tᵢ| = r + D/r. Thus (1) is exactly
R_S(Fᵢ) ≥ 1. Failure gives
[opposite signs](closed-cones.md#opposite-signs).
If |Tᵢ| < 2√D and Fᵢ has infinite order then the real factor
is one and Mᵢ > 1: otherwise the rational Tᵢ²/D is integral,
forcing finite order. If Fᵢ has finite order and i > 0 then
there is a mixed identity. The monoid contains inverses and
a real hyperbolic word, so [this too](closed-cones.md#opposite-signs)
gives exponential peaks. Only finite order at i = 0 calls for
a separate test.

## 3. Passing all individual gaps suffices

Assume (1). Every product containing Y is, up to cyclic
permutation, a product of the Fᵢ. We prove that its R_S is
at least one. This implies the same for every other subset
of primes, and powers of X have all comparisons equal to one.

At each prime normalize the companion matrix of Fᵢ to
determinant one and use the coordinates (x,√D y), adjoining
√D if needed. The normalized matrix becomes

    [ Tᵢ/√D   −1 ]
    [   1      0 ].

Its maximum entry norm is exactly √Lₚ(Fᵢ). Thus by the
ultrametric inequality and submultiplicativity the product
has Lₚ at most the product of the individual Lₚ.

At the real place the inequality goes the other way. Write

    Q(x,y) = x²−Dy².

For any real root λ of λ²−Tᵢλ+D = 0 one has

    λ² (Q(Fᵢ(x,y)) − λ² Q(x,y)) = D(λ²+D)(x−λy)².

Use the root of larger modulus. Thus on Q > 0 the gains multiply,
including through changes of sign and repeated eigenvalues.
[GapStretch](../MatrixMortality/GapStretch.lean) checks the
identity and its iteration on arbitrary lists. Apply it to
successive powers of the whole product starting at (1,0).
Since Q is bounded above by squared norm, taking roots shows
that the spectral radius is at least the product of the
individual radii. This proves R_S ≥ 1 as claimed.

For completeness one must still find a closed multicone.
Use the intervals

    [Tᵢ−√D,Tᵢ+√D]          (i ≥ 0).

Starting at the first index with Tᵢ ≥ 2√D replace the whole
positive tail by [Tᵢ−√D,∞] on the projective circle. Merge
touching intervals. All directions have |z| ≥ √D or are ∞.
Thus Y takes this finite union into the first interval, and
X preserves the union. The pair has no common finite nonempty
invariant set since X has just one periodic point, moved by Y.
The [height theorem](closed-cones.md) now proves the bound.

## 4. A finite-order second letter

For this section use X(z) = z+1. Translate so that the two
diagonal entries of a lift of Y are equal. Each nonidentity
power has the form

    Zⱼ = Yʲ = [ dⱼ    −h ]     1 ≤ j < m,       h > 0.
               [ 1      dⱼ ]

Indeed all powers are linear combinations of I and Y, and a
nonscalar power cannot have lower left entry zero. Distinct
dⱼ come in opposite pairs under inversion, allowing zero.
Put kⱼ = √(dⱼ²+h). Let Z = Zₐ minimize dⱼ. Thus kₐ is maximal
and Z generates the same cyclic group as Y. For the last
assertion scale the coordinate by 1/√h: the determinant-one
lifts are rotations with angles jθ modulo π, where θ generates
the m angles. The values dⱼ/√h are their cotangents, and the
smallest is at (m−1)π/m.

**The test** is that XZ have real eigenlines (a repeated line
is allowed) and R_S(XZ) ≥ 1. Failure works exactly as before:
an elliptic of finite order now involves both letters, and
XⁱZ has arbitrarily large R_S. For this last assertion the
real trace grows after fixing the determinant, and the local
factors stay bounded since i is integral.

Suppose it passes. Then dₐ+1/2 ≥ kₐ, since dₐ > −kₐ. Read
mixed words after cancelling full Y turns and cyclically joining
like letters. Apart from pure powers, they consist of blocks
Xⁱ Zⱼ with i ≥ 1.

**Real growth.** In coordinate z−1/2 the determinant-one lift
of a block is

    1/kⱼ [ dⱼ+i−1/2      (dⱼ+i−1/2)(dⱼ+1/2)−kⱼ² ]
         [    1                         dⱼ+1/2 ].

Every entry is nonnegative and bounded below by the corresponding
entry for XZ. For the top right entry before division use
dⱼ+1/4−h+(i−1)(dⱼ+1/2). The determinant-one spectral radius
of a product of r blocks is at least that of XZ to power r,
by entrywise comparison, taking powers if necessary.

**Local growth.** Normalize Z to determinant one and work at a
prime p in a finite extension. The normalized Z has integral
trace there since it has finite order up to sign. Each Zⱼ
normalized to determinant one is therefore an integral linear
combination of Z and I by Cayley–Hamilton. In this paragraph
integral means in the local valuation ring.

Expand the trace of a product of r blocks by these linear
combinations. In each term merge neighbouring translations.
The term without any Z has integral trace. For all others use
the same companion calculation as in Section 3 after translating
the pole of Z to zero. Every XⁱZ with integer i has normalized
trace bounded in p-adic norm by

    max(1, |tr(XZ)|ₚ),

since its trace interpolates linearly between those of Z and XZ.
Thus each term has norm at most this bound to power r. This
proves that Lₚ of the whole product is at most Lₚ(XZ)ʳ.
Combining the two estimates gives R_S ≥ 1.

Finally let I = [1/2,∞] and take the union of I and its images
by the nonidentity Y powers. Each such image lies in the finite
part of [−1/2,∞] because dⱼ+1/2 ≥ kⱼ. The translation sends
the whole union into I and Y permutes the constituent intervals.
This is a closed multicone, completing the test.

The spectral reductions and decision procedure are ordinary
proofs. The two-torsion used here is orientation preserving;
the quadratic identity in Section 3 uses D > 0 and does not
by itself treat reversing letters.
