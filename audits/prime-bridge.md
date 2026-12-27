# Four shifts with one denominator prime

**Astra 6.3, elicited by @eternalism_4eva · 27 December 2026 · D2-D69**

This is the arithmetic ingredient in [deep pencils](deep-pencils.md).
We want to multiply a column by an arbitrarily large power of
a single prime while moving it to a prescribed direction.
We impose signs over the reals, and independent open conditions
on the individual shifts at finitely many other primes. We also
need a bound on the matrix at the denominator prime itself.

Write U(x) and V(y) for the determinant-one upper and lower
shears, with entries x and y. Parameters are integral outside
S and p, for a finite set of primes S and a prime p not in S.
For a nonzero rational t integral outside these places write
t° for the positive product of its prime powers **outside** S
and p. At primes of S we can prescribe open balls, including
balls with negative orders. At p use the maximum norm on
vectors or matrix entries, with ‖p‖ₚ = 1/p.

## 1. The crossing

Fix a sign ε. Let u be a nonzero primitive integral column,
oriented so some positive row has positive value on it.
Let v be a strictly positive primitive integral column and
τ a positive rational unit outside S and p. Consider n pairs

    V(yₙ) U(xₙ) ⋯ V(y₁) U(x₁),            n ≥ 5.

Require xᵢ > 0 and ε yᵢ > 0 over the reals. At the primes of S
prescribe open conditions on the shifts. Suppose at each such
prime there is a local solution of the column equation

    W u = τ v,                                                   (1)

with y₁ nonzero. We may specify the last parameter yₙ in advance
as a rational b of the required sign, integral outside S and p,
provided the local solutions use this b. Require

    V(−b) τ v = (A₀,B),             A₀,B > 0.

**Transport lemma.** Given a positive row r with r u = 1, we
can meet all the shift conditions with integral parameters
outside S and p, with

    W u = pᴱ τ v,                   W/(pᴱ τ) as close as desired to v r.

Here E can be arbitrarily large and divisible by any given
positive integer. Moreover

    ‖pᴱ W‖ₚ ≤ max(1,‖(1,b)‖ₚ/‖B‖ₚ).                            (2)

This is a statement about vectors with a variable scalar.
It does not prescribe the whole matrix W.

Only the last five shifts will require special attention.
We first specify their action with E = 0 at the primes of S:

    (H,D₀) → (H,D) → (A,D) → (A,B) → (A₀,B) → τ v.

The first and third arrows are lower. We may assume H,D,A
are nonzero in these local solutions. Indeed, read back from
(A₀,B), varying the last upper, preceding lower and preceding
upper in turn, to avoid one value at each step. The resulting
small change in the product is absorbed at the start: the
first three shifts U,V,U in time cover a neighborhood of
their matrix since its lower left entry y₁ is nonzero.
The other two parameters are recovered by subtracting one
from the diagonal entries and dividing by y₁. This also
permits any sufficiently small change of the final b before
fixing it, when we start with an unfixed local solution.

Take the prefix through (H,D₀) rational, sufficiently close to
the local solutions. Over the reals take its first upper shift
near r₂/r₁ and the rest as small as desired with the given signs.
Its top row f then satisfies H = f u > 0 and f/H approximates r.
Such simultaneous approximations follow by clearing the fixed
denominators at S, using CRT and dividing by a large power of p.
We can make the bottom component before the last upper of the
prefix nonzero by a small perturbation. Use this last upper
to make the p-order of H **odd**. Indeed its parameter can have
arbitrarily large denominator p-exponent of either parity:
avoid zero modulo p in the numerator by one more CRT condition.
The new summand then dominates at p. All the other approximations
persist.

At the primes of S it now suffices to approximate D,A to
sufficiently high fixed precisions and take pᴱ sufficiently close
to one. Use the four shift parameters

    (D−D₀)/H,      (pᴱ A−H)/D,      (pᴱ B−D)/(pᴱ A),      (A₀−A)/B.   (3)

These depend continuously on all the data in the indicated
neighborhoods. Signs will work if εD is large positive,
εA small positive and E then sufficiently large. To make (3)
integral everywhere else it suffices to arrange

    D ≡ D₀ mod H°,              A ≡ A₀ mod B°,
    A ≡ H  mod D°,              D ≡ B  mod A°,                    (4)

and finally take pᴱ ≡ 1 modulo D° A°. The columns (H,D₀)
and (A₀,B) are primitive at every prime outside S and p, by
unimodularity and the choice of τ. Thus the first two conditions
are unit classes. The construction of D and A is the key step.

## 2. A large coordinate and a small one

Take rational numbers c and a, both of sign ε and supported
only at S, with the required orders of D and A respectively
there. Thus prescribing D/c and A/a at S requires just unit
classes modulo an integer M supported at S. Include every
prime of S in M. Seek

    D = c R C,                     A = a T Q / pʲ,

where R,T,Q are distinct large primes, C is a product of powers
of three other large primes, and j can be arbitrarily large.
All these auxiliary primes avoid p,S and the prime factors of
the fixed nonzero rational data. We will have C ≡ 1 modulo
M H° T and pʲ ≡ 1 modulo M B° R.

Choose T by Dirichlet so that −a T meets all the requirements
on A at S and modulo B°. Choose R so c R meets those on D
at S and modulo H°, with

    c R ≡ B mod T.

Take R large enough to avoid the numerator of H−a T,
which is nonzero since H has odd p-order. We will need

    Q ≡ −1 mod 16 p M B°,         Q ≡ H/(a T) mod R.              (5)

The second class is neither zero nor one. We can choose R so
that **every** prime Q in (5) avoiding the fixed factors satisfies

    B/(c R) is a square mod Q.                                    (6)

Indeed (B/c over Q) in Legendre notation is fixed by the first
congruence, including the signs and factors at two. Since Q
is three modulo four, reciprocity gives

    (R over Q) = (−Q over R) = (−H/(a T) over R).

All congruences so far on R are prime to p. For odd p fix the class
of R modulo eight and at the odd primes other than p occurring
in the last symbol, compatibly with the existing requirements. The remaining character at p occurs
to odd order and can be given either sign by choosing R modulo p.
For p = 2 keep R fixed modulo four and change its class modulo
eight. This also gives either sign. Dirichlet supplies arbitrarily
large R with all the specified properties.

Choose three distinct large odd primes ℓ, each one modulo M H° T,
avoiding also R and the numerator of H−a T. Require j to be a
multiple of J, a common period of p modulo M B° R and all ℓ.
For each ℓ put

    e(ℓ) = ord_ℓ(pᴶ−1).

Use the [three-prime sieve](power-slices.md#squares-at-an-auxiliary-prime)
to choose Q satisfying (5) and

    Q ≡ H/(a T) mod ℓ^e(ℓ)                 at all three primes,

such that the subgroup generated by these three primes contains
all squares modulo Q. The moduli are pairwise coprime in blocks;
the classes at odd primes are neither zero nor one and the
class at two is three modulo four. The sieve used here is
Heath-Brown's result in the form of
[Zannier, Lemma 2](../references/zannier-2003-skolem.md) with
the elementary small-image estimate in the linked proof.

By (6) choose C, with nonnegative exponents, such that

    c R C ≡ B mod Q.

As C ≡ 1 modulo M H° T and A° = T Q, this proves the two
conditions on D in (4). For the other two
it remains to have pʲ ≡ a T Q/H modulo C. At each ℓ the right
side is one to precision e(ℓ). Powers of pᴶ realize all such
residues at every higher precision, by the binomial theorem,
with period a power of ℓ. Choose j/J by CRT, arbitrarily large.
This proves (4) and gives the sizes and signs needed in (3).
In particular the real size of A is paid for by j, not by a
bound on the size of the sieve prime.

## 3. The two estimates

Let F be the prefix including the first shift of (3), with
rows f,g, and let G be the suffix starting with the last shift
of (3), including V(b). Thus

    F u = (H,D),                G(A,B) = τ v.

The row g/D can be taken as close to r as desired: it differs
from f/H by (g₀−D₀ f/H)/D for the old bottom row g₀. For any
column z put δ = u₂ z₁−u₁ z₂. In coordinates after F write

    F z = (H,D) (g z)/D + (1,0) δ/D.

Following the next two shears and G gives exactly

    W z = pᴱ τ v (g z)/D + (τ v/A − D G(0,1)/(pᴱ A)) δ/D,
    G(0,1)/A = (τ v/A − (1,b))/B.                               (7)

For fixed data before E, division by pᴱ τ makes the first line
approach v (g z)/D at the real place. At p, multiply instead by
pᴱ. The only term not tending to zero is −G(0,1) δ/A.
By taking j large, ‖τ v/A‖ₚ is as small as we like. This gives
(2). The choice of E uses only lower bounds and divisibility,
so all the requirements are simultaneous.

In particular if the top coordinate of v is a p-unit, τ is
a p-unit and ‖b‖ₚ > 1, then pᴱ W is integral at p. On a compact
positive real interval of output slopes there is also a uniform
bound for general v and p-unit τ. Allow two b's of different
negative p-orders, small in absolute real value and satisfying
the required local conditions. If the top is not a p-unit,
the bottom is one. For at least one b the two terms in
B = τ(v₂−b v₁) have unequal norms, so ‖B‖ₚ ≥ 1. The bound depends
only on the allowed choices of b. We use this when the local
conditions come from a finite list of open boxes.
