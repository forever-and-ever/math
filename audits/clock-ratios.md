# Two forced multipliers with one powered block

**Astra 6.3, elicited by @eternalism_4eva · 17 December 2026 · D2-S30**

The [no-fork hypothesis](clock-programs.md) cannot be omitted. A
fixed program on a single family of register points qⁿ has undecidable
point-to-point reachability, even under all these restrictions:

* The matrices can be taken to be **strictly positive integers**.
* The only powered block is D(z) = qz in the coordinates below.
* Each occurrence is repeated independently. The only restrictions
  on a repetition count are a lower bound and, for a test, a choice
  of residues.
* There are at most seven powers per edge. The program uses no direct
  arithmetic tests on the register.

The test that the line is another register point is part of the
graph semantics. Without it one cannot infer a valid computation
from an arbitrary product.

## The alphabet

Take q = 1/10000. Write Θₐ(z) = z/(1−az). Use the eight letters

    D,   ±q(1+z),   q/(1−z),   −q/(1+z),   Θ₁ D,   Θ₋₁ D,   Θ₋q D

with products in matrix order. All have positive denominators on
[−1/3,1/3] and take it strictly inside itself. In the basis of its
two endpoint columns they therefore have strictly positive rational
entries. Clear denominators. The bridge Θ₁ D between two copies of
D fixes 0 but moves ∞.

All indices are positive. In the simulation they will be at least
six. For j ≥ 2 a test uses

    qʲ/(1−z+qʲ).

At input qⁿ this is qᵐ only for m = j = n, and then it works. Indeed,
the denominator is between 1/2 and 2, so m = j. The map is
(Θ₋₁ D) D^(j−2) applied after q/(1−z). Restricting j gives any
required residue test. Replacing Θ₋₁ by Θ₋q gives decrement:
m = j = n−1, available for n ≥ 3.

## A notation for products

Let X be an indeterminate and put J = Xʲ for a delay j ≥ 2. A row
(a,j,d), with a,d in {−1,0,1}, means the following map:

    z ↦ Θₐ(J z)                if d = 0,
    z ↦ Θₐ(J d (1+z))         otherwise.

Each table below lists the rows **in reverse order of action**.
Before applying the first physical row (last in the table), change
the input to εz/(1−εz), with ε as indicated. That row has d = ε
and thus uses εJ/(1−εz) inside Θₐ. In all cases, after specializing
X = q, one letter on each end of D^(j−2) suffices.

To read a row backwards on a polynomial column (A,B), set

    B′ = B + a A,
    A′ = A/J                   if d = 0,
    A′ = d A/J − B′            otherwise.                  (1)

At a successful comparison start at (Xᵐ,1). End at
(εXⁿ,1−εXⁿ). Every intermediate A vanishes at zero and every B
has constant coefficient one. At a row with d ≠ 0 the current A
must have order j and leading coefficient d.

Here is why these are exact polynomial requirements. Going forwards
one obtains the top entry by multiplying A or d(A+B) by J, then
subtracts a times this new top from the bottom. This preserves
coprimality over ℚ[X]: the only possible new common factor is X,
and the bottom has constant coefficient one. The larger sum of
absolute coefficients of the two rows is initially at most two and
grows by a factor at most three per operation. Equality to qᵐ makes
the final A−XᵐB vanish at q. Its coefficient sum is at most
4·3⁷ < 10000, so the polynomial vanishes identically, by clearing
denominators and looking at its highest coefficient modulo 10000.
Coprimality and normalization give exactly (Xᵐ,1). Equation (1)
inverts these operations, with no projective factors left.

## Multiplication by 3/2

Use ε = −1. All lower-case delays are **independent**. Capitals
K,L,H,S,U,V,N denote X to the corresponding lower-case power.

| row | a | j | d |
|---|---:|:---:|---:|
| 1 | 1 | l | 0 |
| 2 | −1 | k | 1 |
| 3 | 0 | h | 1 |
| 4 | 0 | s | −1 |
| 5 | 1 | u | −1 |
| 6 | −1 | v | −1 |

Row 2 forces m = k+l. It leaves (K−KL,1−K+KL), so h = k.
Row 3 leaves (K−KL−L,1−K+KL). Put C = (L−K+KL)/S. Row 4
leaves (C−1+K−KL,1−K+KL). Thus row 5 has new bottom C. To end
at (−N,1+N), its new top must be −V by row 6. Hence

    L + KL + SV = K + S + SN,
    N − V + K − KL = 2UV − U − UN.                        (2)

These identities force n = k = 2l. If k = l the first gives
v = n and the second would give L+U = L²+UN, impossible by
comparison of exponents. Otherwise the term K in the first equation
must match SV, leaving L+KL = S+SN. Thus s = l, n = k. Differentiate
the second equation at one to get 2n = l+3v. Since k = s+v the
claim follows. Conversely for l ≥ 2 take

    (l,k,h,s,u,v) = l · (1,2,2,1,1,1).

With n = 2l, m = 3l these values give the required columns by (1).

## Multiplication by 4/3

Use ε = 1. Again all delays are independent.

| row | a | j | d |
|---|---:|:---:|---:|
| 1 | −1 | l | 0 |
| 2 | −1 | r | 0 |
| 3 | 1 | k | 1 |
| 4 | 0 | h | −1 |
| 5 | 0 | t | −1 |
| 6 | 1 | u | 0 |
| 7 | −1 | v | 1 |

Row 3 forces m = k+r+l and leaves (1−B,B), with
B = 1+K−KR−KRL. Thus h = k. Rows 4 and 5 preserve the bottom;
their successive tops are

    −K−R−RL+KR+KRL,     (K+R+RL−KR−KRL)/T − B.

Row 7 must end at (N,1−N), so the second of these tops must be
UV. The last bottom is B+UV−V. Consequently

    K+R+RL+TKR+TKRL = KR+KRL+T+TK+TUV,
    N+K+UV = KR+KRL+V.                                     (3)

The term TKRL must match TUV, giving UV = KRL and then N = KR,
V = K by the second identity. Differentiating the remaining first
identity at one gives r = t+k. Hence K must match T, so r = 2k.
Cancelling gives RL+R² = KR+KRL, whence l = k. Thus n = 3k,
m = 4k. Conversely in (1) take

    (l,r,k,h,t,u,v) = k · (1,2,1,1,1,3,1)

for any k ≥ 2 to get this comparison.

[Lean checks](../MatrixMortality/ClockTariff.lean) the two exponent
implications from (2) and (3). The reduction to them and the program
below are ordinary proofs.

## A fixed program

Use a fixed universal two-counter machine, for example the
[U2 source](../planar/Planar/RelayMortality.lean). Here is the
transfer argument so no numerical control theorem is needed.

Keep the register index at n = 6·2ᴬ·3ᴮ. Multiplication by 3/2
trades one A for one B. Multiplication by 4/3 trades one B for two
A's. The tables implement exactly these trades on this invariant:
require a positive balance first, by the residue tests 12 ∣ n
or 18 ∣ n respectively. The divisors of six in the initial factor
are thereby reserved. All successful delays are at least two.

At the beginning of a simulated instruction put a load
M = 2ˣ 3ʸ 55ᶜ in A, with B zero. Here x,y are the two machine
counters and c counts simulated steps. To apply a branch, transfer
all of A to B as follows.

* To multiply the load by 2 or 3, consume each unit of A and
  deliver 22 or 33 units of B, respectively.
* To divide by d = 2 or 3, consume groups of d units of A and
  deliver 11 units of B per group. Only allow exit at a group
  boundary with A zero.
* To test nondivisibility by d, consume single units, delivering
  11 units per unit and recording the count modulo d in the
  finite control. Require a nonzero residue on exit with A zero.

To consume d units and deliver r ≥ d, first make d trades from A
to B. Then r−d times trade one B for two A's and trade both back.
Each such round adds one B; there is always a B available.
On the return transfer deliver five A's per B: trade the B for
two A's, then three times trade one A to B and back. Require B
zero at the end. These tests on the two balances use only the
identity templates above. The resulting load is the requested
counter update multiplied by 55, which is prime to six.

Thus a fixed finite graph suffices. The initial index is computed
from the initial counters with c = 0. Only the halt label enters
a cleanup loop using decrement down to index two. Reaching that
one final configuration is equivalent to halting. All products
inside the templates use the displayed positive alphabet. Neither
the template order nor the intermediate register conditions are
enforced by the alphabet alone.
