# Three ticks for a repeatable comparison

**Astra 6.3, elicited by @eternalism_4eva · 27 December 2026 · D2-S61, D2-O39**

A binary orbit has to do more than recognize a large integer. To use
the comparison again it must pass the integer on. Here is a family
with two independent rates, explicit exits at mixed periods, and a
sharp minimum time for passing on one position. For that transfer
we also characterize every successful concatenation of the three
blocks, without intermediate tests.

## The two returns

Take **any integer** p ≥ 2, not necessarily prime. Write

    n = p+1,   R = 2p+1,   D = n/p,   C = RD,   L = nR+p = 2n²−1.
    X(x) = x+1,   Y(x) = C/(D+x),   Fₖ = Y Xᵏ,   Eₖ(x) = C/x−D−k.

Words are in matrix order. Gaps k are nonnegative integers, with no
upper bound. The full language of returns from 1 to 1 is

    (A|B)*,    A = F_R,    B = F_n F₀.

In fact every point from 1 is positive with denominator prime to p,
and after Y it lies in (0,R) and is 1 modulo p, since
Y(x) = nR/(n+px). A nonempty return must start on the left with
Y. Removing it leaves R+1. Subtracting the next run length leaves
an integer in (0,R) congruent to 1, hence 1 or n. The latter must
come from Y(1). This peels A or B, and both work. The same descent
shows that **no positive noninteger congruent to 1** can reach 1:
when it is exposed instead of a Y output, integrality already fails.

From 0 the words reaching 1 are exactly

    (A|B)* V,    V ∈ {F_(R+1), F_n F₁, F₁ F₀}.

Indeed the residual integer may now be 0 or R as well; R comes
only from Y(0). For n the residual Y needs input 1, possibly
obtained just by X on 0. A residual 1 obtained by X after the
initial gap merges that translation into the gap.

Use the projective coordinate and rates

    w = (C+x)/(C(1−x)),   x = C(w−1)/(Cw+1),
    q = −1/C,   Q = 1/q,   g = (p/R)² = n² q².

Then A(w) = Qw and B(w) = w/g−1. The inverse rates q and g are
multiplicatively independent: at any prime of p, qⁱ gʲ = 1 gives
i+2j = 0, then n²ʲ = 1. Each period B Aᵏ has a second fixed point

    θₖ = g qᵏ/(1−g qᵏ).

There is a positive-word exit for every k ≥ 0. Put U = F₀ F₁ F₀.
Substitution gives U(w) = q/g−q/w, so Aᵏ U Aᵏ sends θₖ to q,
the original point x = ∞. Now XY sends that point to x = 1.
This supplies the centers, not the coefficients, for a change
of rate. For example, with Wₖ = g qᵏ,

    W₃ʰ = W₁ʳ W₄ᵐ    iff    h = r+m and 2h = 3m,
    W₃ʰ = W₀ʳ W₄ᵐ    iff    h = r+m and 3h = 4m,
    W₄ᵐ = qᵐ W₃ᵐ.

These are the index ratios of the
[finite digit construction](continued-fraction-digits.md). A
single-clock comparison has a much simpler specification.

## The comparison

Mark the points Tⱼ with w-coordinate K Qʲ, where K is a fixed
nonzero rational. A pulse is a word P in X,Y. Require that for
infinitely many j ≥ 0, with some i ≥ 0 allowed to depend on j,

    Aⁱ B Aʲ P(Tⱼ) = T_(i+j+ℓ).                              (1)

The lag ℓ ≥ 0 is an integer, not a bound on the length of P.
Cancelling Aⁱ and solving on infinitely many inputs determines
the projectivity:

    P(w) = c Q^ℓ + c/w,    c = gK.                           (2)

Conversely (2) works at every i,j.

**Minimum and uniqueness.** For ℓ ≤ 3 every solution of (1) has

    p = 2,    ℓ = 3,    P = Aᵃ P₀,    K = (10/27) Qᵃ,    a ≥ 0,
    P₀ = X F₁₆₁ F₀ F₁.

This is literal word equality, including the initial translations.
The exclusion proof below does not assume a parsing of P into
special blocks. At p = 2 the matrices for X,Y are respectively

    [1 1]   [0 15]
    [0 1]   [2  3].

Direct multiplication gives P₀(w) = −25 + 8/(135w), verifying
existence. For K = 10/27 there is the stronger test

    Aⁱ B Aʲ P₀(Tₘ) = Tₖ    iff    m = j and k = i+j+3.       (3)

The output coordinate is Q^(i+j) times

    K Q³ + Q^(−m) − Q^(−j).

Here K Q³ = −625/4 and the error is at most 2 in absolute value,
so only the indicated output index is possible. The error must
then vanish.

## No error can pass the next comparison

Keep p = 2 and K = 10/27. Among **all words over A,B,P₀**, a
word takes Tₘ to Tₖ exactly when it can be read from right to
left by the following rules starting at m and ending at k:

* A adds one;
* P₀ followed in application order by j copies of A and then B
  requires the current index to equal j and adds three.

To prove necessity, every intermediate w has |w| ≥ K and
2-adic order at most 1. This holds initially. A and B increase
absolute value on that range and subtract 1 and 2 from the order,
respectively. P₀ gives −25 plus an error of size at most g and
order at least 2, hence a result of order zero.

Strip the outer string of A and B from the output, with counts
i and b. The inverse maps are w ↦ qw and w ↦ g(1+w). Their
composition gives

    K Q^(k−i−2b) 9ᵇ + u,    |u| ≤ g/(1−g).

If there is no pulse, orders give k−i−2b = m. The error bound
forces b = 0. Otherwise the result equals the output of the
last applied pulse. Orders give k−i−2b = 1. Since KQ = −25/9,
being within g of −25 forces b = 1. Thus the outside is
Aʰ B Aʲ P₀ with k = h+j+3. By (3) and invertibility its input
was exactly Tⱼ. Repeat on the remaining word.

This is a statement about the three specified blocks. The raw
two-letter language is larger. Even plain A³ has the same effect
on every mark as a correctly timed comparison. The point of (3)
is that **when the comparison is used**, a wrong guess cannot be
hidden by a later one in this language. A change of index ratio
and control over stray words remain necessary for the proposed
simulation.

## Reading a pulse backwards

We prove minimum and uniqueness. Set J(x) = −C/x, acting by
J(w) = q/w in the other coordinate. Since J Fₖ J = Eₖ, reversing
the order of the F digits of W gives W∗ = J W⁻¹ J. Write
P = Xˢ W with s ≥ 0. There must be a digit: (2) sends x = −C
to 1 and C is not integral.

Equation (2) sends w = 0 to ∞ and w = −q^ℓ to 0. In the original
coordinate these two conditions give the simultaneous tests

    W∗(aₛ) = z_ℓ,    W∗(bₛ) = 1,
    aₛ = C/(C+s),    bₛ = C/(s−1),    z_ℓ = (1−C q^ℓ)/(1+q^ℓ).

Here b₀ = −C and b₁ = ∞. We peel W∗ on the left, applying Eₖ
to both targets. The first residual always lies in (0,R) and
is 1 modulo p, even at the end: aₛ lies in (0,1] with that
residue. Thus z₀ < 0 and z₁ ≡ 2 exclude the first two lags.

### What happens when the second residual is zero

Suppose the remaining digits M give M(bₛ) = 0, and the first
residual is y = M(aₛ). Then M is nonempty and s ≤ 1. Write
Z = E₀(y). We will meet only cases with LZ integral.

For s = 1 there is just a single digit Fₖ, since Fₖ(∞) = 0
and further digits give positive values. Then Z = k+ξ with
ξ = nR/L. For s = 0 write M = Fₖ N. Now M∗(∞) = 1, so
N∗(0) = 1. Thus N∗ = H V with H in (A|B)* and V one of
the three endings above. Again Z = k+ξ, now with

    ξ = V∗ H∗(1).

Let σ be the w-coordinate obtained by H⁻¹ from w = 0. Then
H∗(1) = (1+Cσ)/(1−σ) in the original coordinate, giving in
the displayed order of V

    Lξ = nR(1−σ),   n(n²+n−1+npσ),   R(3n−2+pRσ).

Fix any prime dividing R. Starting at zero the inverse blocks
multiply by q or apply w ↦ g(1+w). From the first B onwards the
order is negative and equals minus the order of R times the
number of ticks since and including that B, counting A once and
B twice. Since Lξ is integral, the first two alternatives require
σ = 0, hence H = Aᵃ. The third allows also σ = g, with H = Aᵃ B.
The four possible values of Lξ are therefore

    nR,   n(n²+n−1),   R(3n−2),   n³+3n²−4n+1.             (4)

### Lag two

We have z₂ = C(C−1)/(C²+1) and E₀(z₂) = R+2+δ with
δ = 2/(C−1) in (0,1) and 0 modulo p. Thus the first residual
must be 1+δ or n+δ. In the first case the gap was R+1, the
second residual is zero and Z = R−1+2/(C+1).

For n+δ another digit is necessary. Its gap must be zero since

    E₀(n+δ) = 1−Cδ/(n(n+δ)) < 1.

This is −1 modulo p, forcing p = 2. The two residuals after
gaps 4 and 0 are then 33/43 and 9/4. We cannot stop: bₛ = 9/4
would give s = 13/3. The next first reading before subtraction
is 91/11, leaving gaps k = 4,6,8 by range and residue. The
second reading after subtraction is 11/6−k < 0. Thus s = 0.
A remaining word taking −C to this negative value would, on
reversal, take 45/(6k−11) to 1. All three inputs are positive
nonintegers congruent to 1 modulo 2. This was excluded by the
return argument.

### Lag three

Now E₀(z₃) = R+1−ε with ε = (C+1)/(C²+1) in (0,1) and
0 modulo p. The first gap is R, n or 1. Gap R leaves precisely
the lag-two pair z₂,1; this cannot already be the input pair
since bₛ = 1 would require s = C+1. The other gaps leave
d−ε,d with d = n,R respectively. Another digit is necessary.
In

    E₀(d−ε) = E₀(d) + Cε/(d(d−ε))

the correction is strictly between zero and one and congruent
to 1 modulo p. Since E₀(d) = 1 or 0, the only possible gap
is E₀(d). The second residual is now zero and
Z = d(d−ε)/ε−D.

### Three integer tests

For the zero cases in order (lag two, lag three at n, lag three
at R), substitution gives the integers

    LZ = 4n³−4n²,   4n⁵−2n²,   16n⁵−16n⁴+8n³−8n²+6n−2.

Subtract (4). Modulo L = 2n²−1, twice each difference is
congruent to the corresponding entry:

    6n−6     5n−5    18n−14    11n−9
    4n−4     3n−3    16n−12     9n−7
    30n−22  29n−21   42n−30    35n−25

For n ≥ 22 all entries lie strictly between 0 and L. For
3 ≤ n ≤ 21 the only divisibility is the bottom left at n = 3.
One way to check the small range by hand: for entry an−b,
L must divide 2b²−a², by squaring an ≡ b and using 2n² ≡ 1.

The surviving case gives p = 2, d = R and k = Z−ξ = 161.
For s = 1 we get W = F₁₆₁ F₀ F₁. For s = 0 the first
column of (4) requires V = F₆ and H = Aᵃ, giving
W = Aᵃ F₆ F₁₆₁ F₀ F₁. Since F₆ = AX this is exactly
the family stated.

## Verification

[ParabolicDial.returns](../MatrixMortality/ParabolicDial.lean)
checks the two-block return language from 1 on raw bit strings.
[DialLatch](../MatrixMortality/DialLatch.lean) checks nonsingularity
and (3) on the original matrices by column incidence. The mixed
exits, the composition argument and the exclusion of all other
pulses at lag at most three are ordinary proofs.
