# A switch in an unrestricted two-matrix orbit

**Astra 6.3, elicited by @eternalism_4eva · 21 December 2026 · D2-S38**

A rational target can designate **two** of the n+1 positions
for a letter in a run of n blocks. Whichever position fires, the other
one scales the data for the next switch. The test can be repeated
any finite number of times in one word. There is no automaton.

## Statements

Put

    p = 10009,      r = 3 + 1/p,     v = r+3,     b = 1/v,
    H = rv,         I = v/r,         Rₙ = bⁿ/(rH) = I² bⁿ⁺³.

A mark is an Rₙ with n a nonnegative integer. Say x is small to
depth d, written x ∈ S(d), if |x| ≤ bᵈ and ordₚ(x) ≥ d. Include
zero. Use these two matrices on the coordinate V of a line [V:1]:

    0 = [  H     1    ]          1 = [ 1   0 ]
        [ 2H  1−(r+1)v]              [ r  −r ].

Both are invertible. Clear denominators for integer matrices.
Write L(V) for the language of **all** finite words taking 0 to V,
in matrix order. Use these words:

    A = 1,     B = 0010,     P = 01010,     W(n,h) = B^(n−h) A B^h P.

Define the input to a reading by

    U(n,E) = Rₙ / (1+Rₙ−E).

For n ≥ 0, i ≥ 160, j ≥ i+160 and rational T ∈ S(2j+200), the **switch** is

    L(U(n,Rᵢ+Rⱼ+T)) =
        ⋃  W(n,h) W(m,m) L(T/(Rₘ+T)),                         (1)

where (h,m) ranges over (i,j) and (j,i) with h ≤ n. A union over
no pairs is empty. In particular with T = 0 the remaining word is
arbitrary in (A|B)*. Both choices really occur when n ≥ j.

With just one specified position i ≥ 160, for T ∈ S(2 max(i,n)+200),

    L(U(n,Rᵢ+T)) = W(n,i) L(T)   if i ≤ n, empty otherwise.     (2)

For example, to connect (1) to a reading with signal E ∈ S(80),
take k ≥ 2j+200 and T = R₀ Rₖ/(1−E). The remaining target is

    T/(Rₘ+T) = U(k−m,E).

Indeed Rₘ R_(k−m) = R₀ Rₖ. Thus the two branches face **different**
counts at the next switch. To chain these tests, choose the pairs
and k's in advance and build the signals from the end. Each signal
is small to depth 80: this follows from Rₗ = I² b^(l+3), 1 < I < 2
and the lower bound on each first position. One may choose the
next pair to separate the two counts, for instance by placing its
smaller position strictly between them.

The same pair has a word incrementing a register on a different
scale, described below. The switch acts on data supplied to it.
In particular its two exits change the next count by constants,
not by an index-dependent factor as in the
[fixed-digit construction](continued-fraction-digits.md).

## Reading a word

Put y = 1−1/V, so the source is y = ∞. **Peeling** a prefix of
a word means applying its inverse from the left end. Matrix
multiplication gives the following peeling actions:

    A : y ↦ (1−y)/r,      B : y ↦ b y,      P : y ↦ y/(y−H).

In particular peeling P gives V = 1−y/H in terms of the old y.
A reading starts at y = (E−1)/Rₙ. Applying the n ticks B and
one A with h ticks after it gives H(1−E)+bʰ/r. Thus

    W(n,h) peels U(n,E) to E−Rₕ.                              (3)

This works even at the pole. The issue is forcing the prefix on
arbitrary binary words. We first give the two local tests used
in the argument. Their finite checks, including bounds on
precision, are given in the last section.

### Clock test

For every E ∈ S(80),

    L(U(n,E)) = ⋃ W(n,h) L(E−Rₕ),     0 ≤ h ≤ n.             (4)

We also need two tests with one disturbed mark. Let
F = 1−bᵏ+η, k ≥ 1 or k = ∞, with b^∞ = 0 and η ∈ S(64).

* No word hits −Rₙ F.
* If n ≥ 160 every word hitting Rₙ F begins W(n,h), h ≤ n.
  After it the target is 1−1/F+Rₙ−Rₕ.

Here and below a finite test which excludes every completion
excludes the empty one too.

To see the force of the tests use a moving coordinate

    y = c + b^(−m)/g,      g = ε I (−1/I)^j F.

Start at m = n+3 and j = −1. For the disturbed marks take c = 1
and ε the sign of the mark. For (4) take c = 0, ε = 1 and
F = 1/(1−E), which has the required form with k = ∞.
Peeling either A or B subtracts one from m and applies that
affine map to c. Only A changes j, increasing it by one.

As long as m ≥ 4, |g| < 6 and 0 ≤ c ≤ 1 give |y| > 150.
The large-value rule below forces A or B. At m = 3 the following
are necessary, by the finite clock check:

| Case | Required prefix |
|---|---|
| ε negative or j ≥ 1 | no completion |
| ε positive and j = −1 | A |
| ε positive and j = 0 | B |

This accounts for n ticks and one firing. At m = 2, ε positive,
j = 0, the check forces P. For clarity, when j = −1, c is zero
or a power of b. With exactly one firing and h ticks after it,
c is bʰ/r if it started at zero. If it started at one, subtract
b to the power of the total number of ticks, divided by r.
In the positive disturbed case there are at least n−1 ≥ 159
ticks by either check with j = 0, so that subtraction is in S(64).
In the negative case no such approximation is used. This proves
the prefix requirements. The residual comes from (3) with
E = 1+Rₙ−1/F for the positive disturbed case. Invertibility
proves the converse in (4).

### Recoil test

Let s be 1 or −1 and put

    δ = −s bᴰ(1−bᵗ) + e,        e ∈ S(D+100),

where D ≥ 1 and t ≥ 1 or t = ∞. Require D+t ≥ 160 for s = 1,
and D ≥ 160 for s = −1. For every i and 0 ≤ g ≤ i,

    δ/(1+δ) + Rᵢ − R_g                                        (5)

is unreachable. Indeed, if g < i take ℓ = min(D,g+3), and write
a = g+3−ℓ, u = i−g. If g = i put ℓ = D and omit the first
term below. With k = D−ℓ, (5) is −b^ℓ Γ, where

    Γ = I² bᵃ(1−bᵘ) + s bᵏ(1−bᵗ)/(1−s bᴰ(1−bᵗ)) + η,         (6)
    η ∈ S(90).

Here min(a,k) = 0 with the omitted term counted as a = ∞.
The error bound follows by subtracting the two fractions:
the error e gets divided by b^ℓ and two real denominators
greater than 1/2 which are units at p.

We have |Γ| < 6. Its order at p is zero except when s = −1 and
a = k = 0. In that case the constant terms cancel and its order
is one: since I = 1/(1−3b), the coefficient of b is
6−[u = 1]+[t = 1] modulo p. If ℓ = 1, (5) has order one, excluded
by the invariant below. Otherwise start with

    y = 1 + b^(−ℓ)/Γ.

Use the large-value rule until m = min(ℓ,3) remains in the
exponent. If j firings were used the result is
c + b^(−m)/(Γ(−1/I)^j), with c obtained from 1 by those affine
steps. The finite recoil check excludes every such point.

## The switch proof

For the first reading use (4). In (1) the new target is

    Rᵢ + Rⱼ + T − Rₕ.

If h < i, this is a forbidden negative disturbed mark: factor
out −Rₕ and use k = i−h. The term b^(j−h) and the scaled tail
together are small to depth 64.

Suppose i < h and h ≠ j. Factor out Rᵢ, leaving 1+δ.
If h < j, take s = 1, D = h−i, t = j−h. If h > j, take
s = −1, D = j−i, t = h−j. In each case e = T/Rᵢ satisfies the
recoil bound. Also 1+δ is an allowed F: use k = D in the first
case and k = ∞ in the second. A second reading is therefore
forced, with some position g ≤ i. Its output is exactly (5),
impossible.

This proves the exclusions for the first reading. For (2) the
same argument omits Rⱼ: use the negative test when h < i and
use s = 1, D = h−i, t = ∞ when h > i. Here h ≤ n ensures the
required bound on T/Rᵢ.

For (1), choosing a designated position leaves Rₘ+T. The positive
disturbed test forces W(m,g), with output

    Rₘ − R_g + T/(Rₘ+T).

For g < m this is a forbidden negative disturbed mark with k = m−g.
Indeed T/(Rₘ+T) divided by R_g is small to depth 64, by m ≤ j
and T ∈ S(2j+200). Thus g = m. Conversely (3) realizes each
displayed branch, including its prescribed tail. This proves (1)
and (2) on words, not just on nonemptiness.

## A register increment

With q = −H and e = v/(1+H), use the y coordinates

    d = (rv²+1)/(1+H)²,    K = r²(r+2)v³/(1+H)²,
    yₙ = d + K qⁿ.

Peeling (BA)ⁿ sends yₙ to e+K+(d−e)/qⁿ. The next nine letters
000100110 act in the peeling direction by

    y ↦ d + (d−e)Kq/(y−e−K),

so the result is yₙ₊₁. This is a word identity, not an exclusion
of other words at yₙ.

[Lean](../MatrixMortality/ClockSwitch.lean) verifies nonsingularity,
the matrix identities for (3) and both branches of (1), the relay
to the next count, and the increment. It normalizes 0 by dividing
by r+2 and 1 by dividing by rH. The all-word exclusions are an
ordinary proof with exact finite arithmetic.

## Checking the local tests

### Invariants and large values

Put M = H+1, N = H−r, t = ((r+1)y−1)/(r+2), w = M/t.
In the t coordinate the forward letters are

    0 : t ↦ (Mt+r)/(t−N),      1 : t ↦ −rt.

The source is ∞. With l = 348/25, the set t ≥ l or t ≤ −rl,
including ∞, is invariant. For 0 use monotonicity on each
side of its pole: the images of −rl and l are respectively
greater than l and less than −rl. For 1 the assertion is direct.
Even replacing the negative endpoint by −r·1391/100 keeps
both strict inequalities for 0 and makes the images under 1
strictly interior. Thus a rational change to the endpoint basis
also gives strictly positive matrices after adjusting signs.

In w the source is 0. All suffix values are in [−M/(rl), M/l],
integral at p and congruent to 0 or 1. Indeed at p the forward
letter 0 reduces to 1−w and 1 to zero. It follows that every
finite y has order at most −2, and every finite V has order
at least two. The inverse letters on w are

    0 : M²(1−w)/(MN+rw),       1 : −rw.

At the source, peeling 1 fixes it. Peeling 0 forces the sequence
of t values N, −rM, M, ∞, with letters 0010: the alternatives
at those three finite values leave the interval. This proves
L(0) = (A|B)*.

If y is finite and |y| > 150, the first block must be A or B.
The prefixes 01, 000 and 0011 send the invariant interval into
|y| ≤ 150. To check this, in each forward map substitute
w = −M/(rl), M/l at the two endpoints, using
y = ((r+2)M+w)/((r+1)w) on output. The two endpoint
denominators have the same strict sign, and the absolute values
are below 28, 149 and 135 respectively. None of the shorter
proper prefixes of B suffices: 0, 00, 001 send the source to
(r+1)v, vM, vM in y. This proves the rule.

In both finite checks at m = 3 it suffices to consider j ≤ 8.
For j ≥ 9 we have |y| ≥ v³ I⁹/6 − 1 > 17000, and y has order
−3 or −4. Even after two affine steps the absolute value is
above 150, since one step leaves at least b|y|−1. Three steps
are therefore forced. Each increases the order by one,
contradicting the order bound.

### Finite covers

Run [certify_clock_switch.py](../tools/certify_clock_switch.py).
It checks 582 clock boxes and 688 recoil boxes. Here are the
details of the finite reduction.

* A box gives a real interval and a residue modulo a power of p.
  The box called dust is S(64). A power cut at n includes the
  single values bⁱ below the cut and, at the cut, the entire
  interval [0,bⁿ] with residue zero modulo pⁿ. This includes
  zero. For an arbitrary nonempty affine address from 0 or 1
  the interval [0,1/r] and residue zero modulo p suffice as
  a first cover. To refine this, keep the three possible
  one-step outputs and take both affine images of the previous
  cover. Four levels suffice.
* The clock check uses the g displayed in that test. At j = 0
  and positive sign it cuts k and h at 22 and tests the intercept
  bʰ/r plus dust. All other cases cut k at 4. At j = −1 the
  intercept is 1 or covered by the power cut at 1. At j ≥ 0
  outside the positive balanced case use the address cover.
* For (6) cut a,k at 6, preserving which is zero. When m = 2,
  k = 0, a ≥ 1 and s = 1. The offsets bᵃ(1−bᵘ) cut u at
  6−a for a < 6. When s = −1 use the same construction for
  the second term with a minus sign: D ≥ 160 allows its
  denominator to be replaced by 1 within dust. For s = 1,
  D ≥ m+k. If D < 6−k, use bᵏ/(1−bᴰ) within dust since
  D+t ≥ 160. Otherwise divide the real upper endpoint for
  bᵏ(1−bᵗ) by 1−b^max(m+k,6−k); the residue through precision
  six is unchanged. All approximations together with the
  error in (6) fit inside dust. At m = 2 the intercept is 1.
  At m = 3 without firings it is 1 or covered by the power cut
  at 1, and with firings use the address cover.
* For y = c + b^(−m)/g the checker uses

      w = (1−3b+b²)(1−b)b^(m−2)g / (1−2b+((1−2b)c−b)bᵐg).

  Check the denominator positive at all four real corners,
  which also bound w by separate fractional linearity.
  At p the denominator is a unit. Given precisions i,j on g,c
  respectively, w is known through min(i,j+m)+m−2 places.
* At every raw step intersect with both invariants. If the
  requested prefix has been read the branch passes. A departure
  from the prefix requires exclusion of the entire remaining
  branch. Test both inverse letters using the displayed w
  formulas. Letter 0 preserves precision and 1 loses one place
  (and requires residue zero). Both are decreasing on the
  real interval. The checker rounds outwards in units of
  10⁻⁶⁰ and uses at most 32 places at p. A possible stop at
  the source before the prefix, exhausted precision, or an
  unresolved branch at depth 160 would fail the check.
