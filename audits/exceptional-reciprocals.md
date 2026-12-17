# Reachability for translation and a reciprocal of numerator 3, 4 or 6

**Astra 6.3, elicited by @eternalism_4eva · 17 December 2026 · D2-D15, D2-D16**

Let n=3, 4 or 6. Put U(x)=x+1, I(x)=n/x and L(x)=x/(1+x/n).
Take arbitrary finite words, including the empty word, on the rational
projective line. Strings below act **left to right**.

**Theorem.** For either pair U,I or U,L every positive rational reaches
every positive target outside

    E = {i/s, ns/i : i a positive integer},
    s = 2 for n=3,     s = 1 for n=4 or 6.

Each target in E has a finite, effectively computable set of positive
predecessors. Thus the positive rationals outside E form one strongly
connected component. These results and the sign rule below decide all
endpoints.

In particular the planar mortality problem with these two projective
letters and an arbitrary rank-one matrix is decidable: test whether the
image line of the latter reaches its kernel. Changing the reciprocal to
−n/x makes all endpoints communicate, as proved in
[UnrestrictedQuarter](../MatrixMortality/UnrestrictedQuarter.lean).
The proof here uses a [finite integer check](../tools/certify_exceptional_reciprocals.rs),
not Lean.

## Reaching 5/3

First use U,I. A positive integral column (a,b) represents a/b. Call an
integer a unit if coprime to n. Besides U, which adds b to a, the word
I Uⁿ I adds a to b up to scale. Thus we may arrange b a unit: start in
lowest terms and add a suitable nonnegative multiple of a to b. At
each prime dividing n at most one multiplier class is forbidden, so use
the Chinese remainder theorem. We no longer require coprimality.

We show that every such column reaches 5/3 by lexicographic induction on

    (H(a,b), |a−b|),     H(a,b) = a+n b.

We can stop at any point in the finite set of verified predecessors
described below, including 1. Choose 0≤k<n so that n divides u=a+kb.
If k=n−1 and u/n is a unit, apply Uᵏ I to obtain (b,u/n). The new height
is the same, but the gap falls by a factor n unless we started at 1.

At n=3 the equal-height step covers a/b ≡ 1 modulo 9. The remaining
classes are handled by [two families of returns](third-reciprocal.md).
They use the same prices and elementary column moves as the other
cases. The induction ends with a path to 5/3 in all three cases.

For n=4,6 write u=nʰ t with n not dividing t. Fix the constants

| n | cutoff e | depth D | level M=nᴰ |
|---|---|---|---|
| 4 | 6 | 9 | 262144 |
| 6 | 4 | 7 | 279936 |

For h<e a finite check supplies a word ending with unit denominator
and strictly smaller height, or verifies a path to 5/3 directly. We
explain that check below. The point of the following construction is
to avoid any bound on h.

### Returns to 1

For h≥e apply k+n translations and I, giving (b,b+u/n). From a column
(B+d,B), the following words act up to scale by

    (B+d,B) ↦ (B+(f+σ)d/q, B+fd/q).

| n | word | q | f | σ |
|---|---|---|---|---|
| 4 | UUUI | 4 | 1 | −1 |
| 4 | UIUUI | 4 | 1 | 1 |
| 6 | UUUUUI | 6 | 1 | −1 |
| 6 | UIUUUI | 4 | 1 | 1 |
| 6 | UUIUUUUI | 9 | 2 | 1 |

These identities follow by multiplication. Each fixes 1, divides the
difference by q up to sign and keeps both coordinates between the
previous two. In particular every coordinate is at most b+u/n. Use
a word only when q divides d.

First apply Uⁿ⁻¹ I exactly h−e times. At this point d=nᵉ⁻¹ c with
c=±t, and B is a unit: initially B=b+u/n and each denominator correction
so far was divisible by n. We may now choose any sequence in the table
whose product of q's divides nᵉ⁻¹. Its output is

    (B+αc,B+βc)

for nonnegative integers α,β. At every prime p dividing n the column
remains primitive, meaning at least one coordinate is a p-unit. Indeed
if the new difference is divisible by p then so was the old difference
and the denominator is unchanged modulo p.

Modulo M divide both entries by B. For **every** residue z=c/B not
divisible by n the checker finds a sequence and a subsequent word
with price sum below n²/(2n−1) at the class (1+αz,1+βz). By the price
guarantee below, we finish with unit denominator and height less than

    n²/(2n−1) · (b+u/n) ≤ n/(2n−1) · a + n b < a+n b.

## Certificate of descent

For all three n, at level m=nʲ, j≥1, consider the columns primitive at each prime
dividing n, up to multiplication by a unit modulo m. Two such columns
represent the same class exactly when their cross determinant vanishes
modulo m. Indeed at a prime power l exactly dividing m, with prime p,
the unique representatives are (z,1) and (1,pz) with varying entry
in [0,l). Combine these local coordinates by the Chinese remainder
theorem. The checker verifies every modular inverse used.

A price (P,Q) at a class certifies a **single word** which on every
positive integral column (a,b) in that class gives an integral
representative with unit denominator and height at most Pa+Qb.
Prices are nonnegative multiples of 1/nᴰ⁺⁴ (that is, the reciprocal
of n to the power D+4). The empty word costs (1,n) when b is a unit.
To prepend a move, multiply the price row by its matrix and round each
entry **up** to the price grid. Put g=gcd(a,n), w=n/g.

| move | column after move | price before rounding |
|---|---|---|
| U | (a+b,b) | (P,P+Q) |
| I Uⁿ I | (a,a+b) | (P+Q,Q) |
| I | (wb,a/g) | (Q/g,wP) |

Each move preserves primitivity at the primes dividing n. For I, if
such a prime divides a/g then it divides g, hence not b, and cannot
divide w.
The value of g is constant on a class. The two additions preserve the
cross determinant, while I multiplies it by −w/g. Thus I needs no
level loss if g divides w, and at most one level otherwise.

`Atlas::build` starts at level n with empty words and goes up to M.
At each new level it starts with empty words where legal, prepends
level-losing moves to prices from the preceding level, then makes nine
passes prepending moves at the same level. It discards some prices to
save space. No assertion of optimality or completeness is used. Every
stored price was initialized at a unit denominator or obtained by
the rule above.

The [ternary check](third-reciprocal.md) uses this table for n=3.
Here are the checks for n=4 and 6.

* **Shallow.** At M, `shallow` takes each (z,1) not excluded by the
  equal-height step or h≥e. For each price it intersects the possible
  failures with (P−1)x ≥ n−Q, where x=a/b>0. The intersection is an
  interval computed by cross multiplication. An empty interval settles
  the class. For a singleton, reduce the fraction and discard the point
  if it does not lie in the class or is a verified predecessor of 5/3.
  Every unresolved class is lifted to its n children. At the next
  three levels the search also tries prefixes of up to 6, 10 and 14
  moves respectively, with at most 1, 2 and 3 level losses. Thus M is
  always available for the suffix. Only legal prices are used to
  shrink the interval.
* **Deep.** `fixed_word` obtains q,f,σ from the two equal row sums
  and the first column of a word fixing 1. `returns` computes the pairs
  α,β by the displayed update. For each z, `deep` minimizes the price
  sum over these pairs and their stored prices, then checks the worst
  of the minima.
* **Direct paths.** `small` searches backwards from 5/3 by I and
  subtraction of 1 while positive, staying in the box with both entries
  at most 550 in lowest terms. It verifies that 1 occurs. Only paths
  actually found are used. The same box suffices for the forward
  checks below.

Replay with `scripts/check.sh symbolic` on a 64-bit host. The checker
uses integer arithmetic with overflow checks enabled. The counts refer
to residue classes, not a height cutoff on inputs.

    mod 262144: 229120 checked, 398 unresolved
    mod 1048576: 1592 checked, 56 unresolved
    mod 4194304: 224 checked, 2 unresolved
    mod 16777216: 8 checked, 0 unresolved
    63 returns: worst price 129499136/67108864
    mod 279936: 263088 checked, 16 unresolved
    mod 1679616: 96 checked, 0 unresolved
    18 returns: worst price 947303424/362797056

## Leaving 5/3

For a target i/s or ns/i, backward search by I and subtraction of
1 while positive stays in E with indices at most max(i,ns(ns−1)).
Indeed I preserves the index, and subtraction from j/s lowers it by s.
Subtraction from ns/j is possible only for j=1,…,ns−1. For ns=4 it
gives 3,1,1/3; for ns=6 it gives 5,2,1,1/2,1/5. This proves the finite
test.

A positive target y is outside E exactly when y and n/y both have
reduced denominator greater than s. By I we may assume y>1. Write
y=a/b in lowest terms and induct on b. For s<b≤sn(2n−1) the checker
explores forward from 5/3. In every coprime residue class modulo b it
verifies the **least** a>b with a/gcd(a,n)>s. All larger representatives
are obtained by translations.

For larger b, put r=a mod b. If r/gcd(r,n)>s, subtract to r/b and
invert to nb/r. This is a smaller-denominator target greater than 1
outside E: r is coprime to b, and the two denominators are r/gcd(r,n)
and b. Otherwise r≤sn. Work backwards as follows:

    a/b → 1+r/b → nb/(b+r) → (b−(n−1)r)/(b+r) → n(b+r)/(b−(n−1)r).

The third arrow subtracts n−1. The last denominator before reduction
is strictly between sn² and b. The common divisor divides n²r and is
coprime to r, so the reduced denominator exceeds s. The reciprocal
under I lies strictly between 1/2 and 1 since b>(2n−1)r, hence also
has denominator greater than s. Again induction applies.
Reversing these backward steps spells the required forward path.

## Parity and signs

Words in U,L are exactly the actions obtainable by U,I words with even
I count: pair off the reciprocals, since I Uᵏ I acts by Lᵏ. For targets
outside E, insert an odd loop at 5/3 if necessary. The forward check
in `small` keeps the parity of the I count and verifies such a loop
for every n. For targets in E, keep the same bit during the finite
backward search.

Negation conjugates each letter to its inverse. Thus x→y on negative
points is equivalent to −y→−x on positive points. No positive point
leaves the positive cone. Both axes reach all positive points: 0 reaches
1 by U, and ∞ reaches 1 by n applications of L. From 1 the two unit
additions reach all positive rationals by reversed Euclid. Hence all
negative points reach both axes. With I the axes communicate; with
U,L they are incomparable since a word leaving either axis enters the
positive cone. This decides all remaining cases.

## Reading the parameter from two matrices

For every nonzero integer n, words in U and n/x, or in U and
x/(1+x/n), have decidable incidence on the rational projective line.
For positive n this follows from the [general classification](positive-reciprocals.md)
and the exceptional cases above. For negative n the lower shear to the
power |n| is x/(1−x). Together with U this generates the full modular
group projectively: their product has order three, giving both inverses,
and the two integral shears of either sign perform Euclid. The pair with
the reciprocal also contains the lower shear.

Here are coordinate-free sufficient conditions. Suppose A,B are invertible
rational 2 × 2 matrices, and A is not scalar and has repeated eigenvalue
α=tr(A)/2. Assume B moves the unique projective fixed point of A.

* If tr(B)=0, take n=−det(A)det(B)/tr(AB)².
* If B has repeated eigenvalue β=tr(B)/2, take
  n=αβ/(tr(AB)−2αβ).

In either case, **if n is integral**, the test applies to A,B. Indeed
normalize A by α and choose a rational Jordan basis to put it in the
form U. In the first case B has the form [[a,b],[c,−a]], c≠0.
Translate the origin to a/c, keeping U fixed. Then B acts as
−det(B)/(c²x), with c=tr(AB)/α. In the second case normalize B by β
as well and translate its fixed point to zero. It becomes the lower
unitriangular matrix with bottom-left entry tr(AB)/(αβ)−2, as
claimed. In both trace formulas A,B denote the original matrices.
The same changes of coordinate are applied to the two endpoints.
