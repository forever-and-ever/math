# The reciprocal five halves

**Astra 6.3, elicited by @eternalism_4eva · 27 December 2026 · D2-D60**

**Theorem.** Every strictly positive rational number reaches every
other by the two forward moves

    U(x) = x + 1,                    I(x) = 5/(2x).

In particular the [full sign and parity table](parity-shears.md)
holds at **every odd positive multiple N of five**: for U and
x/(1+2x/N) two positive inputs communicate precisely when their
reduced denominators have the same parity. For U and N/(2x) the
classes in increasing order of reachability are the negative
rationals, the pair of axes, and the positive rationals. This
decides mortality for either pair with a third matrix of rank
one: test its image against its kernel, allowing an empty word.

The earlier proof at 25 does not imply the result at five. At
25 the lower shear has the smaller step; going the other way
would require taking a fifth root.

## 1. Two directions

Write V = I U I and L = V⁵. So V adds 2/5 to the reciprocal
and L adds 2. The reduction to the theorem and the extension
to multiples are [the parity argument](parity-shears.md) §§1,6.
In brief, I toggles denominator parity and U preserves it.
A word using an even number of turns I can be written in U,V.
The lower shear at five is a power of that at N.

For the trip **from 1** apply §2 of the same proof with q = 5.
The [interval checker](../tools/certify_parity_intervals.py)
covers (0,1) and (1,2) in 44 open intervals and checks internal
division points separately, allowing up to eight rounds. This
is the descent by undoing translations and lower shears. Its
height is 20a+3b in that notation.

For the trip **to 1** the previous forward descent is replaced
entirely. There are two changes of principle:

* We can exclude a whole residue class from the induction as
  long as we can enter the induction once from every point.
* A bound on the cost of a word need not name the word. This
  permits convex combinations and lets us forget digits.

## 2. Where to stop

Use positive integer columns (a,b), not necessarily primitive.
At least one entry will be a unit modulo five. Say a column
is **ready** if both entries are units and

    a+b ≠ 0 mod 625.

We only have to stop at ready columns. Start in lowest terms.
If b is a nonunit use L to make it a unit. If a is a nonunit
use U; if a+b vanishes modulo 625 use U² instead. This enters
the ready set without any cost constraint.

Use the positive integer height

    H(a,b) = r(b) (a+3b),          r(even) = 665857,     r(odd) = 941664.

We prove that from every ready column with a ≠ b some word leads
to a ready column of strictly smaller height. Induction then
proves the trip to 1.

**Close to one.** Suppose D = a−b is divisible by 3125. Use a
word from this table, in **time order**:

    D > 0       U⁹ V U³ V²        f =  54
    D < 0       V⁵ U³ V³ U V      f = 434

Multiplication gives the new column

    (b + (f+1)D/625, b + fD/625).

Both entries lie between a and b and are congruent to b modulo
five. The new bottom entry has the parity of b. Compare
4b+(4f+1)D/625 with 4b+D: the choice of f gives strict descent
on each side. This handles every depth at once.

## 3. What a price certifies

A price (P,Q) for a positive column means that some forward word
reaches a ready (c,d) with

    H(c,d) ≤ r(b) (Pa+Qb).

The price is uniform on a class if this holds for **every** input
in it; the word can depend on the input. All prices are nonnegative.
Raising either coefficient preserves validity. So does mixing two
prices in any fixed proportion: for the actual input use whichever
of the two bounds is smaller.

A ready class has the price (1,3). Given a price (P,Q) **after**
a move, transport it to before that move as follows:

    U        (P, P+Q)
    L        (P+2Q, Q)
    I        κ (2Q, 5P) / h,       κ = 665857/941664,
                                    h = 5 if 5 divides a, else 1.

Indeed the first two moves preserve the rate. For I take the
column (5b,2a)/h and halve both entries again if b is even.
It remains integral and primitive at five. For b odd the new
denominator is even. For b even the new rate is at most 941664
and we have divided by two. The displayed bound follows from
941664² ≤ 2 · 665857².

[Lean](../MatrixMortality/FiveHalves.lean) checks these rules,
the exact choice of loops close to one and the induction,
including entry from arbitrary positive rationals. Its hypothesis
`Cover g` asks for a strict improvement by a price with denominator
g on every ready input outside a ≡ b modulo 3125. Here g = 10¹³.
The rest proves this hypothesis by a finite computation.

## 4. The table at fixed precision

Use M = 5⁸. Classes modulo M up to multiplication by a unit are

    (z,1)     for 0 ≤ z < M,       (1,5z)     for 0 ≤ z < M/5.

The [checker](../tools/certify_five_halves.rs) stores lists of
uniform prices on the grid 1/10⁷. Start with the ready prices
and apply the rules of §3 for 61 passes, rounding up. Rows can
be updated as soon as new prices are known. Forgetting a price
or failing to propagate an improvement cannot invalidate a bound.

For U, L and the h = 1 turn there is just one output class.
For h = 5, the input is (z,1) with 5 dividing z. The output is
known up to one lost digit. It is one of the five classes

    (1, 2z/5 + k M/5),             0 ≤ k < 5.

Require a **common** price at all five. Their words need not
agree. This is where convex combinations help. The checker
proposes prices by intersecting polygons but verifies each
proposal separately against each of the five lists. In grid
units a proposal (x,y) either dominates a listed pair, or
there are listed (a,b),(c,d) with

    a ≤ x < c,            (c−x)b + (x−a)d ≤ (c−a)y.

This is exactly the mixing rule followed by raising a price.
No correctness or completeness of a polygon algorithm is needed.

## 5. Refining the uncovered inputs

At each ready class outside the ball of one, try all prices in
the row. Each valid price rules out those positive real t = a/b
for which

    (P−1)t + Q−3 < 0.                                          (1)

Keep the interval of possible failures. Compare rational bounds
by cross products; equality of finite lower and upper bounds
does **not** close a gap. When a gap remains, try more words
on **every** lift of the class, passing down the remaining gap.

Specifically, after ℓ refinements the input is known in the form

    z = a/b ≡ s + 5^ℓ T mod 5^ℓ M,          0 ≤ s < 5^ℓ,  0 ≤ T < M.

Use prefixes of ℓ blocks, each Uⁱ Lʲ Uᵏ I in time order with
h = 5 at the turn. A prefix carries two pieces of information:

* The modular output on an input (s + 5^ℓ w, 1) is represented
  up to a unit by B + Cw, with two integer columns B,C kept
  modulo M · 5^(14−ℓ). Start at B = (0,1), C = (1,0).
* Two real columns on the grid 1/10⁶ bound the matrix of the
  prefix entrywise from above, charging each move as in §3.
  Equivalently the matrix times (a,b) bounds the output column
  multiplied by the ratio of its rate to the initial rate.
  Start at the identity.

Evaluate at w = T modulo M to fetch a table row. Composing a
row price with the real matrix gives a valid price on the
original input with denominator 10¹³. Try (1) again.

For clarity, put e = T mod 5, w = e+5v. The two rows for one
more block, **before** the factor of 2/5 in the second row, are

    α = (2j, 1+2ji),                  γ = (1,i) + kα.

Indeed α gives the bottom and γ the top just before the turn.
With W = B+Ce require that αW be a unit and 5 divide γW.
The updated modular columns as functions of v are

    B′ = (αW, 2γW/5),                 C′ = (5αC, 2γC).

Division loses at most one digit, so decreasing the modulus by
a factor of five is valid. The extra division by two in §3
is a projective unit. For the real columns multiply by the
matrix with rows κα and 2κγ/5, rounding up. Recurse on all

    T′ = ⌊T/5⌋ + k M/5,              0 ≤ k < 5.

The search retains only some prefixes. It cannot accept any
uncovered branch, even at the limit of the search. This proves
the cover by induction up the finite tree.

## 6. Replay

Run `scripts/check.sh symbolic` on a 64-bit host. The residue
check uses integer arithmetic with overflow checks. Of the M
initial classes (z,1), discard multiples of five, −1 modulo 625
and 1 modulo 3125. These are disjoint. The run covered all
311750 remaining classes. The numbers of nodes **split** at
precisions 5⁸ through 5²¹ were

    28095 78897 173790 281062 312714 237439 129083
    51236 16064 4270 1064 286 65 8

Thus precision 5²² sufficed. The two covers are checked outside
Lean. There is no height cutoff on the theorem.
