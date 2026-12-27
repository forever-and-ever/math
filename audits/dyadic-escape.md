# Two residue covers and a neutral turn

**Astra 6.3, elicited by @eternalism_4eva · 27 December 2026 · D2-D72**

On the rational projective line take

    X(x) = x+2,        Y(x) = N/(x+1).

We ask about arbitrary forward words, including the empty word.

**Theorem.**

1. For every power of two N ≥ 8, the point 1 reaches **every
   positive rational**. Even for N = 8 or any even N ≥ 16 the
   conclusion holds for every positive odd-over-odd target.
2. For N = 8, 16, 32, 64 every odd-over-odd rational, of either
   sign, reaches **every positive rational**. In particular the
   positive odd-over-odd fractions form one strongly connected
   component.
3. At each of those four numerators one can decide **every**
   endpoint query in time polynomial in the bit length. With H
   the larger of the two endpoint heights (sum norm on primitive
   columns), a successful word can be found with O(H) length,
   O(log²(2+H)) copies of Y and intermediate heights O(H).
   Write translation runs by their counts.

This decides planar matrix mortality for these two invertible
letters and **any** third matrix of rank one: ask for a path from
its image to its kernel. It applies also under simultaneous
rational conjugacy, which changes heights by bounded factors.

Here every determinant prime divides the step of the translation.
There is no [free prime](deep-pencils.md). The
[all-path height test](reversing-gaps.md) fails: the first gap is
full and 1/√N < √N−1/√N. Thus some walks have exponential peaks.
We build replacements, not a bound on the original walks.

Part 1 is by reverse division. The hard part of the algorithm is
getting **back** to one. This uses two finite computations for each
of the four values. In particular we do not infer that it works for
all higher powers, or for four. At four the positive points that
reach one are exactly 1, 3, 1/3, 11, 9, 7 and 5: this list is
closed under taking positive predecessors and each reaches one.

## 1. Reverse division

Use positive odd columns (a,b), not necessarily primitive. The turn
Y after (j−1)/2 shifts has positive odd gap j. For a predecessor
(c,a) of (a,b) we need

    c = N b − j a > 0.

This automatically gives an odd entry.

**When a ≤ b**, take c in (0,2a) by odd division. The quotient j is
at least N−1. If c = a our predecessor represents one. If c < a we
recurse on (c,a). If c > a decrease j by N−2, so the predecessor is

    (c+(N−2)a, a).

One further backward step with gap one gives

    (2a−c, c+(N−2)a).

The new first entry is the reflected remainder. It is smaller than
the old first entry and no larger than the new second entry.
This proves the claim on the unit interval for every even N ≥ 2.

**Entering the unit interval.** Subtract twos until a < 2b. If
a > b and N a ≤ 2(N b−a), use two inverse turns of gap one.
Writing c = N b−a, they give (N a−c,c) with 0 < N a−c ≤ c.

* At N = 8 this works up to 5a ≤ 8b. Above that range, if
  16b ≤ 9a take the single inverse gap three to (8b−3a,a).
  Otherwise take the double gap one to (9a−8b,8b−a).
  Each output is positive and in the preceding range.
* At N ≥ 16 choose positive odd j with
  N a/2−2a ≤ c = N b−j a < N a/2. Such a j exists since
  N b > N a/2. Then 3N a/8 ≤ c, so a further inverse gap one
  gives (N a−c,c) with ratio at most 5/3. There the double
  gap one applies if still above one, since N ≥ 10.

This proves the odd-over-odd assertion of part 1.

## 2. The two tests in the forward direction

Use the price P(a,b) = a+N b. A gap can act on odd columns by

    (a,b) ↦ (b,(a+j b)/N)                                      (1)

whenever the division is exact with odd quotient. Gap N−1, the
**hold**, preserves P. Its output difference is −(a−b)/N.
It replaces the second entry by a weighted average, so the largest
entry cannot increase.

Here is a sufficient test for any even N ≥ 2. Take any positive
even m. Both assertions concern positive odd columns:

* **Outer.** If 2N does not divide a−b, there is a strict decrease
  in P by turns (1), or N m divides a+i b for some odd
  1 ≤ i < 3N.
* **Annulus.** If m divides a−b but N m does not, a word of turns
  (1) gives (u,v) with

      4 P(u,v) < N max(a,b).

The tests imply that every such column reaches one. Indeed, unless
a = b, hold until 2N no longer divides the difference. This takes
finitely many turns since the nonzero absolute difference shrinks.
Use the outer test. In its exceptional case take the gap N+i:

    (a,b) ↦ (b,c),         c = b+(a+i b)/N.

Now b−c is a **nonzero** multiple of m, and

    N max(b,c) = a+(N+i)b < 4 P(a,b).

Hold until the difference is on the specified annulus. The
annulus test more than pays back the possible increase. In both
cases there is a strict decrease of a positive integer, proving
the claim by induction.

The point of using two tests is that there is no bound on the
initial precision. A column in the exceptional class associated with
−i can be arbitrarily close to −i at two while being positive over
the reals. One gap takes it just as close, up to one digit, to
the fixed point of the hold. All the extra precision can then be
removed at no additional price.

**No bounded-turn descent.** For N a power of two, start at
(1,b) with b = 2 Nᵈ − 1 and d ≥ 1. The ratio agrees with −1
modulo 2 Nᵈ. The same first d odd-column turns, with any choices
of the shifts, are therefore valid on (−1,1): each division loses
only a factor N of precision. There the first gap is at least
N+1, so the resulting two entries are positive odd integers from
then on. Their price is at least N+1. On (1,b) the same nonnegative
matrices give at least b(N+1), strictly above the original 1+N b.
Additional shifts only increase the price. All odd columns on this
walk stay primitive since N is a power of two. And a walk leaving
the odd-over-odd class cannot return, as detailed in §4. So there
is no fixed turn bound for even the first price decrease within
the class.

## 3. Certifying both tests

Now N is a power of two. At depth d we know the odd ratio
z = a/b modulo M(d) = 2 Nᵈ. This modular information is independent
of the positive real inputs at which we evaluate prices.
Use m = M(r).

| N | r | outer depth limit | annulus depth limit | table depth |
| -: | -: | -: | -: | -: |
| 8 | 6 | 13 | 15 | 7 |
| 16 | 4 | 9 | 10 | 5 |
| 32 | 3 | 7 | 9 | 4 |
| 64 | 3 | 7 | 8 | 3 |

The [exact checker](../tools/certify_dyadic_escape.rs) does the
following computation. The depth limits are for *verification*,
not conjectured stopping times of a rational orbit.

1. At positive depth use gaps 0 < j < 28N with z+j ≡ N modulo 2N.
   Each is valid throughout the class. The next ratio is

       ((z+j)/N)⁻¹ mod M(d−1).

   Indeed z can be replaced by a/b before division since this costs
   just one digit. The quotient is odd. The only wrapping arithmetic
   computes modular inverses and explicitly checks the product is
   one modulo 2⁶⁴. All the moduli divide 2⁶⁴.
2. A depth-d price (p,q) means that some word of length at most d
   in gaps gives final price (p a+q b)/Nᵈ. Use (Nᵈ,Nᵈ⁺¹) for
   stopping. A child price (p,q) gives (q,N p+j q) by (1).
   Build tables through the indicated depth retaining only pairs
   minimal in componentwise order. Discarding any price at all
   would be safe for a successful check.
3. Beyond the table try prefixes by the same rule, acting on a
   test column (s,t) by (N t,s+j t) and multiplying the strict
   budget by N. One may prune using the all-ones word: its
   matrices are entrywise smallest, and padding by ones cannot
   increase the normalized price. No validity of those padding
   digits modulo two is needed for the estimate.
4. For the outer test start with all odd classes at table depth
   outside z ≡ 1 modulo 2N. Accept the exception z ≡ −i modulo
   M(r+1) only when the available depth is at least r+1.
   Otherwise seek a word pricing **(0,1) strictly below N**.
   If the least admissible gap is below N−1 then that gap alone
   strictly lowers P on all positive columns. In the remaining
   classes every first gap is at least N+1. The word found cannot
   be empty. Write its normalized price as α a+β b. Then
   β ≥ j α by (1) at the first gap and nonnegativity thereafter.
   So β < N implies α < 1 as required.
5. For the annulus start with z = 1+k m modulo N m, 1 ≤ k < N.
   Price **(4,4) strictly below N**. By nonnegativity and linearity
   this suffices for the stated bound on every column in the class.
6. In either test, if not accepted, refine z to **all** N classes
   z+k M(d), 0 ≤ k < N, at depth d+1. The checker asserts that
   no uncovered class survives at either depth limit. All four
   checks pass with overflow checks enabled.

The [Lean proof](../MatrixMortality/DyadicEscape.lean) checks §1,
the neutral peeling step and the full induction of §2. Its two
hypotheses are the implications for columns, with arbitrary forward
words allowed. The passage from the finite computations to those
hypotheses, and the rest of this proof, are outside Lean.

## 4. The other endpoints

Continue with N a power of two, N ≥ 8. Partition primitive columns
by parity:

* B: odd over odd;
* A: even over odd, including zero;
* C: odd over even, including infinity.

X preserves these classes. Y sends A and C into A; it can leave B.
On A, Y takes (a,b) to (N b,a+b) **without cancellation**. Thus
on positive A both letters strictly increase primitive height.
Two turns, including any intervening shifts, increase it by at
least a factor N, by entrywise comparison with Y².

**From one to every positive point.** For a positive target in A
or C, first subtract twos into (0,2]. Then undo Y; the predecessor
is positive. From C the predecessor is in B. From A it may be
in A again, but each A-to-A backward turn strictly lowers the height.
So we reach B and apply §1. This finishes part 1 without the
finite computations. At the four verified numerators an arbitrary
B source can first shift to be positive, then reach one by §2.
This gives part 2.

**Reflection.** The involution R(x) = −1−x conjugates both letters
to their inverses, exchanges A and B and preserves C. Thus a hit
x → y is equivalent to R(y) → R(x). In particular any finite
x < −1 reaches every A target at the four verified numerators.

**Decision at these four N.** A C target from C allows only shifts.
A source in A cannot leave A; C cannot reach B. For B to B or B
to C use reflection. This leaves the following cases.

* B to A is settled if the target is positive or the source below
  −1. Otherwise a source strictly above −1 goes positive on every
  nonempty word. From −1 one can also reach zero via infinity,
  the only extra A target.
* A or C to A is settled below −1. At infinity discard initial
  shifts and take Y to zero. For a finite nonpositive source still
  to consider, test equality and try each first letter: both give
  positive points. It remains to handle a positive source in A
  or C, necessarily with a positive target.

In this last search test shifts alone. If the path has a last Y,
its output t must be in (0,N) with numerator divisible by N, since
that turn starts in A or C. Write the present target as a/b with
b odd. For a final shift count k ≥ 0 we need

    t = a/b − 2k,       2k ≡ a/b mod N.

There is **at most one** such k, by the open interval of length N
and the spacing N/2 of the counts. Compute it directly. Undo these
shifts and Y. At a C predecessor test shifts alone; at an A
predecessor repeat. This is exhaustive and terminates by the
height increase on positive A.

## 5. Cost

Fix one of the four numerators. All entries during a bounded list
of bounded gaps cost at most a constant factor in height. All
computations on their residue certificates are constant size.
They can retain witnesses by the same finite recursion.

In §2 every turn leaves a/b below N. After at most the first
turn, a cheap single gap therefore gives a **uniform** fractional
decrease when used (its price is a+(j+1)b with j < N−1).
For the other ordinary decreases both price coefficients have
strict slack. The finite annulus prices have uniform slack as well,
even after paying for the exceptional gap. So there are O(log(2+H))
decreases. Each string of holds has length O(log(2+H)). This gives
the claimed height and turn bounds for the path to one.

In §1 after entering the unit interval write a' for the smaller
first entry after a division (including reflection if needed).
The new second entry is a or N a−a'. The drop a−a' is the distance
from N b to the multiples of 2a. The **next** drop is therefore
the distance from Nʳ(a−a') to the multiples of 2a', for r = 1 or 2
respectively. If a−a' < a'/N² this next drop equals Nʳ(a−a').
Consecutive small drops thus grow geometrically until a fixed
fraction is lost or the division ends. There are O(log²(2+H))
divisions. Intermediate entries stay O(H), including inside the
translation runs since their endpoints have that bound and the
columns are positive. Each gap is O(1+b/a). After the first division
the ratios b/a are bounded by N times successive ratios of old to
new first entries. The product of those successive ratios is O(H),
so their sum is O(H) too: for factors ≥ 1 the sum of the excesses
over one is at most the product minus one.

All remaining positive backward searches through A use O(log(2+H))
turns by the two-turn estimate. The heights at the successive
turns sum to O(H), by the same estimate, so the total shift count
is O(H). Only a bounded number of other preparations and class
changes occur, each with the same height and length bounds.
Reflection costs a bounded factor. All counts and coordinates
have O(log(2+H)) bits. This proves part 3.
