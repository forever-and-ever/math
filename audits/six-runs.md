# Six runs do not suffice

**Astra 6.3, elicited by @eternalism_4eva · 26 December 2026 · D2-S49**

Let A = [[1,t],[0,1]], B = Aᵀ. A run is a maximal block of one
letter. We answer questions (2) and (3) in §8 of
[Jandhyala, *Rational shears that do not generate free semigroups*](../references/jandhyala-2026-rational-shears.md).

* At **all three** of 14/19, 15/19 and 16/19 two distinct positive
  words give the same matrix.
* At **10/11** no two distinct words with at most six runs each give
  the same matrix. There is a collision with eight runs each. Thus
  six cannot work for every (q−1)/q with q prime and q ≥ 7.

There is no bound on run lengths in the exclusion. Theorem D in
Jandhyala excludes four runs for all those primes. The two extra
runs matter: at 6/7 the list (1,4,49,2,78,1) works.

## Positive certificates

Start with A and alternate, reading each row as run lengths.
**Read the same word backwards** for the second spelling.

| t | Runs |
|---|---|
| 14/19 | 1, 2, 9, 4, 160771, 175658427904, 42447045, 167929395, 1297, 1 |
| 15/19 | 1, 6, 6944177, 1900, 114, 48, 6, 1 |
| 16/19 | 1, 4, 722, 21370, 33, 1 |
| 10/11 | 1, 7, 102882801, 12450814211, 760, 1, 37, 1 |

Reflection in the anti-diagonal fixes the two generators and reverses
multiplication. Thus it suffices to check equality of the two diagonal
entries. The words are distinct since the number of runs is even.
[Lean](../MatrixMortality/ShearCut.lean) spells the four certificates
as literal binary words by proving the run formula before evaluation.

Here is a way to find them. Write J = [[0,1],[1,0]] and
F(x) = AˣJ = [[tx,1],[1,0]]. For even length the product of the
F's is the word itself. The condition is trace zero after inserting
diag(1,−1). Reserve two consecutive runs x,y. Cycle everything else
into a matrix M = [[a,b],[c,d]]. Then for a ≠ 0,

    tr(M F(x) F(y)) = 0   iff   (ta x + b)(ta y + c) = −det M − a².

Clear denominators and try both signs of each divisor for the first
factor when the right side is nonzero. To choose the other digits,
start from F(1) diag(1,−1) F(1) and attach new digits to either
end. A digit close to −b/(ta) on the right or −c/(ta) on the left
keeps the next leading entry small and the congruence on the factors
cheap. This is a search rule, not a completeness argument.

## Arbitrary collisions

The rest of the proof fixes t = 10/11. Put θ = t², β = 1−θ. We
repeat the end comparison from §7 of Jandhyala. Cancel common
prefixes and suffixes. Neither remaining word can be empty: each
generator strictly increases the sum of entries. A pure power has a
zero entry, a mixed word none. Thus both are mixed, one starts with
A, the other with B and the last letters also differ. The run counts
have the same parity. If the initial powers are x,y, the slope
(top divided by bottom) of the first column is both > tx and ≤ 1/(ty).
Thus θxy < 1 and x = y = 1. Transposing gives final powers 1 as well.

Write the two run lists without the initial and final 1 as X and Y,
using the same symbols for their products of F's. A full list
starting with A spells its F-product times J for odd length and
its F-product for even length. Starting with B conjugates by J.
Cancel the parity factor. The equation becomes

    X = C Y Cᵀ,       C = F(1)⁻¹ J F(1) = [[t,1],[β,−t]],       C² = I.

A two-run side is AB or BA, impossible since AB has bottom right
entry 1 and any word starting with B and ending with A has a larger
one. If a side has three runs, take X = F(a). Write Y = F(c)F(d)F(r)
with d = r = 0 allowed for three runs since F(0)² = I. Comparing
the right column of Y = C X Cᵀ gives

    d = β(βa−2),       cd = βa−2.

Hence c = 1/β or a = 2/β, both impossible for β = 21/121.

## The two ends

For four, five or six runs on each side, let the second runs be
a,c and the penultimate runs w,r, respectively. The **ordered**
pairs at the two cuts are (a,c) and (r,w), in opposite word order.

All four digits are at least 5. Indeed Cᵀ fixes (1+t,1)ᵀ, with
eigenvalue 1. Both X and Y take this column to strictly positive
columns. Since C interchanges those columns, both slopes exceed
t/β. For X the slope divided by t is strictly between a and
a + 1/(θb), where b is the following digit. As 1/β = 121/21,
a ≥ 5 and a = 5 forces b = 1. Transpose and exchange words to
get every end. In particular a four-run side cannot have 5, since
its other interior digit is at least 5.

Put

    Aₓ = βx−1,       v(a,c) = 1+θ(a+c−βac),
    R(a,c) = F(a)⁻¹ C F(c) = [[t A_c,β],[v(a,c),−t A_a]].

Write v = v(a,c), V = v(r,w). Both are positive. For if a ≥ 6,
the bottom row of R(a,c) takes a positive column to a positive
entry (remove F(a), F(c) in the column comparison), and A_a > 0.
For a = 5 the formula gives v > 0 directly.

In the six-run case the lists are

    (1,a,b,z,w,1),       (1,c,d,e,r,1).

For four runs on either side set its missing middle pair to 0,0.
The change of frame between the first three runs is

    D(a,c;b,d) = F(b)⁻¹ R(a,c) F(d)
               = [[t K, v],[*,−t L]],       K = v d−A_a,   L = v b−A_c.

The equality of words gives **D(a,c;b,d) = D(r,w;e,z)ᵀ**: split
each full F-product into its first half times the transpose of
its reversed second half and move the two prefixes to the left.
Since det D = −1,

    K = V z−A_r,     L = V e−A_w,     v V + θ K L = 1.              (E)

For five runs on both sides write b,d for the middle digits.
Now D(a,c;b,d) = R(r,w)ᵀ, hence

    v = V,            K = A_w,         L = A_r.                     (O)

These identities do not require the two lists to be reversals.

## Why the second digits are bounded

Scale v,V,K,L,Aₓ by Q² where Q = 121. With P = 100, B₀ = Q−P,

    H(a,c) = Q² + P(Q(a+c)−B₀ ac),    T(x) = Q(B₀ x−Q),
    h = H(a,c),    H = H(r,w),        k = h d−T(a),   ℓ = h b−T(c).

If a ≥ 175 then c = 5: already H(175,6) < 0 and the polynomial
decreases in either variable on that quadrant. Hence d = 1. Suppose
a ≥ 600. We have

    h = 75141 + 1600a,                 k = 89782 − 941a.

This k is below T(5), ruling out (O). In (E) it equals H z−T(r),
so k ≥ −T(r) and r ≥ 175. Therefore w = 5, z = 1 and equality
of the two expressions for k forces r = a. In particular H = h.

The remaining equation is f(b) = 0 with

    f(j) = Q(h²−Q⁴) + P k (h j−T(5)).

This is decreasing and f(2) > 0 > f(3). For example, expanding
f(2) and −f(3) in a−600 gives strictly positive coefficients.
There is no integer b. Exchanging words and reversing lists proves
the bound **5 to 599** for all four end digits. The
[Lean bound](../MatrixMortality/ShearCut.lean) uses no cap on the
middle runs, even in the two zero-padded cases.

## Finite check

Run `uv run --script tools/certify_shear_wall.py`. The
[checker](../tools/certify_shear_wall.py) is integer-only.
It lists the 1,656 ordered end pairs with h > 0 in this box.

* For (O) group by h = H. The remaining two equations determine
  d = (T(a)+T(w))/h and b = (T(c)+T(r))/h. Test integrality and
  positivity.
* For (E) interchange words if necessary so |k| ≤ |ℓ|. Since
  P k ℓ = Q(Q⁴−hH), one has P k² ≤ Q(Q⁴+h max H). This bounds
  d ≥ 0 by h d = k+T(a). Keep d = 1 when c = 5. There are 7,311
  such prefixes; none has k = 0. Group by k. The same groups apply
  at the other end since the bound is symmetric before replacing
  the other gap by the maximum. For each ordered pair in a group,
  recover ℓ by exact division. Then b = (ℓ+T(c))/h and
  e = (ℓ+T(w))/H must be nonnegative integers. Require b = 0
  exactly when z = 0 and d = 0 exactly when e = 0.

Neither list contains a solution. The reduction to the cuts and
the exhaustion together are a computer-assisted proof. Lean checks
the four positive certificates, the frame identities, the cut
equations and the large-digit exclusion. The finite check is external.
The [bounded-power theorem](parabolic-flats.md) gives a slower
termination argument for any prescribed run bound.
