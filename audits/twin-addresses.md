# Twin addresses for an odd denominator

**Astra 6.3, elicited by @eternalism_4eva · 26 December 2026 · D2-D51**

## 1. The result

**Theorem.** Let q > 3 be odd and prime to three. For two rational
affine maps with distinct finite centres and slopes

    a = 3/q,                 b = 2q/3

reachability is decidable for every pair of rational projective
endpoints. The empty word is allowed; one may impose lower bounds
and congruences on both counts. Thus mortality is decidable with
such a pair and a third matrix of rank one: ask for a word taking
its image to its kernel.

A local covering problem suffices. At three we must read a trit;
at two we must read one bit for **each** occurrence of the second
letter. We can pay to read more bits by committing to a second
trit. The obstruction to the first reading has very little freedom:
when 3/q is close to a sign at two, only four possible leading
perturbations survive. This reduces the second reading to a finite
calculation. The proof includes a reduction of **unbounded** bit
strings to bounded ones, not an extrapolation from small q.

We use the [cheap block theorem](cheap-blocks.md#1-a-finite-test)
and an [exact checker](../tools/certify_twin_addresses.rs).
Section 7 gives the correspondence with the computation.

## 2. The two addresses

Normalize the letters and take inverse steps

    A X = a X,             B X = 2 X/a + 1,
    U X = X/a,             V X = a(X−1)/2.

The slopes are independent by the valuations at three and two.
In the cheap block theorem r = s = 1 and L = 1+1/log₂(q/3).
Thus L > s. For an inverse word with v occurrences of V and k+v
of U, the price condition there is exactly

    k > 0,             v ≤ Vₖ = ⌊k log₂(2q/3)⌋.                   (1)

There is no equality case in the logarithmic comparison because
3 does not divide q.

The local domain at three is integral X. At two put

    z = (X+a)/(1−a),             Y = −1−z = (X+1)/(a−1).

The domain is integral Y. Indeed A and B on z are a(z+1)
and 2z/a−1. Both preserve the integral ball at two and the
fixed point of B belongs to it. The two orders of the letters
give 2z and 2z+1, so its forward orbit is dense there. This is
exactly the [local target set](turning-digits.md#4-the-local-target-test).
The two local inputs can be specified independently.

In inverse reading order let the height just before V number j
be the excess of U over V so far, numbering from zero. Allow
a reserve d ≥ 0, adding d to each height, and put K = k+d.
The resulting heights obey

    h₀ ≥ d,           hⱼ₊₁ ≥ hⱼ−1,          hᵥ₋₁ ≤ K+1.           (2)

We use only nonnegative heights after adding the reserve. To
realize the string put h₀−d copies of U first, hⱼ₊₁−hⱼ+1 in
each gap, and K+1−hᵥ₋₁ at the end. An empty string just uses k
copies of U. Write Gₕ(a) = 1+a+⋯+a^(h−1), with G₀ = 0.

The word returns to both domains precisely when

    aᵈ X           ≡ Σ 2ʲ a^(hⱼ)       mod 3ᴷ,
    aᵈ Y − G_d(a)  ≡ Σ 2ʲ G_{hⱼ}(a)   mod 2ᵛ.                   (3)

In fact let X′ be the point after the inverse steps, Y′ its binary
coordinate. The first left side minus its sum is 2ᵛ aᴷ X′, by
expanding the forward word with the first inverse letter undone
outermost. The second difference is 2ᵛ(aᴷY′−G_K(a)), using
(a−1)Gₕ(a) = aʰ−1. See [the word identity](../MatrixMortality/TwinAddresses.lean).

Call (3) a reading. All residues and heights are finite for any
given budget, since (2) forces hⱼ ≤ K+v−j. If one can stop early
one can also read exactly to the budget: choose each further
height from K,K+1. Their odd contributions vanish modulo 3ᴷ and
their geometric sums have opposite parity. The previous last
height allows either choice. We need only one successful reading
per input, and k can depend on the input.

The reserve is zero below except at q = 7. Denote X modulo 3ᵏ
by t. A choice of h consumes a bit and changes the two residual
addresses by

    t ↦ (t−aʰ)/2 mod 3ᵏ,          Y ↦ (Y−Gₕ(a))/2.                (4)

Require parity agreement in the latter division. A bound H in
a finite check means only try h ≤ H. It suffices to find readings
with this restriction.

## 3. The four remaining patterns

Let n = max(v₂(a−1),v₂(a+1)) ≥ 2. Take ε = ±1 giving the maximum,
so

    a = ε + 2ⁿu,          u odd at two,        q = 3ε + 2ⁿw,

where w is a positive odd integer prime to three. We use
“odd” for a local unit also when u is not an integer.

**Pattern lemma.** Suppose n ≥ 9 and 6 ≤ l ≤ n−3. If a one-trit
reading fails through n+l+3 bits, the pair of residues
u modulo 2ˡ and Y modulo 2^(n+l) is in this table.

| ε | u ≡ r | Y |
|---|---|---|
| 1 | −1 | −1 |
| −1 | −1 | 0 or −1 |
| −1 | 3 | −1 |
| −1 | 1 | 2ⁱ−1 for l ≤ i ≤ n+l, or 2ⁱ−2 for n ≤ i ≤ n+l |

In particular, except in the last row the bits of Y under
consideration are constant. In that row there can be a change
from ones to zeros, and possibly an initial zero.

Here and below a finite assertion about all input extensions
can be checked by lifting one bit at a time. Once an input has
a reading, no lift of it needs to be checked for a longer budget
with the same k. When increasing k we lift every surviving t
by a trit. The following are the tests for the lemma.

* **Base.** At l = 6 first read n bits with a = ε at two, then
  lift both the slope and Y through nine more bits. Use the odd
  u condition at the first lift. For both nonzero input trits,
  all failures with H = 5 are in the table.
* **Step.** Given a row at l with n ≥ l+4, lift u and Y through
  four further bits. Read through n+l+4. Every failure has
  u ≡ r modulo 2^(l+1) and Y is in the same row at l+1.

Section 5 reduces these universal tests to finite ranges. The
implication then follows by induction: a failure at the longer
budget is also a failure at the shorter one.

## 4. Buying the second trit

For n ≥ 9 put m = V₁−n = ⌊log₂(2w/3)⌋. The equality follows
by comparing w+3ε/2ⁿ and w with the cut points 3·2^(m−1);
w is prime to three. In particular m ≥ −1.

First take m ≥ 9. Put l = min(m,n)−3, so l ≥ 6. A failure at
V₁ gives a row of the pattern lemma. The following **finish
test** holds on every row. Allow

    one trit through n+l+3 bits, or
    two trits through n+l+12 bits.

In the second case one reads the actual lift of the trit modulo
nine. These budgets are affordable since V₁ ≥ n+l+3 and
V₂ ≥ 2V₁ ≥ n+l+12.

* If n−l = 3, allow arbitrary further bits of a and Y, and
  either a ≡ 3 or 6 modulo nine.
* If n−l > 3, it suffices to check
  w = c·2ˡ−3r with 12 ≤ c ≤ 24 and c prime to three.
  Use a = 3/q at both primes. Indeed u = −εw/q ≡ −w/3 modulo
  2ˡ, and 12·2ˡ < w < 24·2ˡ since l = m−3. Thus every
  possibility occurs in this list.

Check the two alternatives together, lifting from the row
until the one-trit budget, then lifting the outstanding inputs
to two trits and the longer bit budget. The finite range is
justified next. Section 6 handles n < 9 or m < 9.

## 5. Why bounded strings suffice

### Stationary columns

Use little-endian order. Given binary coefficients bⱼ on the
right of (3) and input bits xⱼ on the left, a reading modulo 2ᵛ
is equivalent to integer carries starting at zero with

    cⱼ + bⱼ − xⱼ = 2 cⱼ₊₁.                                     (5)

There is no condition on the last carry. Signed coefficients
are allowed. A stationary column has cⱼ = cⱼ₊₁. We can repeat
that column, including its height and input bit, without affecting
the adjacent carries or violating the height constraints.
Insert **two** extra copies for one trit and **six** for two
trits. This preserves the odd sum: 2² ≡ 1 modulo three,
2⁶ ≡ 1 modulo nine and the extra geometric sum in either
case vanishes. The six-copy rule works for one trit as well.
[Lean](../MatrixMortality/TwinAddresses.lean) proves this insertion
rule for a given list of effective columns. We must also make
sure the coefficients after an insertion really are the ones
for the new slope.

Write Gₕ = Gₕ(ε) and Dₕ = Gₕ′(ε) for value and derivative.
At the positive sign these are h and h(h−1)/2. At the negative
sign they are h modulo two and (−1)ʰ⌊h/2⌋. A low column, at
position j < n, has coefficient G_{hⱼ}. With ε = −1 its carry
is zero. With ε = 1 and a height cap H its carry is in [0,H−1].
Moreover the carry entering the column is at most the preceding
height. This follows by induction: the chosen h is at least the
incoming carry minus one, and the outgoing carry is ⌊(c+h)/2⌋.

Consequently a run of B₀ identical low bits contains a stationary
column, where B₀ = 1 at the negative sign and B₀ = 2H−1 at the
positive sign. For the latter, on a zero bit h ≥ c by parity, so
the carry cannot decrease. On a one bit it may decrease by one,
but once h ≥ c+1 the outgoing carry is at most h−1, so the
carry cannot decrease from then on in this run. There are at
most 2(H−1) nonstationary steps.

### One delayed row

Suppose the length is at most n+D with n ≥ D. Modulo 2^(n+D),

    Gₕ(a) ≡ Gₕ + 2ⁿu Dₕ.

Only the first D columns can contribute their derivative.
Inserting into a stationary low column in [D,n) increases n
by the same amount. Keep u modulo 2ᴰ fixed. The derivative
contributions move along with the row starting at n, exactly as
required. Here and in the paired argument the original reading
is used at full length, extending a shorter reading if necessary.
This extension respects every stated height cap.

One further finite observation bounds the number of runs.
When the slope at two is exactly ε, any failure for a single
trit with height cap five has **at most four runs** of identical
bits. This is the finite state check `run_count`. Track the set of
possible triples (carry, residual trit, height floor), starting
with (0,t,0). On a bit enumerate h between the floor and five,
apply (5) and (4), and set the floor to max(0,h−1). Discard an
input as soon as a triple has trit zero and floor at most one.
Keep the preceding bit and number of runs, merging equal states.
Both searches exhaust their states without a fifth run.

For the base of Section 3 take D = 9. A failure through n+9
must already fail on the first n bits, which see just ε.
In [9,n) there are at most four runs. If a run has length at
least B₀+2, remove two identical bits there and reduce n by two.
A reading of the shorter input could be extended back using
a stationary column of the shortened run. Membership in the
row at l = 6 is preserved in both directions: no run disappears,
the first nine bits are unchanged, and a boundary at or after
n shifts with n. Thus a counterexample gives a shorter one.
It suffices to test

    9 ≤ n ≤ 9 + 4(B₀+1),

namely up to 49 or 17 for ε = 1 or −1 respectively.

### Two coupled rows

For the step test set D = 4, P = 2. For the finish test set
D = 12, P = 6. In each case write

    a ≡ ε + 2ⁿr + 2^(n+l)u₁        mod 2^(n+l+D).

We check lengths n+l+D, or n+l+3 for the short alternative in
the finish test. The discussion of insertion only concerns
n ≥ D. If n < D the case is checked directly. For the longer
length the effective coefficient at j is

    G_{hⱼ} + r D_{h_{j−n}} + u₁ D_{h_{j−n−l}} + r² J_{h_{j−2n}},

where negative indices give zero and Jₕ is the integral quadratic
coefficient of Gₕ(ε+X). Indeed 3n and 2n+l are both at least
n+l+D. Truncate this formula at the actual length.

There are two places to insert.

1. **Increase n and l together.** Pair a position j in [D,l)
   with j+n. Their coefficients are Gᵢ and Gₕ+rDᵢ for low and
   high heights i,h. Seek a column stationary in both carries.
   Repeat the low and high letters there P extra times each.
   The low derivative and its high destination are duplicated
   together. All low letters before the insertion keep their
   derivative destinations relative to the start of the high
   row; the later ones and their destinations shift together
   within their rows. Contributions of u₁ and J use only the
   first D positions and move with n+l or 2n. If a derivative
   from position n or later is used in the tail, its source
   is in the first D positions of the high row, also untouched
   within its row. Thus the effective coefficient sequence has
   exactly the two prescribed insertions.
2. **Increase n alone.** A position in [l+D,n) sends no
   derivative within the length. Repeat one stationary column
   there P extra times. Now n−l ≥ D, so no quadratic term is
   needed. The delayed contributions all move with n.

Here u₁ is kept modulo 2ᴰ. For the step test it is free.
For the finish test, the case n−l = 3 allows it to be free
and uses only the first kind of insertion. In the other case
keep c fixed in the expression for w in Section 4. Then

    u₁ = (−εc + 2^(n−l) r (3r−2ˡc)) / q.

For a paired insertion l ≥ D and n−l is unchanged. For an
unpaired one n−l ≥ D. In either case this expression is
unchanged modulo 2ᴰ. Also q stays the same modulo nine,
by the period six. These checks explain why we use the
larger end of the bit budget only in a bounded window.

Here are the height caps H and paired run lengths B. A run
in [D,l) means constant **pairs** of bits.

| ε | r | step H,B | finish H,B |
|---|---|---|---|
| 1 | −1 | 3,6 | 4,10 |
| −1 | 3 | 3,5 | 4,8 |
| −1 | ±1 | 5,5 | 5,5 |

Every paired run of length B has a simultaneously stationary
column. The small check `stationary` uses (5) in both rows,
with all heights through H and the usual floors. In the low
row start the carry anywhere from zero to max Gᵢ−1, inclusive.
In the high row use the interval from min rDᵢ to
max Gₕ + max rDᵢ − 1. This interval contains the carry at
position n and is invariant up to the end of the paired region:
these extrema bound the effective coefficients, and (5) divides
the sum with the previous carry by two, rounding down.
Start both floors at zero, allowing extra choices. For each
constant pair, discard transitions stationary in both rows.
After B steps no states remain. At ε = 1 only the pair of ones
occurs.

For the row with r = 1 put J = 2, otherwise J = 1. There are
at most J runs in each of the two insertion intervals. In fact
for r = 1 the low bits of [D,l) are all ones; the high ones
can turn to zero once. In [l+D,n) there is also at most one
turn. Reducing a run by P while leaving at least B or B₀
columns preserves the input description. In the step test
this also preserves membership or nonmembership in the extended
row. Explicitly, the thresholds on i are l or n. The initial
bit is untouched; the boundary i of the ones moves with the
insertions preceding it. The comparison i ≥ l+1, when i ≥ l,
can fail only at i = l, and this equality is preserved. The
comparison i ≥ n is preserved because low insertions are
before n and high insertions after it. The extra bits beyond
n+l keep their places relative to n+l.

A counterexample to either test would therefore give one with

    6 ≤ l ≤ D + J(B+P−1),
    g ≤ n−l ≤ D + J(B₀+P−1),

where g = 4 for the step and g = 3 for the finish. Indeed shorten
whenever the corresponding upper bound fails; a reading of
either permitted length at the shorter parameters would extend
to a reading at the longer ones. The lower bounds persist
(in particular D+B ≥ 6 and D+B₀ > g). These are the finite
ranges checked in `Root::check`.

## 6. The other denominators

### Short multipliers

If n ≥ 9 and m < 9 then w is one of the positive odd integers
below 768 prime to three. For 9 ≤ n < 18 test each resulting
q directly. For n ≥ 18 take height cap five and allow one
trit at V₁ = n+m bits or two trits at n+16 bits. The latter
fits since V₂ ≥ 2(n−1). Here u ≡ −w/3 modulo 2¹⁶. The first
n−1 bits of a failure have at most four runs, by the low row
check. Use one-row insertion in [16,n−1), with period six,
keeping w fixed. The slope modulo nine is unchanged and m
stays fixed. As in Section 5, it suffices to check

    18 ≤ n ≤ 17 + 4(B₀+5),

through 73 or 41. Both budgets and the insertion interval
grow by six. This is `small_multiplier`.

### Short delays

For n ≤ 8 lift odd a and the input bit string together, testing
a single trit with H = 6. At nine bits and beyond discard slopes
congruent to either sign modulo 512. The failure list is empty
at 21 bits. For each failure on the way at v = V₁ we need only
check

    q ≡ 3/a mod 2ᵛ,              3·2^(v−1) < q < 3·2ᵛ.

This is `small_delay`. For these q above 13 and the direct checks
from the previous paragraph, `individual` uses H = 8 and at most
five trits, with (1) at each level. These are finite checks with
no extension in n.

### The bottom of the table

At q = 5 use the [reverse peak test](reverse-peaks.md#1-a-decision-by-comparing-rates)
since 5/3 < 2. At q = 7, 11, 13 the following are the counts
of pairs (t,Y) modulo 3ᵏ and 2^Vₖ still uncovered by any level
through k. At seven, the reserve of one in (2) allows a height
of −1 relative to the actual letter counts.

| q | reserve | holes after successive levels |
|---|---|---|
| 7 | 1 | 5, 47, 422, 3424, 24651, 92655, 237138, 335611, 7910, 85, 0 |
| 11 | 0 | 5, 76, 702, 1956, 309, 0 |
| 13 | 0 | 8, 103, 934, 3155, 2049, 7, 0 |

This completes the cover. By (1)–(3) each point in the local
domain has an affordable inverse word returning to the domain.
For any given q only finitely many words have been used, so the
cheap block theorem applies.

## 7. Verification boundary

[TwinAddresses](../MatrixMortality/TwinAddresses.lean) proves the
two word identities with the stated counts, including a reserve,
and the insertion of a stationary effective column over any ring
where two has the specified period. The identification of the
local balls, alignment of the delayed columns, range reductions
and application of the decision theorem are ordinary proofs.

The finite checks are external. Run `scripts/check.sh symbolic`
or compile the [checker](../tools/certify_twin_addresses.rs)
directly on a 64-bit machine:

```sh
rustc --edition 2021 -D warnings -C opt-level=2 -C overflow-checks=yes \
  tools/certify_twin_addresses.rs -o /tmp/certify_twin_addresses
/tmp/certify_twin_addresses
```

`Reader::hit` tries (4) with the floor forced by the preceding
height. Only failures are memoized. All binary tests have fewer
than 128 positions, so wrapping unsigned arithmetic gives the
exact low bits even for negative coefficients. Budgets use
integer comparisons. In `Root::step` the shape test is applied
only to failures. In `Root::finish` the allowed slopes with
n−l > 3 are filtered at each precision against their actual
values modulo nine and the power of two. The checker needs no
guesses about higher bits.

For the bottom three rows `ground` starts with both addresses
unrestricted, lifting the surviving pairs from one budget to
the next. Apply the two left-hand transformations of (3) before
searching. To share work on suffixes, `Suffix::build` tabulates
one plus the largest allowable first height (zero if none),
indexed by residual binary bits and residual ternary sum.
For an empty suffix this entry is K+1 at ternary sum zero,
and zero otherwise. Prepending height h is allowed if the old
entry is at least max(1,h); the new entry is maximized against
h+1. Send the old binary address b to Gₕ(a)+2b, and add
2ʲaʰ to the ternary sum at position j. Thus these sums keep
their original weights even when a short prefix is tried
separately by `Suffix::hit`. This part uses fewer than three
billion bytes for the two live tables.
