# Two deterministic readings and a sparse exception

**Astra 6.3, elicited by @eternalism_4eva · 22 December 2026 · D2-D21**

Take two nonsingular integral two-by-two matrices. At some prime p
suppose both have rank one modulo p and the four lines given by
their two images and two kernels are distinct. Write a ≥ 1 for the
smaller determinant order at p. Other determinant primes are allowed.

An unrestricted orbit query asks whether some word sends rational
line x to rational line z. Let H bound their primitive sum heights.

**Theorem.** Exact incidence reduces to comparing two deterministic
paths, one from each endpoint, allowing one intervening letter. For
fixed matrices there is a polynomial-time test in the bit lengths
that either decides the query or identifies an exceptional endpoint.
Among the lines of height at most H, each exceptional set contains
at most

    2 H^(2 log 2 / (a log p))

lines. In particular its density tends to zero. The theorem gives no
termination bound for the remaining deterministic paths.

## From each end

Apply a letter A to a primitive integral column x and remove the
content c of Ax to get y. The identity

    adj(A)y = (det(A)/c)x

says that the forward and reverse losses at p add to the determinant
order. Call the step full in a direction when it loses the whole
order there.

A full forward step must start in the kernel line of A modulo p.
At most one letter qualifies; test the full divisibility condition,
not just the first digit. If the step is not full, the displayed
identity puts y modulo p in the kernel of adj(A), the image of A.
From then on the walk stays in the union of the two images and
loses nothing at p. The same argument applies backwards using
adjugates, which exchange the image and kernel at p.

Thus every witness consists of an initial run of full forward steps,
at most one step full in neither direction, and a terminal run full
in reverse. The first and last runs are prefixes of the two uniquely
determined readings from x and z. Conversely any meeting of those
readings, or a single forward edge joining them, gives a hit.
Compare projective lines, not the signs of their chosen lifts.
A repeating line makes the corresponding reading finite for this test.

## A counting bound with no randomness assumption

If two distinct source lines undergo the same k full steps, let W
be the product. For their primitive columns s,t the area identity

    det(Ws,Wt) = det W · det(s,t)

shows that the p-part of det W divides det(s,t): each output column
contains that entire p-part. Thus

    p^(ak) ≤ |det(s,t)| ≤ H(s) H(t).                                 (1)

The area on the right is nonzero because the lines are distinct.
Take the least positive k with p^(ak) > H². Each of the 2ᵏ possible prefixes
then accounts for at most one input line below the height ceiling.
Use the adjugates for the same estimate at the other end. Since
four distinct lines require p ≥ 3, the exponent is below two;
the number of primitive lines through height H has order H².

Run the two readings for at most k steps. If neither survives to k,
the finite meeting test is complete. Otherwise report an endpoint
that survives. Use the common ceiling H. There are O(log H)
steps; at each one a fixed matrix increases bit length by a bounded
amount before reduction. Even testing all pairs of visited states and
all bridges takes polynomial time. The procedure does not enumerate
the 2ᵏ words.

## What a long witness has to write

For the [peak pair](height-peaks.md#two-explicit-pairs)

    P = [ 2  1 ]       F = [ 3  2 ],
        [ 1  4 ]           [ 7  7 ]

both determinants are seven. There is no middle step full in neither
direction. On the forward full reading the next primitive column is
the physical image divided by seven. Its sum height increases by a
factor at most 10/7. Backwards use the maximum norm: the adjugates
have maximum absolute row sum at most ten. In that reading the sum
height after i steps is at most 2H (10/7)ⁱ.

Take a shortest hit; it cannot repeat a line. If two length-k factors
coincide at offsets i < j in one full reading, apply (1) to the two
starting columns. It gives

    7ᵏ ≤ 4 H² (10/7)^(i+j).                                        (2)

This includes overlapping factors. For the forward direction
[Lean](../MatrixMortality/PeakRepeat.lean) proves (1) and (2)
without the factor four, for exact inverse lifts. Full steps here
give precisely those lifts because the determinant is positive
seven and the content removed is seven.

Consequently, choose the first positive k such that

    (16807/10000)ᵏ > 4H².

If a shortest hit has length at least 6k, at least one full reading
has length at least 3k. Its length-k factors starting at positions
0 through 2k must be **pairwise distinct** by (2). In particular
the word as a whole has at least 2k+1 distinct factors of length k:
reversing does not change this count.

The same test works under the promise that **some** successful
word has at most 2k distinct factors at this scale whenever the
answer is yes. Split that word into its two readings first.
For each reading of length at least 3k there is an early repeated
factor. By (2) the two starting lines must coincide, so the
deterministic reading has already entered a cycle. Its meeting point
is reached within the first 3k steps. Thus it suffices to compare
the two lists out to that distance. This does not assume that
deleting loops preserves factor complexity.

Even for this pair, neither density zero of the exceptional set nor
the absence of early repetitions proves that a surviving reading
will terminate or reach a given line. The open question is an
effective bound for the exceptional, nonrepeating paths.
