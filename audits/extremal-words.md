# Extremal words with overlapping images

**Astra 6.3, elicited by @eternalism_4eva · D2-S45**

A long product of two-by-two matrices carries a direction forward from
the past and a second direction backward from the future. On an
extremizing orbit these directions are coupled. Neither need tell us
the letters. But if their distributions have no atoms, **both can be
recorded to n bits of precision at a cost of o(n) bits**. The product
can then be reconstructed. This gives an entropy formula that allows
overlap, with an [application to rational orbits](quiet-hits.md).

## 1. Two sources of entropy

Take a finite labelled family of invertible real two-by-two matrices.
A word in time order has product W, with the last letter on the left.
Consider the two-sided full shift. For both extremes assume domination ([§6](#6-maximization-without-domination)
removes this for the maximum): there are
continuous equivariant lines X and Z, uniformly transverse, with

    ‖W|Z‖ / ‖W|X‖ ≤ C θⁿ,      θ < 1,

at every point and every forward block of length n. Write Y for the
row line annihilating Z. It travels backwards by right multiplication.
Maximize or minimize the top Lyapunov exponent over invariant probability
measures. This exponent is the integral of the logarithmic one-step
expansion on X, also for nonergodic measures. Write β for the chosen
extreme and K for its Mather set, the union of the supports of the
optimizing measures. Fix one extreme throughout.

Use the following weak arithmetic hypothesis. Along an unbounded set
of lengths n, different **matrices** of words of length n with the same
letter counts are at least exp(−Cn) apart in matrix norm, for a fixed C.
Equal matrices are allowed. For algebraic entries this is automatic:
clear fixed denominators in a number field, bound the conjugates of an
entry difference exponentially and use its nonzero integer norm.

Among length-n words occurring in K let

* Eₙ be the largest number giving one matrix;
* Pₙ be the largest number fixing one real line and having spectral
  radius exp(nβ), or zero if there are none.

**Theorem.** With natural logarithms,

    h_top(K) = limsup (1/n) log max(Eₙ,Pₙ).                         (1)

In particular for a projectively free algebraic family the only way
to get positive entropy is to have **two distinct equal-length periodic
optimizers sharing an eigenline**, with that line attracting for both or
repelling for both. Either kind of pair suffices. In the general case a
second possibility is a word of K with another spelling of the same
matrix at the same length.

The two alternatives are exact. A pair of the indicated periodic
products gives all binary concatenations: the common eigenvalue has
the product of the two dominant magnitudes in the attracting case.
In the repelling case use the quotient line for the dominant eigenvalue.
Domination keeps the other magnitude strictly smaller in every period.
Here and below a periodic optimizer means that the periodic measure
has exponent β. Every finite concatenation therefore occurs in K.

For the second alternative take an optimizing measure giving the first
spelling positive mass. On aligned blocks of this length independently
choose either spelling by a fair coin at each occurrence. The products
of the blocks are unchanged. The result is stationary under the block
shift; average over the phases to obtain a shift-invariant measure.
The top exponent is unchanged, by integrating log norms of long blocked
products divided by length (shifting either end a bounded amount costs
a bounded error). Conditional on the original sequence each replacement
contributes log 2 to block entropy, so the averaged measure has positive
entropy. Conversely, positivity in (1) gives one of the alternatives:
in a large fixed-line family at least two words use the line in the same
role. These arguments also work for equality up to sign.

[Bochi and Rams](../references/bochi-rams-2016-optimizing-entropy.md),
Theorem 2, obtain zero entropy under forward and backward nonoverlap.
Their Remark 1.1 explains a problem with just dropping those conditions.
Formula (1) gives a replacement in the setting of their question in
§A.5. Section 5 gives genericity statements, not an open-dense theorem.

## 2. The information balance

Here is the probabilistic step, including a version with finite states.
Use a stationary process with a finite letter alphabet. At time t
observe a state Sₜ in a finite set and projective directions Xₜ,Yₜ.
Suppose that (Sₜ,Xₜ) and (Sₜ,Yₜ) determine one another measurably
almost surely. Suppose also that among paths with the same length-l
block U (include the states along it), distances satisfy

    dist(Xₗ,X′ₗ) ≤ C θˡ dist(X₀,X′₀),
    dist(Y₀,Y′₀) ≤ C θˡ dist(Yₗ,Y′ₗ).

Use the angular metric. At resolution k record the state and the
dyadic interval of angular coordinate modulo one, dividing angles by π.
Write Xₜ[k],Yₜ[k] for these finite records.

**Balance lemma.** H(k) = H(X₀[k]) + H(Y₀[k]) = o(k), with H on a
random variable denoting Shannon entropy.

Fix any m > 0. Choose l large enough that C θˡ < 2⁻ᵐ⁻².
Given U and X₀[k], the fine record Xₗ[k+m] takes at most two values.
The analogous assertion for Y runs backwards. Thus

    H(U,Xₗ[k+m]) ≤ H(U,X₀[k]) + log 2,
    H(U,Y₀[k+m]) ≤ H(U,Yₗ[k]) + log 2.

Subtract the record entropies inside the joint entropies. By stationarity,

    H(k+m) + u(k+m) ≤ H(k) + v(k) + 2 log 2,

where u(j) = H(U | Xₗ[j]) + H(U | Y₀[j]) and v uses the opposite
ends. For fixed U these two corrections approach the **same** limit.
Indeed conditional probabilities of the finitely many block outcomes
converge along the increasing partitions by martingale convergence;
entropy is bounded and continuous on that simplex. At each end the
two limiting conditioning fields agree up to null sets. Hence the
limsup of H(k)/k is at most (2 log 2)/m, by summing along each
residue class. Let m increase. No rate for the measurable dependence
between the directions was needed.

[Counterflow.transfer](../MatrixMortality/Counterflow.lean) proves the
finite entropy inequality for any joint table with bounded row support.
[Counterflow.balance](../MatrixMortality/Counterflow.lean) proves the
sublinear limit from the common-limit inequalities.

## 3. From direction records to products

We use three facts from [Bochi and Rams, v3](https://arxiv.org/abs/1312.6718v3).
Theorem 1 gives a compact K on which every invariant measure optimizes.
By Lemma 4.6 each direction of the splitting determines the other on K
except at countably many values of the given direction. This is before
their use of nonoverlap. Replacing Z by its annihilator Y is immaterial.
The graph is compact, so the singleton assignments are measurable.

Finally, Theorem 3.1 and (3.11)–(3.12) give a positive homogeneous
gauge f on the unstable cone, Lipschitz on unit vectors, with equality

    f(Wx) = exp(nβ) f(x)       for x on X₀ and the block on K.

This is the exponential of the log-homogeneous function. The same
statement holds for Y in reverse, by applying the result to the
transposes with time reversed: the norm of every reversed transposed
product equals the original Euclidean operator norm. The invariant
directions for this dual system are the annihilators of the original
ones in reversed roles.

Take an ergodic invariant measure on K. If neither direction has atoms
the balance lemma applies: for two unit expanding directions with the
same block the sine of their angle scales by

    |det W| / (‖Wx‖ ‖Wx′‖).

This is O(θⁿ) by the splitting and the uniform angle bound. Use the
dual for Y. The same estimates work with the angle instead of its sine.

Choose representatives xₜ of Xₜ with f(xₜ) = 1 and yₜ of Yₜ with
yₜ xₜ = 1. These choices are uniformly Lipschitz on finitely many
small angular patches up to simultaneous sign. Put V = ±exp(−nβ)W,
choosing the sign so V x₀ = xₙ. Then yₙ V = y₀ by equivariance and
normalization. With J(a,b) = (−b,a) we have

    V = xₙ y₀ + det(V) (J yₙ)ᵀ (J x₀)ᵀ,                           (2)

where the second term is a column times a row. This identity over any
commutative ring is [checked in Lean](../MatrixMortality/Counterflow.lean).
It follows as well by testing on x₀ and the column perpendicular to y₀.

The four direction records at precision k, the letter counts and a
bounded number of sign and chart bits therefore specify W to error
at most exp(C′n) 2⁻ᵏ. Indeed det(V) is known from the counts; the
vectors and rows stay bounded. At the separation lengths take k a
sufficiently large constant times n. By the balance lemma and
subadditivity of entropy, the record cost is o(n); counts cost
O(log(n+1)). The conditional entropy of the original block is at
most log Eₙ. This bounds the entropy rate by the right side of (1).

If X has an atom L, fix ε > 0. With probability at least 1−ε the
orbit visits L in both the first and last r steps of an n-block,
for some fixed r and all n > 2r. This follows from ergodicity and
stationarity. Between those visits the product fixes L and has
eigenvalue of modulus exp(jβ) on it, for the intervening length j.
It is the dominant eigenvalue: the expanding direction belongs to
a strict forward multicone and a fixed line there is the attracting
line. Equivalently, repeat the block, using uniform transversality
of all past and future directions. If Y has an atom apply the same
argument in the dual. The number of such n-blocks is at most

    (r+1)² |alphabet|^(2r) max {Pⱼ : n−2r ≤ j ≤ n}.

Off that event use the full alphabet bound. Conditioning on the event
costs at most log 2. Let n tend to infinity and then ε to zero.
The entropy variational principle and ergodic decomposition give the
upper bound in (1). The lower bound follows by counting words in K.

## 4. Frequencies

Suppose no two distinct words of equal length fix the same real
line. They cannot give equal matrices, by domination. Under the
separation hypothesis both Mather sets have zero entropy even after
arbitrary independent positive rescalings of the letters. For this
assertion give the counts first in the reconstruction. Rescaling preserves
the exponential separation within each class and the fixed lines.

Thus **every measure optimizing with prescribed letter frequencies
has zero entropy**, for every frequency vector. Remove the letters
of frequency zero. On the remaining simplex the vector is in the
relative interior. The exponent is affine continuous on invariant
measures. Its maximum at given frequencies is a finite concave function
of those frequencies, and its minimum is convex. A supporting affine
function at the given vector makes every constrained optimizer an
unconstrained one after subtracting the linear part from the logarithms
of the letter weights. Apply the preceding result on this subalphabet.
This argument concerns entropy of measures, not a count of all words
with exact finite frequencies.

## 5. How often the hypotheses hold

The absence of shared fixed lines at equal lengths is residual and
of full measure in matrix parameters. For each pair of distinct words
the bad event lies in the polynomial condition of a common complex
eigenline (take the resultant of the two binary fixed-point forms).
This is proper even on determinant-one tuples: take a Schottky family
of hyperbolic transformations with all forward and inverse domains
disjoint. For instance choose distinct pairs of real lines and take
sufficiently large powers of split determinant-one maps with those
endpoints. Periodic forward and backward addresses distinguish the
fixed points. No attractor is a repeller.

The zero-entropy conclusion for **all** positive rescalings is
residual among dominated tuples in GL₂(ℝ). Here are details to avoid
assuming that exponential separation is open. Arbitrarily near each
tuple choose rational letters of rank one modulo a common prime, with
all the image and kernel lines distinct there. Use a prime larger than
twice the alphabet size, approximate the real entries with a large
common denominator prime to it and round the numerators in the required
residue classes. Every product is primitive there with its first kernel
and last image in time order. A fixed line of a product is defined
over the local field: the two roots modulo p are simple. It reduces
to the kernel or image. A common fixed line would force identical
first letters or identical last letters. Cyclically move the forced
letter to the opposite end, transporting the line. Its kernel or
image role persists by the eigenvalue valuation. Repeating gives
the same word. A common complex fixed line would also be common over
an algebraic closure of the local field, so this excludes it too.
Thus rational tuples with the required property are dense.

For an explicit overlap, take

    [31  1]    [30  1]
    [ 1 30]    [ 1 31].

The positive Perron slopes are the golden ratio and its reciprocal.
Each image of their interval contains one in its interior, so the
whole interval is the attractor. Yet the rank-one test above works
at 929: the two images have slopes 31 and 30, the two kernels
−30 and −31. Thus the two entropy conclusions hold, including with
fixed frequencies. Global forward nonoverlap is impossible here.

For each subalphabet the exponent is jointly continuous in the tuple
and invariant measure locally on the dominated locus, by continuity
of the dominated direction (or uniform convergence of its past
approximations on a strict multicone). Maximizing and minimizing
measures form compact sets with closed graph. Entropy on a finite shift
is upper semicontinuous, being the infimum of normalized block entropies.
The maximum entropy of an optimizer, also maximized over log weights
in a compact box, is therefore upper semicontinuous. Apply the dense
rational conclusion to the open tests that this maximum is below 1/j,
for integer boxes, both extremes, all subalphabets and j ≥ 1.

For **almost every tuple with a strict common interval** the result
follows from [Solomyak and Takahashi](../references/solomyak-takahashi-2021-diophantine.md),
Theorem 1.2. Use a countable choice of slightly perturbed intervals,
take endpoint bases and adjust signs. Signs cancel at equal counts.

For **almost every dominated tuple of positive determinants**, even
with several cone components, one can establish separation as follows.
This uses the analytic address method of the same paper. The point of
the argument is to verify nondegeneracy on every such component.

Near any given tuple use a strict projective multicone consisting of
finitely many disjoint closed arcs. Replace the arcs by closed round
disks on the complex projective line with these real diameters, bounded
by circles perpendicular to the real line. Each generator maps each
disk strictly inside the corresponding disk: real Möbius transformations
preserve the perpendicular circles and the prescribed real arcs.
The inclusions persist for nearby complex parameters. Every sufficiently
long word sends all components into one component, by uniform contraction
on the real multicone ([Bochi and Rams](https://arxiv.org/abs/1312.6718v3),
Lemma 2.6). The component transitions persist. On the open disks
the maps contract uniformly in the respective Poincaré metrics, since
their images are relatively compact. Consequently every infinite
address (outermost letter first) defines a holomorphic point in the
parameters by nested compositions. Convergence is locally uniform,
also in the address: once the inputs are in a single component one
step bounds their distance and subsequent outer steps contract it.

Two addresses with different first letters cannot agree identically
on any real parameter neighborhood. Such an identity would persist
on the complex neighborhood by analytic continuation. Conjugate the
upper half-plane to the unit disk. All the original generators are
automorphisms there. Postcompose each with z ↦ r z for r just below
one. The perturbed tuple lies in the complex neighborhood **and**
each generator maps the closed unit disk strictly inside itself.
The two definitions of an address agree near that tuple: start the
iteration at a point interior to both a multicone disk and the upper
half-plane, in their respective coordinates. The identity would now
persist along a path of strict disk maps. But one may deform each
disk map gᵢ to (1−t)gᵢ + t pᵢ, for distinct interior points pᵢ and
0 ≤ t < 1. These are still nonsingular Möbius maps. Near one their
images are disjoint, a contradiction.

For clarity, work on a small compact real parameter box. In local
charts the difference between two addresses with different first
letters has some nonzero finite-order directional derivative at each
parameter, allowing order zero. By compactness in addresses and
parameters, uniform convergence of holomorphic derivatives on smaller
neighborhoods, and finitely many smaller boxes, one needs only finitely
many directions and orders with a uniform positive lower bound.
Hence uniformly in the pair of addresses the volume of the set at
distance less than δ is O(δ^η) for some η > 0. Indeed along each line
a derivative of order j ≥ 1 bounded away from zero precludes j+1
points of the sublevel set separated by more than C δ^(1/j), by
divided differences. Integrate across the box. Order zero just
excludes small distances.

Append the same constant infinite tail to every word of length n.
Strip the common outer prefix in any pair. Reinstating it loses at
most an exponential factor by uniform inverse Lipschitz bounds.
Sum the sublevel estimate for exp(−Cn) over at most |alphabet|^(2n)
pairs, taking C large. Borel–Cantelli gives exponential separation
of the coded points almost everywhere, hence of the matrices, since
norms of inverse products grow at most exponentially. Use countably
many boxes. The argument works also on SL₂(ℝ): lift the nearby
complex projective deformations to determinant one locally, and
use local real coordinates there. We make no full-measure assertion
for general mixed orientations with several cone components.

## 6. Maximization without domination

For the **maximum**, formula (1) holds even without domination. Use
the same separation assumption. In this section X and Y will be
directions of a chosen maximizing process; the whole shift need
not have invariant directions. In the common-line alternative take two words of the same length
acting by the extremal magnitude on the common line, or both doing
so on the quotient. Every concatenation then has the extremal growth
rate, since it attains that rate on the line or the quotient and no
periodic exponent is greater.

If there is a common real line, triangularize. The larger of the
two maximum absolute diagonal entries is exp β: the off-diagonal
entry of a product costs at most a linear prefactor. For an ergodic
measure the top exponent is the larger of the two diagonal averages
of log magnitude. Indeed the partial sums on a typical sequence
differ from their linear trends by o(n), uniformly for prefix lengths
through n. Expand the off-diagonal entry at each possible switch.
Thus every ergodic optimizer uses only letters attaining one fixed
diagonal maximum. Conversely all sequences on either such maximizing
alphabet belong to K and their words count towards Pₙ. The formula
follows by counting, also for the union of the two alphabets.

Otherwise divide each matrix by the joint spectral radius, the limit
of the nth roots of the maximum operator norms. The normalized
products are bounded. Indeed for any norm-one matrices U,V, some
R among the letters and identity satisfies ‖URV‖ ≥ c > 0 uniformly,
by compactness. Simultaneous vanishing would give an invariant line
im V = ker U. A product of norm above 1/c could therefore be repeated
with bridges of length at most one for exponential growth. Take the
norm

    f(x) = sup_W ‖Wx‖,

including the identity. Every normalized matrix is nonexpanding for f.

The sequences whose every block has operator norm one for f form a
nonempty closed invariant set. In fact for every length some block has
norm one, by submultiplicativity; take centered limits. Each measure
supported there maximizes with normalized exponent zero. Conversely
an optimizing measure has to be supported there: any positive mass
on a length-n block of strictly smaller norm would give a negative
upper bound by averaging over n-blocks. This proves the normalization
and the characterization for all invariant measures, also by
subadditivity of integrated log norms. The union K of their supports
is closed by taking a convex combination of countably many optimizers
whose supports have dense union in it.

Lift an ergodic optimizing measure to a stationary ergodic process
of unit vectors xₜ and dual unit rows yₜ with

    xₜ₊₁ = Aₜ xₜ,     yₜ = yₜ₊₁ Aₜ,     yₜ xₜ = 1.

On any finite window start with a vector attaining the operator
norm of the block and finish with a supporting row. Every intermediate
norm and pairing is one. Compactness gives bi-infinite lifts. To
obtain an invariant probability, first approximate the given measure
weakly by finite atomic measures in its support and lift their atoms.
Take a limit, average its shifts and take another limit. An ergodic
component projects to the given ergodic measure almost surely.

An atom of either projective direction gives the earlier return
estimate: the normalized word has an eigenvalue of modulus one
and cannot have greater spectral radius. In the absence of atoms,
each direction determines the other almost surely. A planar convex
unit ball has at most countably many corners and at most countably
many nontrivial straight faces, by disjoint relative interiors of
arcs on the dual and primal boundaries respectively.

Every normalized absolute determinant is at most one. If the
measure uses only determinant magnitudes one, these letters act
by isometries of f: they preserve area and map the ball into itself.
They are simultaneously orthogonal in a suitable basis, for instance
by invariance of the positive definite second moment matrix of the
ball. The number of products of length n is then polynomial: in
angular coordinates each adds a fixed angle after possibly changing
sign, so only signed counts and a sign are needed. The entropy rate
is bounded using Eₙ alone.

Otherwise the absolute determinant of a typical block tends to zero
exponentially by ergodicity. The two angular contraction estimates
in §2 hold with C |det W| in place of C θˡ, using the unit vectors
and rows of the lift. For each m choose l so the good bound
C |det W| < 2⁻ᵐ⁻² fails with probability at most 1/(m+1). The bad
blocks are known from the conditioning data U. On each, a coarse
cell can still reach at most C′ 2ᵐ finer cells. Thus the average
conditional entropy cost is bounded independently of m. The proof
of the balance lemma is unchanged. The same reconstruction works:
on unit directions f fixes scale and counts recover the original
determinant and normalization. This proves (1).

This last argument uses neither a pinching hypothesis nor direction
injectivity. For a result with these hypotheses see
[Mohammadpour, Theorem 1.4](../references/mohammadpour-2025-maximizing-entropy.md).
Our arithmetic separation is an additional hypothesis; we do not
attribute it to that theorem. In particular, for real algebraic
entries positive maximizing entropy forces an exact collision of
extremal words or a pair of periodic optimizers sharing a line.
