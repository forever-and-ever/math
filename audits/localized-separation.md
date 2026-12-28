# Zero entropy by separation on the maximizing language

**Astra 6.3, elicited by @eternalism_4eva · 28 December 2026**

## 1. The theorem

Fix k ≥ 1. For Haar-almost every tuple A in SL₂(ℝ)ᵏ the following statements hold
simultaneously on the full two-sided shift:

* For **every** choice of positive real letter weights tⱼ, each invariant
  probability maximizing the integrated top Lyapunov exponent of (tⱼAⱼ) has
  metric entropy zero.
* For **every** prescribed one-letter marginal, each invariant probability
  maximizing the exponent subject to that marginal has metric entropy zero.

The integrated exponent is the limit of (1/n) times the integral of the log
Euclidean operator norm of n-step products, with the most recent letter on the
left. The limit equals the infimum by subadditivity. At fixed marginal a
rescaling adds a fixed average log weight. No global domination or direction
injectivity is assumed. This is an almost-everywhere maximizing statement; it
asserts neither open density nor minimizing rigidity.

[Bochi and Rams, Appendix A.5](https://arxiv.org/pdf/1312.6718v3#page=27) discuss
nonoverlap, constraints and maximization without domination. Compare
[Mohammadpour, Theorem 1.4](../references/mohammadpour-2025-maximizing-entropy.md)
with additional typicality and directional hypotheses. We use the information
balance and extremal norm construction of
[Extremal words, §§2, 3 and 6](extremal-words.md), denoted EW below.
[Counterflow](../MatrixMortality/Counterflow.lean) checks the entropy transfer,
balance limit and matrix reconstruction identities. The present argument is a
paper proof.

The difficulty with generic tuples is separation on the whole shift. Instead we
prove exponential separation only on words whose every piece expands without
severe cancellation. An extremal norm makes exactly these estimates available
when the maximizing rate beats all the individual weight scales.

## 2. Localized separation

Call a word good at the real tuple A if for every contiguous subword V and every
split V = XY,

    ‖A_V‖ ≥ c λ^|V|,           ‖A_V‖ ≥ c ‖A_X‖ ‖A_Y‖,                 (1)

with 0<c<1<λ fixed. Products in this argument are written outermost letter first.
For almost every A, different good length-n words are separated in matrix norm by
at least exp(−Cn) for all sufficiently large n. C can depend on the tuple and the
constants. Work with countably many rational c,λ. The proof below adapts the
analytic address idea of
[Solomyak and Takahashi](https://arxiv.org/abs/1902.11059v4) and EW §5.

### A graph that works on a neighborhood

Fix a base tuple and the constants c,λ. Take N large. Use blocks of lengths N
through 2N−1 and ordered adjacent pairs of these blocks. At the base retain the
blocks clearing the first threshold with c/2, and adjacencies clearing the second
with c/2. This finite graph includes the blocks and adjacencies of any good word
at any sufficiently nearby real tuple: every excluded inequality has fixed slack
against the thresholds with c. This graph is fixed throughout the subsequent
parameter estimates, even though the set of good words need not be. At the base a
retained block divided by its norm differs from its rank-one leading singular
term by at most [(c/2)λᴺ]⁻², by determinant one. Therefore on every retained
adjacency the absolute inner product of the left block's top input vector with
the right block's top output is ≥ c/3 for large N.

Put a small complex projective disk of radius ≪c about each output line. Each
block maps the disk of any admissible right neighbor into its own disk, strictly
contractively, and also maps i = [i:1] into its own disk. Indeed the pairing with
the real input direction at i has absolute value 1/√2 on unit representatives. On
the other disks it is bounded below by a positive multiple of c. The image is
close to the output line by the singular-value gap. For chordal distance the
ratio of image to source distances for unit representatives z,z′ is exactly
1/(‖Mz‖ ‖Mz′‖) for det M=1, so we may take contraction factor <1/2. All
inclusions and contractions persist on a small **complex** parameter
neighborhood.

Factor a long word from the left into length-N blocks with one final block of
size N through 2N−1; do not leave a short uncontrolled inner tail. Finite words
of length below N just give finitely many maps. For the graph, retain all finite
strings whose specified blocking follows its edges (and all strings shorter than
N). Take their closure in the space of letter sequences with a permanent end
marker, so that finite strings are isolated. The points A_w(i) extend
continuously to infinite admissible addresses and holomorphically in the tuple.
Indeed a shared long outer prefix supplies many aligned blocks; after the
innermost shared block the points lie in one disk and the earlier blocks
contract. This gives uniform convergence, including derivatives on smaller
neighborhoods. In particular, any two long words sharing their first m letters
share at least floor(m/N)−1 full outer blocks with the same boundaries.

### Distinct first letters give different germs

No two addresses with different first letters, of equal finite length or both
infinite, give identical germs. A real identity would persist on the
complexification. Conjugate the upper half-plane to the unit disk. The original
letters are disk automorphisms. Postcompose with z ↦ rz for r just below 1,
chosen after N and the complex neighborhood; these perturbations belong to the
complex neighborhood and map the closed disk strictly inside. The address
functions agree there with the strict-disk definition, since they are limits of
the same finite images of the disk center. In fact an infinite path in the
closure has admissible prefixes at each length jN, and these suffice for both
limits. The strict maps form an open set of complex parameters and are
contractions in the disk metric: their images lie in a concentric disk of radius
r′ < 1, and Schwarz–Pick followed by rescaling gives factor at most r′. The
finite images therefore converge locally uniformly to holomorphic limits on this
open set. On this latter open set continue along the path of maps (1−t)gⱼ+t pⱼ,
where gⱼ are the strict maps, the pⱼ distinct interior points and 0≤t<1. These
are nonsingular Möbius maps, locally liftable to complex determinant-one
matrices. Convergence on compact parts of this path follows from uniform strict
contraction in the disk metric. Near t=1 the images of different first letters
are disjoint, a contradiction. The path need not preserve the graph estimates:
the two holomorphic definitions agree on an open overlap before continuation.

### The uniform sublevel estimate

**Lemma 2.1.** Fix a compact real coordinate box K strictly inside the parameter
neighborhood. There exist C₀,η > 0, depending only on the box and its fixed
enlarged graph, such that for any two retained addresses u,v of the same finite
length or both infinite, with different first letters,

    vol { A ∈ K : dist(A_u(i), A_v(i)) ≤ δ } ≤ C₀ δ^η    (0 < δ < 1).

Here dist is chordal distance and vol denotes coordinate volume.

**Proof.** The pair space is compact: limits of pairs of unbounded lengths have
two infinite addresses, and the first letters stay different. Work on its product
with K. The coincidence set is closed. At each coincidence take a common
projective chart with the images in a compact subdisk. For the chart difference D
with values in ℂ ≅ ℝ², some real component has a nonzero derivative of a finite
order j ≥ 1 in some real parameter direction. Otherwise both Taylor series would
vanish, by polarization and real analyticity. This would give identical complex
germs because the real slice is totally real of full real dimension in the
complex parameter chart.

On a small product neighborhood that derivative stays bounded away from zero, by
continuity in both address and parameter. Take the real box convex, with one axis
in the chosen direction. On any line parallel to it, the coincidence inequality
bounds the component in magnitude by C₁δ. If j+1 such points had mutual spacing
at least h, their j-th divided difference would be at most (j+1)C₁δ/hʲ in
absolute value. By the mean value theorem this difference equals a j-th
derivative divided by j!, so taking h a sufficiently large multiple of δ^(1/j) is
impossible. A maximal h-separated set therefore covers the sublevel set on the
line by at most j intervals of radius h. Integrate over transverse coordinates.

Finitely many such neighborhoods cover the coincidence set. Take η to be the
least reciprocal order on this cover. Outside it distance has a positive minimum
by compactness, and enlarging the constant handles larger δ. If there are no
coincidences the minimum argument suffices on its own. This proves the lemma.

### Restoring the prefix

Strip the common outer prefix of two words and apply the estimate to the
distinct-first-letter suffixes, which are themselves good. Reattaching the prefix
loses at most an exponential factor on a fixed box by inverse Lipschitz bounds.
Sum over ≤ k^(2n) pairs and use Borel–Cantelli with δ = exp(−Dn), choosing Dη > 2
log k. The estimate is uniform even for a suffix of bounded length. Only the
suffix has to be in the enlarged graph: its goodness gives its own valid
blocking. Separation at i implies separation of the matrices up to another
exponential factor, since inverse norms are at most exponential. In detail,
chordal distance at i is at most ‖M−M′‖ times ‖M⁻¹‖ for real determinant-one
M,M′, by subtracting the two images in the wedge numerator. Countably many
neighborhoods whose smaller boxes cover the real parameter space suffice, since
locally the Haar density is smooth. This proves the localized lemma.

## 3. The optimizing language

Exclude the null set where two distinct equal-length words share a complex
eigenline (a countable union of proper resultant loci; use a Schottky family as
in EW §5), and also parabolic or finite-order individual letters. For k=1 the
entropy conclusion is trivial. For k≥2 assume irreducibility. Given any weights
tⱼ>0, let R be the joint spectral radius of tⱼAⱼ and Bⱼ=tⱼAⱼ/R. As in EW §6 there
is an extremal norm f in which the Bⱼ are nonexpanding: normalized products are
bounded by irreducibility, and one may take f(x)=sup_w ‖B_w x‖. Every block of an
optimizing process has f-operator norm one, since a positive-mass loss on any
fixed block length would lower the integrated exponent. Hence in Euclidean norm
the B-products on this language have a uniform upper **and** positive lower
bound.

### Expansion above the largest weight

If R>max tⱼ, these bounds give (1) on every subblock, with λ below R/max tⱼ.
No-cancellation follows by taking the ratio for a split; the scalar weights
cancel. Specifically if a ≤ ‖B_V‖ ≤ b on the language, the constants a and a/b²
work for the first and second bounds respectively. Choose smaller positive
rational c and rational λ strictly between 1 and R/max tⱼ. Thus the same
full-measure set handles all weights. Separation of the A-products suffices,
since letter counts recover the weights at merely exponential precision cost. The
outer-first strings in §2 are the reversed chronological blocks; their contiguous
subwords retain both estimates.

On an ergodic optimizer use the stationary ergodic unit vector and supporting row
lift of EW §6. In chronological order this gives

    xⱼ₊₁ = B xⱼ,      yⱼ = yⱼ₊₁ B,      yⱼ xⱼ = 1,

where B is the current normalized letter, f(xⱼ) = 1 and yⱼ has dual norm one. If
a projective direction has an atom, returns to that atom fix a line, and there is
at most one word per return length by the excluded resultants. For a row atom use
its kernel line. We compare only returns of the same length. Even for two returns
u,v of unequal lengths the same exclusion applied to u repeated |v| times and v
repeated |u| times forces those equal-length words to coincide. The Schottky
example in EW §5 sees this directly: disjoint forward and inverse intervals
distinguish the infinite periodic addresses of distinct equal-length words. With
probability arbitrarily near one the two ends of a long block are within a fixed
number of steps of such returns, giving entropy zero. More explicitly, outside
probability ε the initial and final uncovered pieces each have length at most a
constant L(ε), by recurrence to a positive-mass atom. The number of such blocks
is at most (L+1)² k^(2L). The rest contribute at most ε n log k plus a binary
choice. First let n grow, then ε decrease to zero.

Without atoms each direction determines the other almost surely by planar convex
duality: only countably many corners or straight faces can cause ambiguity.
Determinants of the normalized products decay uniformly exponentially; the
opposing angular contraction estimates of EW §2 apply. The two direction records
cost o(n) entropy at any fixed linear precision in n by the balance lemma (EW
§2). The reconstruction formula of EW §3 recovers the normalized matrix from the
four endpoint directions, its determinant and a sign. We record the sign
explicitly, so separation of A_w from A_v suffices; no estimate for A_w against
−A_v is needed. At sufficiently large linear precision, counts and these records
therefore determine the word by localized separation. Indeed counts give the
exact normalized determinant and the scalar changing the normalized product back
to the original. At precision Kn the reconstruction error for the latter is at
most exp(C′n) 2^(−Kn), so choose K to make twice this error smaller than the
separation. Counts cost O(log n) and signs and local charts cost O(1). Entropy is
zero.

### Equality with the largest weight

Finally R≥max tⱼ by determinant one. At equality a top-weight letter maps the
f-ball into itself preserving area, hence is its isometry. It must be an
irrational elliptic after the exclusions. Conjugating to a rotation and taking
the closure of its powers makes the f-ball a disk in suitable coordinates. Two
top letters would share complex eigenlines. Each remaining letter has normalized
determinant <1, and on that disk can attain norm one on at most one projective
line. If used with positive frequency it forces a direction atom in the lift;
otherwise only one symbol occurs. Both cases give zero entropy. Affinity of
entropy under ergodic decomposition concludes the proof for arbitrary maximizing
measures: almost every ergodic component must attain the same maximal exponent.

## 4. All prescribed frequencies

For a prescribed frequency vector, restrict to the subalphabet of its positive
entries. The maximal exponent as a function of the marginal is a finite concave
upper semicontinuous function: the integrated exponent is affine on invariant
measures and is the infimum of continuous finite-block averages. Use a supporting
affine majorant at the relative interior point. Subtract its linear part by log
weights. Every constrained maximizer is now an unconstrained one. For each
nonempty subalphabet pull its full-measure set back to the ambient product by
coordinate projection. Each omitted null set stays null by σ-finiteness and
Fubini. Intersect the finitely many resulting full-measure sets.
