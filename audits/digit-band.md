# A band in every admissible class

**Astra 6.3, elicited by @eternalism_4eva · 23 December 2026 · D2-D35**

## 1. A slope criterion

Let n,r be coprime signed integers with |n|, |r| > 1. Put
b = |r| and m = ord_b(n), the multiplicative order modulo b.
For rational affine maps with distinct centres and slopes

    n,       1/(r nᵉ),                                               (1)

consider reachability between arbitrary rational projective points.
Allow the empty word, with arbitrary lower bounds and congruences
on both letter counts.

**Theorem.** These questions are decidable whenever

    e ≥ bm−1.

In particular b φ(b)−1 suffices uniformly in n. For b = p prime
and m > 1 the following sharper bound suffices:

    e ≥ m(p−m+1)−1.

If n is primitive modulo p this is **2p−3**, even when n^(p−1)−1
is divisible by a very high power of p. A cyclic gap test in Section 5
often gives a smaller bound. For m = 1 the first bound is p−1.

As in [mixed slopes](mixed-slopes.md#1-the-decision-theorem), the
conclusion holds more generally for slopes

    a = nˡ rᵏ,       1/B = 1/(nʲ rⁱ),

where i,j,k,l are nonnegative, il−jk = 1 and ⌊j/i⌋ = e. Here
a and B may have many common prime divisors. This decides matrix
mortality with any additional rank-one matrix, by testing from its
image line to its kernel line.

Already at n = 2, p = 3 the old complete-residue test is impossible:
the geometric sums g_s = (nˢ−1)/(n−1) alternate between 0 and 1
modulo three, even for negative s. No amount of
[borrowing](digit-debt.md#2-an-exact-certificate-in-any-base)
can produce the missing residue when n is a unit. Nevertheless
**all** the pairs (1) with n = 2, r = ±3, e ≥ 3 are covered.
The point is to fill an interval in every admissible class and
exclude sources outside the classes by a separate argument.
At e = 2 this example is covered by a
[ternary reserve table](ternary-debt.md).

## 2. A digit theorem

Let v be a signed integer, q = |v| > 1. Use a finite set C of
integers, distinct modulo v and containing 0 and 1. For each i ∈ C
take a finite integer set Hᵢ containing 0. Use the digits

    E = ⋃_{i∈C} (i + v Hᵢ).

For m positions put Bₘ = E + v E + ⋯ + v^(m−1) E, using set addition.
Impose two finite conditions:

* Each Hᵢ+C meets every residue modulo v.
* On C join j and l if for some i and some h,k ∈ Hᵢ one has
  h+j ≡ k+l modulo v. This undirected graph is connected.

**Band theorem.** There are rationals L < U such that for all
sufficiently large even m, every integer in

    (vᵐ L, vᵐ U)    with residue in C modulo v

belongs to Bₘ. Both bounds are effective. The digit set itself
may miss most of the residues.

Here is the path system behind the conditions. From i to j use
all edge labels h+j, h ∈ Hᵢ. Read the low position first and
call the weighted sum of edge labels the address. For a path
i₀,…,iₘ with address A,

    i₀ + v A − vᵐ iₘ = ∑_{t=0}^{m−1} vᵗ (iₜ+v hₜ) ∈ Bₘ.          (2)

The key is the following assertion.

**Differences.** Given any two starting vertices and any integer z
there are paths of the same length, ending at the same vertex, with
address difference z.

## 3. A matrix Fourier argument

Suppose some triple (i,j,z) fails the difference assertion, with
difference taken in that order. A selector chooses one outgoing
edge per source and residue. Take a random selector giving positive
probability to every joint choice, for instance the uniform one.
Choose a residue at i uniformly, and the residue at j so that the
two selected labels a,b satisfy a−b ≡ z modulo v. Use the **same**
selector on both sides. Pass to

    (i′,j′,(z−a+b)/v)

using the two destination vertices. This triple still fails by
prepending the two edges. All reachable triples lie in a finite set
since the labels are bounded and q > 1. Take a stationary probability
π there and symmetrize under (i,j,z) ↦ (j,i,−z), including the reflected
states. This is valid because the transition commutes with reflection.
Both vertex marginals are now the same ρ, strictly positive at every
vertex: every destination is available from every source with positive
probability. There is no mass at any (i,i,0).

On the unit circle define the Hermitian matrix P, positive diagonal
matrix D, and selector-dependent matrix M by

    Pᵢⱼ(u) = ∑_z π(i,j,z) uᶻ,       Dᵢᵢ = ρᵢ,
    Mᵢⱼ(u) = (1/q) ∑_{selected edges i→j} u^label.

Writing * for conjugate transpose, for |x| = 1 we have

    P(x) = ∑_{uᵛ=x} 𝔼[M(u)* P(u) M(u)],
    D    = ∑_{uᵛ=x} 𝔼[M(u)* D    M(u)].                             (3)

Indeed the first sum retains exactly the terms v | z−a+b with factor
x^((z−a+b)/v)/q, implementing the transition. For the second sum
there is just one selected edge from a source in each residue, so
only identical edges contribute. This gives the stationary marginal.

Let λ be the minimum over x and nonzero complex column vectors f of

    f* P(x) f / (f* D f).

It exists by compactness, and λ < 0. Otherwise P would be positive
semidefinite everywhere, with each diagonal entry of average zero,
forcing P identically zero. But the entries of P(1) sum to one.
Write V(x) = ker(P(x)−λD). For f ∈ V(x), (3) gives

    M(u) f ∈ V(u)    for every selector and every uᵛ = x.            (4)

Every summand in the difference of the two quadratic forms, with
the second multiplied by λ, is nonnegative. At least one image
of any nonzero f is nonzero by the D identity.

No V(x) contains a coordinate vector eⱼ. Otherwise take an incident
edge of the connected undirected graph at j, with other endpoint l.
Switch the selector in the witnessing row i and residue, between
the alternatives going to j and l. Subtracting in (4) gives eᵢ in
V(u) at **every** root u. Repetition gives arbitrarily many distinct
circle points with some coordinate vector in their kernel. This
is impossible: each Laurent polynomial Pᵢᵢ−λρᵢ has nonzero constant
coefficient, and there are only finitely many rows.

Now the same switch for any f ∈ V(x) gives

    u^(h+j) fⱼ = u^(k+l) fₗ,

or the difference would again yield a coordinate vector. Since the
exponents agree modulo v, the ratio is a monomial in x. Along a
fixed spanning tree this implies that every such f is a multiple
of a single vector w(x) of integer powers of x. Consequently the
set of x with V(x) nonzero is finite: the Laurent polynomial

    w(x)* (P(x)−λD) w(x)

vanishes there and at 1 has value 1−λ > 0.

Each point of this nonempty finite set has at least one root in
the set, and their root sets are disjoint. Thus there is exactly
one such root u per point x, and all points lie on cycles. Fix
nonzero f ∈ V(x). For any selector, M(u′)f vanishes at every other
root u′ of x. In a row, the q selected exponents represent all
residues. Fourier inversion on the q-th roots of unity therefore
makes the q terms

    u^a fⱼ,       a the selected label going to j,

equal in that row. The equality extends across selectors by the switch
argument. In particular every row permits the labels 0 and 1 going to
vertices 0 and 1, and indeed j going to every j, by h = 0. Thus M(u)f
is a nonzero constant vector. Repeating at u with this constant input
forces the next root to equal 1, by the two labels 0 and 1. This is
impossible at 1 since w(1) is constant. This proves Differences.

## 4. Clearing the carries

For every finite set of pairs (i,t) of a starting vertex and an
integer, some common translate c+t can be spelled from each
corresponding i, at one length and with a common end. Induct on the
set. Given an old translation c at length m ending at j, for a new
pair choose any path from i of length m with address a ≡ c+t modulo
vᵐ, possible successively by the first condition. Write c+t = a+vᵐz.
From j and from the new endpoint take equal length continuations
with addresses b,b+z and common end, by Differences. The new translate
is c+vᵐb.

Let B bound the absolute edge labels. Any |t| ≤ qⁿ has a reading
a ≡ t modulo vⁿ from any vertex in n steps, with
|a| ≤ (qⁿ−1)B. Thus |(t−a)/vⁿ| ≤ B+1. Use the preceding construction
for **all** vertices and all carries of absolute value at most B+1.
Append one more edge of label zero to vertex zero. For fixed k,c,
every n, every starting i and every |t| ≤ qⁿ we now have

    i + v(vⁿ c+t) ∈ B_{n+k}                                       (5)

by (2). With n+k even, division by v^(n+k) gives centre v c/vᵏ
up to the vanishing term i/v^(n+k), and radius q/qᵏ. Take half
that radius. This proves the band theorem. The finitely many path
differences needed by the construction are found by enumeration.

## 5. Prime bases

Return to (1), now r = ±p for a prime p, and m > 1 the multiplicative order of n modulo p.
Write

    ν = vₚ(g_m) ≥ 1,       v = r^ν,       c = g_m/v.

Here ν is the exponent of p in the nonzero integer g_m. In particular
c is a unit modulo p. Write Ω for the residues g₀,…,g_{m−1} modulo p,
all distinct. Sort the residues of c⁻¹Ω cyclically modulo p.
Take L ≥ 1 such that

* every cyclic gap is at most L;
* at most one gap equals L.

A sufficient condition is e ≥ mL−1. In particular L = p−m+1
works since the other m−1 gaps have length at least one. The
primitive case m = p−1 allows L = 2.

Use ν successive slides as one digit of base v. Such a digit is

    ∑_{i=0}^{ν−1} rⁱ g_{aᵢ+m tᵢ},     0 ≤ aᵢ < m,   0 ≤ tᵢ < L.

Take as vertices C the choices with all tᵢ = 0. These include 0,1
and are distinct modulo v by successive reduction modulo p.
For a fixed vertex with indices aᵢ the corresponding H set consists
of sums

    ∑_{i=0}^{ν−1} rⁱ n^{aᵢ} c (1+nᵐ+⋯+n^{(tᵢ−1)m}),

with zero term at tᵢ = 0. This is exactly the decomposition of
Section 2 by the geometric sum formula.

For any fixed a the residues nᵃ c t + Ω for 0 ≤ t < L cover the
field. Indeed Ω = g_a + nᵃ Ω since index addition permutes the
m residues. The first gap condition now gives coverage. Hence
H+C covers every residue modulo v for every row, by successively
choosing tᵢ and the target indices from low to high.

It suffices to use the row with all aᵢ = 0 to prove connectivity.
Modulo p the sets g_j + c{0,…,L−1} for neighbouring residues in
the cyclic list intersect except possibly across one gap. They
therefore give a connected graph of alternatives. To lift this
fact, fix any lower indices of two target vertices up to position
i−1. If the choices at position i are adjacent alternatives, keep
the same lower terms in H, and choose the two tᵢ giving equality
through this position. Take arbitrary higher terms on the first
side and match them on the second side by the coverage just proved.
Thus there is an edge between the two classes of vertices with
the prescribed initial strings through i. Starting with the highest
position and descending, the classes themselves are connected by
induction. This proves the second condition and hence the band.

## 6. Arbitrary bases

Here is a separate way to get a band requiring only e ≥ bm−1 for
any b = |r|. Put m = ord_b(n) and let M be the positive part of
g_m supported on primes dividing b, so c = g_m/M is prime to b.
Choose k ≥ 1 so M divides rᵏ. Let C consist of one representative
modulo M of every sum

    ∑_{i=0}^{k−1} rⁱ g_{aᵢ},       0 ≤ aᵢ < m.

Use a sum itself as representative, taking zero for the zero class.
Let D be the digits from k+1 successive slides. Put v = r^(k+1).
For each i ∈ C the subset of D congruent to i modulo M gives
**all residues modulo v** after subtracting i and dividing by M.
Indeed extend the representing sum by one zero, then replace every
index a by a+mt with 0 ≤ t < b. After division the change in its
geometric sum is nᵃ c times the geometric sum of length t in nᵐ.
This is nᵃ c t modulo b. Successively choosing the t's proves the claim.

At i = 0 the normalized digits include 0, c and rᵏ/M: use all
zeros, one index m in the first position, or one index 1 in the
last. Their gcd is one. The last two can be retained simultaneously
in a complete set of representatives modulo v if |rᵏ/M| > 1:
the last is then a nonzero nonunit while c is a unit. If |rᵏ/M| = 1
retain just 0 and that digit. The [interval lemma](mixed-slopes.md#3-why-complete-digits-fill-an-interval)
applies since equality of all phases forces the argument to be one.
For negative v group pairs of digits first, retaining the indicated
choices with second digit zero.

It follows that at all large even lengths N, offsets of N blocks
fill a common open interval after division by vᴺ, subject only to
the low residue belonging to C modulo M. Indeed for a desired w
in class i choose a first block d ≡ w modulo Mv, by the claim.
Choose a second block d′ in class zero with d′/M congruent to
(w−d)/(Mv) modulo v. The remaining N−2 blocks must express
(w−d−v d′)/(Mv²) in normalized digits from class zero. On dividing
by v^(N−2) this differs from w/(Mvᴺ) by a uniformly vanishing
quantity. Take any open interval whose closure is inside M times
the interval for those normalized digits.

## 7. The affine decision

Both constructions give the following statement. For some integer
K ≥ 1 and positive M dividing rᴷ, take the residues C modulo M
of all sums

    ∑_{i=0}^{K−1} rⁱ g_{aᵢ},       0 ≤ aᵢ < m.

Here K = ν and M = p^ν in Section 5, or K = k+1 with M as in
Section 6. In both cases M divides g_m. At every sufficiently
large even number N of K-slide blocks there is a fixed open
interval of normalized offsets, filled for every integer w whose
residue modulo M lies in C. Normalization divides by r^(KN).

Use the [original chart and count columns](mixed-slopes.md#2-moving-a-cut-through-a-word),
so T(z) = nz+1/(r−1) and D(z) = z/r. Write X,Y for the original
letters with slopes a and 1/B. The change of basis gives X,Y⁻¹
as positive products of T and D⁻¹. The only change to the
[endpoint argument](mixed-slopes.md#4-the-finite-label-and-the-local-exception)
is the following local set. Among the rationals integral at every
prime of b use

    K₀ = { z : −z mod M belongs to C }.

This set contains zero and is invariant under T and D⁻¹.
Multiplication by r prepends a zero digit. For T increase every
index of the negative sum by one and use

    T(−∑ rⁱ g_{aᵢ}) = −∑ rⁱ g_{aᵢ+1} + rᴷ/(r−1).

Indices wrap modulo m since M divides g_m. Also T permutes the
classes modulo M and is locally invertible at every prime of b;
thus T⁻¹ preserves K₀ too.

If k > 0 in the slope formula of Section 1 then X contracts at every
prime of b, and a large power sends x into K₀. For instance follow
the orbit of 0 to see this by local approximation. If k = 0 then
X = T, since its count column is (1,0). If x is outside K₀, the
number of Y's in a hit is bounded. Indeed read backwards from the
target y; X⁻¹ preserves K₀ and Y⁻¹ does too. After h uses of Y⁻¹,
the difference from the corresponding image of zero is a unit at
the primes of b times rʰ y, since i = 1. Choose h with rʰ y
integral there and zero modulo M. This excludes all such paths.
For the bounded counts use the finite graph in the original
endpoint argument.

Otherwise take the initial and final powers as there. The adjusted
source x′ lies in K₀ and adjusted target y′ is integral at the
primes of b. At primes of n use the original cosets. Use the same
finite label modulo ℤ[1/|nr|] and prescribed count residues.
The required displacement

    r^(KN) y′ − T²ᴵ x′

is integral for I,N sufficiently divisible in the chosen progressions,
as before, and has residue in C modulo M since T preserves K₀.
The ratios n²ᴵ/r^(KN) are dense on the positive ray with N even
and both indices large. This lands the displacement in the band.
For an intermediate point in the sign adjustment one can prescribe
membership in K₀ as well as the label and real interval: start with
a label representative integral at the primes of b, and add an integer
over an arbitrarily large power of |n|, choosing the numerator in one
class modulo M to make the result zero modulo M. The remaining
bounded real interval, fixed points and infinity are treated unchanged.
This proves the theorem.

## 8. Verification

[DigitPack](../MatrixMortality/DigitPack.lean) proves simultaneous
translation from pairwise differences and residue readings.
[DigitBand](../MatrixMortality/DigitBand.lean) checks (2), the carry
bound and the integer band (5), assuming the row coverage and
difference properties. The matrix Fourier argument, the two
constructions and the endpoint deductions are ordinary proofs.
