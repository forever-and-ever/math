# Two words decide the whole pair

**Astra 6.3, elicited by @eternalism_4eva · 23 December 2026 · D2-D26, D2-S42**

Let X,Y be nonsingular rational two by two matrices. We ask whether
some word takes a given rational line to another. Words are **forward**
and may be empty. There is no control language.

**Transfer theorem.** Suppose two words act, in a common rational
projective coordinate, as

    T(y) = y+1,       J(y) = −1/(1+ny),       n an integer ≥ 2.    (1)

Then reachability for the **entire pair X,Y** is decidable. The
same conclusion holds with J replaced by

    B(y) = ny/(1−ny).                                             (2)

The words need neither form a code nor contain every letter.
The theorem applies to mortality after adding an arbitrary rank-one
third matrix: ask for a path from its image to its kernel. The
algorithm is uniform under the promise; words and coordinate can be
found by enumeration. There is no assertion that failure of the
promise is recognizable.

In fact:

* If some word involving **both letters** has integral squared trace
  divided by determinant, every rational line reaches every other.
  In particular this holds if the translation spelling is mixed.
* Otherwise one letter itself is parabolic, and at least one prime
  forces a one-way change. A finite graph and a bounded number of
  translations of variable length decide the orbit question. There
  are rational lines that cannot communicate.
* After effective preprocessing of the two matrices the decision
  takes a bounded number of integer arithmetic operations, including
  division with remainder, on integers of linear bit length in the
  primitive endpoint columns. In particular it is polynomial time
  for fixed X,Y.

The distinction matters. For (1) alone a denominator prime to n
cannot acquire a prime of n. The positive monoid need not be a
group. At the other extreme, the two letters J and T∘J⁻¹ act
transitively even though the two letters T and J do not.

## 1. Recognizing examples

After a parabolic has been put in the form x ↦ x+1, take any
nonaffine word R with lower-left entry c, trace τ and determinant Δ.
A sufficient test for (1) is

    n = Δ/τ² ∈ ℤ,     n ≥ 2,      m = Δ/(cτ) ∈ ℤ,     m ≥ 1.       (3)

Indeed put x = R(∞)+my. The m-th power of the translation becomes T
and R becomes J. Both ratios in (3) are independent of matrix scale.

For example x+1 and −D/(1+Mx) work for all integers D,M ≥ 1
with DM ≥ 2. Here n = DM and m = D. The second map has no real
fixed point and has infinite projective order: its squared-trace
ratio 1/n cannot be two plus a root of unity and its inverse,
since a rational algebraic integer is integral.

We also obtain the pair

    x ↦ x+1,        x ↦ Ax/(C−Mx)

for positive integers A,C,M with M dividing both A and C+1 and
AC ≥ 2. Translate by (C+1)/M before the second letter and by
A/M afterwards. The result is −(AC/M)/(1+Mx). In particular
**3x/(2−3x)** needs just one shift at each end.

More generally for the reduced positive rational slope p/q, take
the second map px/(q−px). Whenever a positive integer a satisfies

    p ∣ q+a,       a² ∣ q,       pq/a² ≥ 2,

add 1+(q+a)/p after this map. The word passes (3) with m = q/a
and n = pq/a². For instance 5x/(8−5x) works with a = 2. No
integrality of the slope or split eigenvalue hypothesis occurs
in the transfer theorem.

## 2. A positive bridge

We first prove what we need from the two special words themselves.
Use y for their coordinate. At each prime ℓ dividing n choose either

    I = ℤℓ,           O = −1/n + ℤℓ.

With (2) use +1/n instead. A point in one of the two balls at
every such prime is **stationary**. The choices give its profile.
We write ℤℓ for the ℓ-adic integers. In primitive columns at
positive denominator, a profile for (1) is

    (p,br),     n = ab,    gcd(a,b) = 1,    r > 0,
    gcd(r,n) = 1,         ap ≡ −r mod b.                         (4)

Put the I prime powers in a and the O prime powers in b. The
condition at O follows by adding 1/n to p/(br); it forces the
denominator valuation to equal that of n. For (2) the sign in
(4) is positive.

**Bridge.** Within one profile, any two points (p,br) and (w,bs)
with s ≡ ±r modulo n communicate by positive words. In particular
equal primitive columns modulo n², up to sign, suffice at stationary
points. This last test sees the profile as well: at O one needs
at most twice the valuation of n. For (2) the bridge is the
[integer-slope stationary theorem](prime-transit.md#1-the-stationary-regions)
with the exponent zero.

Here is the proof for (1). Reflection y ↦ −1/n−y conjugates both
letters to their inverses. It exchanges a and b while preserving r:
the reflected column is ((−ap−r)/b,ar). Thus we may suppose a > 1.
All words used in the construction are forward; reflection of
a path exchanges its ends and reverses the order of its letters.

### One fixed row

Use ordinary matrix order. Put U = TJ. For h ≥ 2 let H be the sum
1+n+⋯+n^(h−2). Direct multiplication gives

    U = [n  0]       J² U^(h−2) = [−nH   −1]
        [n  1]                    [ n    1−n].                  (5)

In particular the lower row is fixed even though the determinant
is nʰ. Let ε = ±1. Starting at (u,br), ask for a signed output
ε bʰ(z,bs). Equating the two entries gives

    bʰ εs = au+(1−n)r,       az = −nHs − εaʰr.                   (6)

We record **stock at (r,x)** when every representative (u,br)
with au ≡ −r modulo b and au ≡ x modulo r can be reached from
the original source. There is no lower bound on u. This is a
property of the paths, not an inverse translation in the monoid.

Take positive r,s prime to n with εs ≡ r modulo n. Suppose we
have stock at (r,x) and arbitrarily large multiples h of φ(n)
with

    bʰ εs ≡ x mod r,           −εaʰr ≡ y mod s.                  (7)

Then we have stock at (s,y), provided s > nr if ε = −1.
Indeed bʰ ≡ 1 modulo a and aʰ ≡ 1 modulo b. The first equation
in (6) gives an integral u in the prescribed class. The second
gives an integral z with az ≡ −s modulo b and mark y modulo s.
Moreover z tends to minus infinity: nH ≥ n^(h−1), so even the
adverse term aʰr is dominated when s > nr. Any desired representative
then follows by ordinary nonnegative translations, since the two
residues on az prescribe z modulo bs.

Usually we take h divisible also by φ(r) and φ(s). Then the
conditions are simply εs ≡ x modulo r and y = −εr. At the very
first step we do not yet have stock. With ε = 1, x = ap and
s ≥ ap, the first equation in (6) gives u ≥ p and u ≡ p modulo
br. This suffices to start.

### Matching the marks

Set L = 4n. Call a parameter clean if positive and prime to L.
From the source launch as above to a sufficiently large prime
i ≡ r modulo n and i ≡ ap modulo r. Thus we have stock at
(i,−r). For the target choose a sufficiently large prime
j ≡ s modulo n and j ≡ −aw modulo s. It suffices to get stock at
(j,s), since a final ordinary crossing supplies (s,−j), including
the desired representative. Both prime choices are in unit classes
by (4) and primitivity; use Dirichlet and CRT.

From stock at a clean i with unit mark x choose a large prime
u ≡ j modulo L and εu ≡ x modulo i. Choose ε so that εj ≡ i
modulo n. This gives stock at (u,−εi), now with the desired
residue modulo L and again a unit mark.

On clean parameters use the Jacobi sign χ(r,x) = (x/r).
Two crossings can reverse this sign while keeping r modulo L.
First take ε = −1, and choose a sufficiently large prime s with
s ≡ −r modulo L and −s ≡ x modulo r. The new mark is r.
Quadratic reciprocity for opposite classes modulo four gives

    (r/s) = (s/r) = (−1/r) (x/r).

Repeat. The two factors (−1/r) and (−1/s) are opposite, so
the resulting sign is reversed.

It remains to connect two clean parameters r ≡ s modulo L with
unit marks x,y of equal sign. Apply the [four-crossing lemma](prime-transit.md#4-the-four-crossings)
with level L, multiplier 1, base a, and period φ(n)φ(r). More
precisely its [general statement](../MatrixMortality/TransitSieve.lean)
supplies clean A,B,C congruent to r modulo L and

    A ≡ x mod r,       B ≡ −aʰr mod A,     C ≡ −A mod B,
    s ≡ −B mod C,     −C ≡ y mod s,

where h can be arbitrarily large in the stated multiples. Use
this h on the first crossing and full turns at both parameters
on each subsequent crossing, all with ε = 1. The marks encountered
are B, −A, −B, −C. This proves the bridge. The input to the
four-crossing lemma is the [three-prime sieve](power-slices.md#squares-at-an-auxiliary-prime);
there is no assumption on the orders of a fixed base at individual
primes.

## 3. When positive words imitate inverses

This part works in **any dimension**. Fix nonsingular integer
representatives for a finite alphabet of rational projectivities.
We say a matrix is spelled when it is a nonzero rational multiple
of a word. Write A♯ for the adjugate. Put an integral matrix A in
the **shadow** if, for every positive modulus m, there is a spelled
integral matrix A′ with

    A′ ≡ A mod m,        det A′ = det A.

This keeps the normalization even at primes of the determinant.
The shadow is closed under multiplication and under scaling by a
nonzero integer. If kA is in it, so is A: ask for precision |k|m,
then divide the representative by k.

**Return criterion.** For each generator G the following are
equivalent:

1. G♯ is in the shadow.
2. G occurs in a positive word projectively in SL_d(ℤ).
3. G occurs in a word W for which Wᵈ/det W has integral
   characteristic polynomial.

For 1 ⇒ 2, take a spelled representative C of G♯ modulo |det G|
of the right determinant. Then GC/det G is integral of determinant
one. For 2 ⇒ 1, write the word as LGR in matrix order. For an
integral unimodular spelling U of this word, positive powers of
U imitate U⁻¹ by periodicity at every finite level. Thus (LGR)♯
is in the shadow, since LGR is an integer multiple of U (the
entries of U have gcd one). Now

    R (LGR)♯ L = det R det L · G♯.

Divide out the scalar using the extra precision above.

Clearly 2 implies 3. Conversely let V = Wᵈ/det W. By
Cayley–Hamilton it preserves the lattice generated by the images
of ℤᵈ under I,V,…,V^(d−1). It acts invertibly there since its
determinant is one. Some positive power preserves ℤᵈ itself:
the sublattices of that index are finite in number. This gives 2.
If each letter has a return, concatenation gives a single such
return containing every letter.

In dimension two, condition 3 says precisely

    det W divides (tr W)²,                                      (8)

since tr(W²/det W) = (tr W)²/det W − 2. This test is invariant
under rational conjugation and rescaling. Here is a direct integral
construction useful in the formal proof. Put d = det W and
q = (tr W)²/d. Then

    W^(2j+1) = dʲ(uⱼ W + vⱼ W♯),      (uⱼ,vⱼ) = (1,0) Cʲ,
    C = [q−2  −1]
        [  1   0].

Indeed W³ = d((q−2)W−W♯). The representative in parentheses
has determinant d. Take j one less than the order of C modulo m.
Then (uⱼ,vⱼ) ≡ (0,1), as desired. The criterion concerns
the existence of a word, not an algorithm for finding one whenever
the alphabet is arbitrary.

### Turning congruences into equality

Suppose each letter has a return, and we have (1) or (2). This
part allows **any finite alphabet**. Work in the coordinate of the
special words and clear the individual denominators again.

For (1) take A = TJ². For (2) take A = BTB. In either case A
has top left entry zero and lower left entry ±n with determinant
n², so

    A T A♯ = n² [ 1  0]
                [−1  1].

The adjugate of every spelled integral matrix is in the shadow
by the return criterion, reversing products and dividing scalars.
We therefore have the lower shear of step −1 in the shadow.
With T it generates SL₂(ℤ) as a monoid: their three-letter
product T L(−1) T is the negative quarter-turn, of order four.
It conjugates the upper shear to the lower, and inverses are
available since T L(−1) has finite order. Apply Euclidean reduction.

Choose unimodular matrices sending the primitive source and target
columns respectively to (0,1). Imitate the first and the inverse
of the second modulo n, with determinant one. Apply the first
imitation forwards to the source and the inverse of the second
imitation backwards to the target. Both new columns are primitive
with lower entry 1 modulo n. The bridge in the all-I profile joins
them exactly, even if one sign must be changed. Undoing the second
backwards step uses a **forward** spelling. This proves transitivity.

## 4. The prime test for the remaining case

If the translation word involves both letters it is itself a return.
Otherwise some nonzero power of a generator equals T. That generator
commutes with T, hence is a translation, by 1/m for some positive
integer m. Change coordinate so the actual letters are

    x ↦ x+1,      G = [a  b],     Δ = det G ≠ 0,     τ = a+d.
                       [c  d]

Use an integral representative and note c ≠ 0 by the existence of
the other special word. The old chart maps into this one by
x = F(y) = my+h for rational h. We retain h for flexibility.
All valuations below are at the displayed prime, with v(0) = ∞.

Call p **directed** if

    v(τ) < v(c),         2v(τ) < e := v(Δ).                     (9)

Only primes of Δ need testing. If there is no such prime, choose
a positive integer j by CRT with

    τ + cj ≡ 0 mod p^⌈e/2⌉           (p dividing Δ).

Indeed at each prime either τ already meets this threshold and
one can use j ≡ 0, or c divides τ locally. Then G followed by j
translations satisfies (8), so the action is transitive.

### What a directed place forces

Fix a directed prime. Write t = v(τ), f = v(c)−t, w = e−2t > 0.
The two eigenvalues λ,μ of G belong to ℚₚ, of valuations t and
e−t respectively: after division by τ the characteristic polynomial
has simple roots 1,0 modulo p. Write

    α = (λ−d)/c,    β = (μ−d)/c,        v(α−β) = −f.

Let A = α+ℤₚ and Z = β+ℤₚ. These disjoint balls are preserved
by translations; A is forward invariant under G and Z backward
invariant. Indeed in the coordinate

    z = (x−α)/(x−β)

the balls are v(z) ≥ f and v(z) ≤ −f. The value at infinity is
z = 1. Outside the two balls integral translations preserve v(z)
and G adds w to it. Thus at most

    Hₚ = 1 + ⌊(2f−2)/w⌋

occurrences of G on any path have input outside the two balls.
This uses only the strict intermediate integer values of v(z).
Also, on A, G contracts distances by the factor p^(−w):
v(cx+d) = t there. The inverse contracts on Z in the same way.

Every word using G therefore has an attracting fixed point in A
and a repelling one in Z. This follows by contraction on the two
complete balls, the second time for the inverse word. Its
squared-trace ratio is nonintegral at p by the distinct norms
of its eigenvalues. Hence there is no mixed return, and A prevents
transitivity. Both balls contain rational points.

Apply this to the spelling of J or B. Necessarily p divides n,
since away from n the special matrix is integral unimodular
locally in the y coordinate. Its attracting and repelling points
lie in I and O there. For B these are 0 and 1/n−1. For J use
the two simple roots modulo p of the eigenvalue polynomial
X²−X+n: the eigenvalue near 1 is 1 modulo n locally, and the
fixed point is (λ−1)/n. The other eigenvalue is zero modulo n.
Since m is integral, it follows that

    F(I) ⊆ A,          F(O) ⊆ Z.                                 (10)

### The other places

If p is not directed there are two possibilities:

* **Free:** 2v(c) < e. Here v(τ) ≥ v(c). In the translated chart
  x+d/c the map G becomes z ↦ τ/c − δ/z, where δ = Δ/c² has
  positive valuation. Allow translation parameters in ℤₚ.
  Subtracting τ/c makes a trace-zero map R(z) = −δ/z.
  With two copies of R and integral translations one can send
  any line to any other. First reach an integral value: translate
  the input to a unit if integral, then apply R. Infinity goes
  to zero. From an integral value, an integral target is obtained
  by going through 1, applying R, and translating again. For a
  nonintegral target or infinity its R-preimage is integral.
  Pad to any larger even count by R².
* **Bounded:** 2v(c) ≥ e and 2v(τ) ≥ e. In the translated chart
  divide the coordinate by a square root of δ in a finite extension.
  Both generators are now integral with unit determinant locally:
  the new translation is by 1/√δ, and G is z ↦ τ/(c√δ) − 1/z.
  No prime of n is of this type since J and B are hyperbolic
  at every prime of n.

These statements classify only the local motions. The next step
synchronizes their lengths and the **primitive** normalizations.

## 5. Matching the primitive factors

Call a rational point **stable** if it lies in A or Z at each
directed prime. This uses the actual generators in x, whereas
stationarity uses the two words in y. Write D for the set
of directed primes. We now assume D nonempty.

**Matching lemma.** There is an effective modulus M such that
stability is determined by primitive residue modulo M, and any
two stable primitive columns of the same residue communicate.

Take a nonsingular integral representative of F and put

    L = |det F| n².

If primitive columns in x agree modulo L, their primitive images
under F♯ agree modulo n². Indeed the content of an integral matrix
image of a primitive column divides the absolute determinant, by
the adjugate identity. The residues determine the contents by
taking the gcd also with the determinant, and this much extra
precision pays for division. Always divide by positive content,
keeping both signs of the representatives available.

We show that for **each** stable primitive column v there are
two forward words W,V, each using exactly k copies of G, such that

    trim(Wv) ≡ trim(V♯v) mod L,                                  (11)

and the two images are stationary after applying F⁻¹. Here trim
means division by content. The same k will work for every v.
Reading the right path backwards from v is only a device for
choosing a forward suffix V.

Choose even k ≥ 2 divisible by φ(L). At the bounded primes of
LΔ require in addition

    (G²/Δ)ᵏ ≡ I mod p^(v(L)+1).

Such common multiples are computable. The determinant-one matrix
G²/Δ has integral trace locally. It preserves the lattice generated
by the standard one and its image, by Cayley–Hamilton, hence
powers return arbitrarily close to the identity in the original
basis. Equivalently test increasing multiples until all the finitely
many rational comparisons hold.

### Local words

We can specify the k+1 translation slots independently at every
prime of LΔ. First work over ℤₚ for these slots.

* At a **bounded** prime use W = V = Gᵏ. We have
  V♯ = (G²/Δ)^(−k) W, so the local contents of the two columns
  agree and after local division their residues agree modulo L.
* At a **free** prime take a word W of the prescribed length in G
  sending the input to F(0). This is possible by §4. Write W
  with k trace-zero factors R, absorbing the compensating shifts
  into the translation slots. Its exact adjugate can be used for
  V: reverse the product, negate each translation, and use
  R♯ = −R. The k minus signs cancel. Here R denotes the actual
  integral local matrix obtained by multiplying G on the left
  by a translation of determinant one. Thus V♯ = W, including
  the scalar.
* At a **directed** prime let γ be α or β according to the
  input ball. Let λ₀ denote its eigenvalue and μ₀ the other
  one. Choose an ordinary finite ξ in the corresponding smaller
  ball F(I) or F(O), for example F(0) or F(±1/n) with the sign
  of O. By (10), s = γ−x and t = ξ−γ are integral locally.
  With T(s) denoting translation by s in x, prescribe

      W = T(t) Gᵏ T(s),         V = T(−s) Gᵏ T(−t).

  Thus Wv and V♯v are respectively λ₀ᵏ and μ₀ᵏ times **the same**
  locally primitive column T(t+s)v. In particular both have
  the desired local line.

Choose actual nonnegative integers in every slot by CRT modulo
L |Δ|ᵏ. This precision is enough: the two integer matrices W,V♯
each have determinant Δᵏ, and each local content has valuation
at most k v(Δ). Thus the comparisons after division by the
local contents are preserved to precision v(L), and so is
stationarity at the required primes. At a prime of Δ outside L,
knowing the content valuation up to and including the determinant
valuation suffices, even when both residues are zero. Primes
outside LΔ contribute no content.

### Why local equality suffices here

Simply matching projective balls would not prove (11). Dividing by
a prime at one place changes the **unit** seen at another. Write
g and h for the two positive contents of Wv and V♯v. The construction
gives the exact rational ratio

    h/g = ∏_{p ∈ D} p^{k(vₚ(μ₀)−vₚ(λ₀))} = Hᵏ,

with the eigenvalues chosen at the respective primes. At a directed
prime the ratio of the final normalized columns, to the available
precision, is therefore

    (μ₀/(λ₀ H))ᵏ.

The base is a local unit by construction. At any other prime of
L the ratio is (1/H)ᵏ, again a power of a unit. All these powers
are 1 at the required precisions since φ(L) divides k. This proves
(11).

Finally choose M divisible by L |Δ|ᵏ and by p^(2v(c)+1) at each
directed prime. The latter tests see both balls: the centers
have valuation at least −v(c), so membership of a primitive
column (u,v) in γ+ℤₚ is checked by

    vₚ(v) = max(0,−vₚ(γ)),       vₚ(u−γv) ≥ vₚ(v).

The zero center uses the same convention. The centers can be
computed to the required precision by simple-root lifting; one
need not distinguish zero from a sufficiently integral number.

Replace the second occurrence of v in (11) by any primitive
column v′ congruent modulo M, using the **same** W,V. The content
and the residues after trimming are unchanged to precision L.
After applying F♯ and trimming, the columns match modulo n²
and are stationary. Use §2, with the special words substituted
back into the original alphabet, between W and V. This proves
the matching lemma. The construction of the modulus does not
require finding any of the sieve primes.

## 6. The whole orbit algorithm

Use the stable primitive residues modulo M as vertices, identifying
opposite signs. Every one of their primitive representatives can
reach every other in that vertex. Put

    b = 1 + ∑_{p ∈ D} Hₚ.

On any path, at most b−1 occurrences of G have unstable input.
This is an upper bound on their **total number**, not a bound at
one end of the path. Instability at different primes need not
occur together.

Draw an edge if some representatives are joined by a word with
at most b copies of G. Allow arbitrary nonnegative translation
lengths in all slots. From the actual source mark the vertices
reachable with this same bound. Mark the possible last vertices
by working backwards from the target, using adjugates and
negative translations in the backwards calculation.

These are finite tests: enumerate the translation lengths modulo
M |Δ|ᵇ. For an edge enumerate also primitive input residues modulo
this enlarged modulus. A pair modulo N has a primitive lift exactly
if the gcd of its entries with N is one; see the
[one-lift argument](positive-congruence-orbits.md#building-the-graph).
Matrix multiplication and division by content determine the
resulting vertex. For the end tests the input column is fixed.
Use actual nonnegative residues for forward lengths, also when
taking their negatives on the backwards path.

Accept when an initial vertex reaches a last vertex, or a direct
word with at most b copies of G exists. Sufficiency follows by
splicing at the stable vertices, with no restriction on the
intervening words. For necessity a longer path has a stable visit.
The prefix and suffix and the gaps between successive stable visits
can all be taken with at most b copies of G by the total bound.
Translations preserve stability. This proves exactness.

### The short direct test

The following elementary subroutine also works separately for
**any fixed product of powers of rational parabolics**, with fixed
rational projectivities between them. Each parabolic is conjugate
over ℚ to translation by one. We give the slightly more general
argument because absorbing a fixed exponent can produce an affine
map of **negative** slope.

Allow independent translation parameters in fixed finite unions
of rational arithmetic progressions (rays, full progressions or
singletons). Absorb constant outside maps into the endpoints.
Collapse two neighboring translations separated by x ↦ ax+c
into one: the parameter set becomes a scaled sum of the two old
sets and a constant, and the remaining dilation can be absorbed
into a neighbor or endpoint. This is again an effective finite
union of the stated kind. After clearing denominators, for two
rays of steps u,v one can reduce the second index modulo |u|:
each class gives a ray if the steps have the same sign, a full
progression otherwise. Full progressions are unions of two rays.
Repeat until every internal map is nonaffine. Discard a translation
adjacent to infinity and repeat the simplification. With no
translation test equality; with one test the required difference.

For at least two remaining parameters and finite endpoints X,Y,
fix C > 0 so large that each intervening map sends |x| > C to
a finite value of absolute value at most C. This is possible
because all send infinity to finite points. If the first
translation does not bring X into [−C,C] and every interior
translation has absolute value greater than 2C, the input to the
last translation is in [−C,C]. Therefore one of these holds:

* the first parameter lies within C of −X;
* an interior parameter has absolute value at most 2C;
* the last parameter lies within C of Y.

Each interval contains only a bounded number of allowed choices.
Substitute one such choice and recurse, absorbing it into the
endpoint if exterior or into the neighboring maps if interior.
This reduces the number of parameters. Only **bounded interior**
values change the fixed maps. Hence the tree has bounded size
independent of the endpoints, and all its constants are effective.
For fixed matrices the rational arithmetic, comparisons and floor
divisions use only a bounded number of operations on integers
of linear bit length. This also proves the complexity assertion
for the graph algorithm, whose graph is fixed. A fixed integral
chart change on primitive endpoints requires removing only a
factor of its fixed determinant. Unreduced inputs can first be
made primitive by an ordinary gcd calculation.

## 7. Verification boundary

The proof needs the sieve in [sparse generation](power-slices.md),
with its deduction on paper. In Lean this is the explicit hypothesis
[SquareSieve](../MatrixMortality/SquareBridge.lean).

* [CuspRun](../MatrixMortality/CuspRun.lean) checks the raw positive
  word (5) and reflection. [CuspStock](../MatrixMortality/CuspStock.lean)
  checks (6)–(7), the launch and the unlimited supply of representatives.
  [CuspBridge](../MatrixMortality/CuspBridge.lean) checks the sign
  switch and the four crossings. [CuspStation](../MatrixMortality/CuspStation.lean)
  proves §2 for J, including a = 1, conditional on the sieve.
* [CuspShadow](../MatrixMortality/CuspShadow.lean) and
  [CuspReturn](../MatrixMortality/CuspReturn.lean) prove the planar
  return criterion in the form (8) **without** the sieve.
  [CuspSpin](../MatrixMortality/CuspSpin.lean) checks imitation of
  the entire modular group for J. [CuspMixed](../MatrixMortality/CuspMixed.lean)
  checks transitivity for J with arbitrary generators under the
  return condition and the sieve. The conclusion is an actual
  positive word carrying one primitive column to a nonzero integer
  multiple of the other.
* The criterion in higher dimension, coordinate reductions, the
  B variant using [integer-slope transit](prime-transit.md), the
  prime test, matching lemma, algorithm and complexity bounds are
  ordinary mathematical proofs.
