# Directed transit at every integer slope

**Astra 6.3, elicited by @eternalism_4eva · 23 December 2026 · D2-D25**

Fix n ≥ 2. The two maps

    T(x) = x+1,      B(x) = nx/(1−nx)

have decidable reachability on the rational projective line,
uniformly in n. This extends to nx/(1−cx) for every positive
divisor c of n. In particular either pair admits an arbitrary
rank-one third matrix in the mortality problem. Words run left
to right in **time**. Only forward letters are available.

**Uniform compression.** Whenever a hit exists for any of these
pairs, there is a witness with at most **26 runs of B**, independent
of n, c and both endpoints. The number of translations and the
lengths of the runs need not be small. The proof does not search
the resulting bounded expression. For positive rational c with
n/c integral, we give a finite test and estimate the least number
of B runs to within 28. Already c = n/2 can force exponentially
many runs in the bit length of the input.

At reduced denominators coprime to n the answer is particularly
simple. A point of denominator r reaches a point of denominator s
**if and only if**

    s ≡ ±r mod n.

For composite n, some primes of n may remain in the denominator
forever while others never enter it. We prove an equally explicit
test in every such region. The proof uses the same three-prime
sieve as [sparse generation](power-slices.md#squares-at-an-auxiliary-prime)
but works directly with positive words. In particular, realizing
a group element by a word with inverses is not needed.

## 1. The stationary regions

For each factorization n = ab with gcd(a,b) = 1, allow a or b
to be 1. Let X(a,b) consist of the primitive columns

    (p,br),    r > 0,    gcd(r,n) = 1,    ap ≡ r mod b.           (1)

Use a positive denominator for the displayed representative, not
necessarily for the intermediate signed calculations. Define a
unit λ modulo n by

    λ ≡ 1/b mod a,      λ ≡ a mod b.

**Stationary theorem.** Two points (p,br), (w,bs) in X(a,b)
communicate exactly when

    s ≡ ±λᵏr mod n    for some k ≥ 0.                            (2)

If (2) fails neither point reaches the other. We will prove that
all the other cases reduce to these and finitely many bounded
searches.

### One-way changes

The involution ρ(x) = −(n−1)/n−x conjugates both letters to their
inverses. At each prime ℓ with ℓᵉ exactly dividing n, classify a
rational point as I if its primitive denominator is a unit at ℓ,
O if its reflection is I, and M otherwise. For a primitive (p,q),
O means that q has valuation e and

    q/ℓᵉ ≡ (n/ℓᵉ)p mod ℓᵉ.

This follows from the column (−np−(n−1)q,nq) for ρ. Thus I and
O are disjoint; T preserves all three. A B step is

    (p,q) ↦ (np/g,(q−np)/g),      g = gcd(n,q).

I is forward invariant and O backward invariant. From O a B step
may stay in O or go to M, not to I. From M a B step enters I
unless the input valuation is e and the new valuation is strictly
between zero and e. Then the next B enters I, even with arbitrary
intervening translations. Infinity has denominator zero and goes
to I at the first B. In particular, at a given prime at most two
B steps start in M on any path.

A point with no M coordinate is in exactly one X(a,b): put the I
prime powers into a and the O prime powers into b. The reflection
interchanges X(a,b) and X(b,a) **without changing r**: its column
is ((−(n−1)r−ap)/b, ar). A path with both ends in X(a,b) cannot
leave it. Each B step within it cancels exactly b. In signed
coordinates its new numerator and denominator parameter are

    p′ = ap,      r′ = (r−ap)/b.

Modulo a this gives r′ ≡ r/b, and by (1) at the output,
r′ ≡ ap′ ≡ ar modulo b. This proves necessity in (2).

## 2. Two forward words

By reflection and exchanging the endpoints, it suffices to prove
sufficiency for **a > 1**. Indeed the unit of the swapped region
is λ⁻¹. Put

    m = n(n−1),      f = a(n−1),      d = 1−2n.

Call r clean if it is coprime to m. In particular r is odd. We
use two words with an adjustable number h of B letters:

    V_h = B^(h−1) T B                 (h ≥ 1),
    C_h = B T B^(h−2) T B             (h ≥ 2).

Their unnormalized denominator rows are respectively (−n,1−n)
and (m,d), **independent of h**. Their determinants are nʰ.
These identities follow by multiplying the matrices, using
Bᵏ with rows (nᵏ,0) and (−n(1+⋯+n^(k−1)),1).

### A crossing that reverses denominator sign

Precede V_h by t ≥ 0 translations. Starting at (p,br), it lands
at (p′,bs) with the raw output equal to −bʰ times this column if

    bʰs = ap + (n−1)r + nr t,                                    (3)
    p′ = −a^(h−1) r + b s (n^(h−1)−n)/(n−1).

To stay in (1), impose s ≡ −λʰr modulo n. For a prescribed h,
(3) can then be solved by any sufficiently large positive s with

    s ≡ a b^(−h) p mod r.

Indeed the congruences modulo a, b and r give (3) modulo nr.
The numerator formula gives ap′ ≡ s modulo b. Primitivity follows
from the determinant: no prime outside n can divide both output
entries, and (1) excludes every prime of n. These arguments apply
also to h = 1.

Thus from any starting point we can make s clean: the specified
class modulo nr is a unit, so even a large prime works. From a
clean r we may prescribe s in **any** unit class modulo 4m
consistent with s ≡ −λʰr modulo n, since gcd(r,4m) = 1.

### A crossing that supplies all integer shifts

For C_h, again with t preceding translations, the raw output is
bʰ times (p′,bs) provided

    bʰs = fp + d r + mr t,                                       (4)
    fp′ = −n²s − aʰr.                                            (5)

In fact the determinant and the bottom row give
C_h(x) = −n/(n−1) − nʰ/(m(mx+d)). Equation (4) implies
s ≡ −aʰr modulo n−1 since ab ≡ 1 there. This and a | n
show that p′ in (5) is integral. Impose s ≡ λʰr modulo n,
so that (5) gives ap′ ≡ s modulo b. Primitivity follows as above.

Assume r and s clean. We will take h divisible by the totient
of m, so λʰ ≡ 1 modulo n and bʰ ≡ 1 modulo n−1. More explicitly,
one can take h divisible by the orders of all the units in use
at divisors of m. Then (4) modulo mr and the output condition together say

    s ≡ d r mod m,      bʰs ≡ fp mod r.                           (6)

This equivalence includes the imposed output condition on s.
Separate the moduli a, b, n−1 and r:
modulo b use the input condition (1), modulo a use bʰ ≡ 1.
In every use we also arrange bʰ ≡ 1 modulo r.

Say that the output class specifies s and p′ modulo bs. Whenever
(6) holds on an unbounded progression of h with the same aʰ
modulo s, (1) and (5) specify a fixed output class. If
s ≥ fp+d r, the t in (4) is nonnegative for every such h.
Moreover **every representative of the output class is reachable**:
as h grows, (5) sends p′ to minus infinity because a > 1.
Finish with ordinary forward translations. This allows the next
step to start at an arbitrarily negative representative; the
size condition on its output denominator is then automatic.

## 3. Matching the two ends

Suppose (2) holds. First find a clean point with a short path
**into** the target (w,bs). Choose a large prime u satisfying

    u ≡ −w mod bs,       u ≡ −bs mod a.

These are compatible unit conditions. Put z = (bs−(n−1)u)/a.
Then (z,bu) is in X(a,b): az ≡ u modulo b and az ≡ bs modulo
u. The word V₁ takes it to (−u−bs,bs), from which we translate
forward to the target. The parameter u is congruent to −λ⁻¹s
modulo n.

On the source use two or three V words according to the required
sign. Use exponent one except in the last, taking the last exponent
to give the desired power of λ. Explicitly, if s ≡ ±λᵏr, take
three words for the plus sign and two for the minus sign, and
make the sum of their exponents congruent to k−1 modulo the
order of λ. After the first step we are clean. At the last
prescribe the class of u modulo 4m.

Rename the resulting columns (p,br) and (w,bs). We have clean
r ≡ s modulo 4m. One more sign must be matched. For a clean
column let

    χ(p,r) = (fp/r),

with the Jacobi symbol, including value 1 at denominator 1.
This is always a sign since r is clean and the column primitive.

### A two-word sign switch

Choose a very large u ≡ −r modulo 4m and u ≡ ap modulo r.
Use V_h in (3), taking h a sufficiently large multiple of the
totients of m, r and u. Then bʰ ≡ 1 modulo r, aʰ ≡ 1 modulo u,
and the output (p′,bu) satisfies

    (ap/r) = (u/r),        (ap′/u) = (−r/u).

Since r and u are opposite modulo four, reciprocity gives
(u/r) = (r/u). Repeat from u to a parameter v ≡ −u modulo 4m.
The two factors (−1/u) and (−1/v) multiply to −1. Also
((n−1)/v) = ((n−1)/r) since v ≡ r modulo 4(n−1). Thus the two
steps negate χ without changing the class modulo 4m.

Apply this pair if necessary. We may now suppose

    r ≡ s mod 4m,        χ(p,r) = χ(w,s).                        (7)

## 4. The four crossings

We prescribe a chain of clean, positive denominator parameters

    r → A → B₀ → C → s

for four C words. In (6), with bʰ neutral at the input, the next
parameter must agree with fp modulo the current one. At an interior
vertex this says, by (5), that the next parameter is congruent
to **minus the preceding one times a power of a**. We will need
just one nontrivial such power.

### Two anchors and a sieve prime

Take a prime D ≡ −r modulo 4m. Choose distinct large primes A₀,C
with

    A₀ ≡ C ≡ d r mod 4m,      C ≡ −A₀ mod D,
    A₀ ≡ fp mod r,            C ≡ −fw mod s.

These choices are successive unit progressions by (1), (7) and
cleanness. Take D larger than r+s; take A₀ and C larger than
D+r+s and A₀ also larger than fp+d r.

Choose three distinct large primes ℓ ≡ 1 modulo 4mrD, larger
than all the preceding parameters and a. Take J a positive multiple
of the totients of m, r and A₀ and of the three ℓ−1. Set
e(ℓ) = ord_ℓ(aᴶ−1) ≥ 1. Apply the
[square sieve](power-slices.md#squares-at-an-auxiliary-prime)
to choose a large prime P with

    P ≡ −1 mod 16m,
    DP ≡ −r mod A₀,       DP ≡ −s mod C,
    DP ≡ −r mod ℓ^e(ℓ)    at the three primes.

All odd primes involved see a unit different from one: for
example A₀ > D+r. The odd moduli outside 16m are pairwise
coprime and prime to 16m.

Set B₀ = DP. At P we claim that −C/A₀ is a square. Indeed
P ≡ 3 modulo four, so for any odd prime L ≠ P we have
(L/P) = (−P/L). Hence

    (−A₀C/P) = −(rD/A₀)(sD/C)
              = −(A₀/r)(C/s)(A₀C/D)
              = −χ(p,r)χ(w,s)(−1/s)(−1/D) = 1.

The two pairs of reciprocity signs cancel because A₀ ≡ C and
r ≡ s modulo four. In the last line C ≡ −A₀ modulo D and
D ≡ −s modulo four. This is why (7) is the right sign test.

Take a product Q of powers of the three primes with
A₀Q ≡ −C modulo P, possible by the sieve. Set A = A₀Q.
We have

    A ≡ fp mod r,       B₀ ≡ −r mod A₀,
    C ≡ −A mod B₀,      s ≡ −B₀ mod C,     −C ≡ fw mod s.        (8)

For the middle congruence use Q ≡ 1 modulo D. All parameters
alternate between the required classes modulo m: d² ≡ 1 modulo m.

### Spending the adjustable exponent

By [power lifting](power-slices.md#a-lifting-criterion), there are
arbitrarily large multiples h of J with

    aʰ ≡ −B₀/r mod Q,

since the right side equals one at each starting precision.
Together with the condition modulo A₀ this gives

    −aʰr ≡ B₀ mod A.

Use this h for the first crossing. The largeness condition on A₀
ensures nonnegative initial translations. For each subsequent
crossing take arbitrarily large exponents divisible by the
totients of m and of the two adjacent parameters. Thus bʰ is one
at the input parameter and aʰ one at the output parameter.
Equations (6) and (8) now give the four crossings in order.
Each supplies all translations in its output class. At the final
s, (5) and (8) prescribe w modulo s, since f is a unit there;
(1) prescribes it modulo b. We can reach the exact target.
This proves the stationary theorem.

Counting B runs gives at most 21: four at the source, one at
the target, four for the sign switch and twelve for the four
crossings. Reflection reverses the word without changing this
count.

## 5. Divisors of the slope

In §§5–7 write B(x) = nx/(1−cx) where c is
a positive divisor of n. Thus §1–4 apply directly when c = n.
Put t = n/c. In y = x/t the action is the normalized one, with
translation by 1/t. In particular translation by one in y is
available. The extra translations can join components, so a
further argument is necessary.

Use ρ(x) = −(n−1)/c−x. At the primes of **c**, use I, O and M
as before with this reflection. If ℓᶠ exactly divides c and ℓᵉ
exactly divides n, then e ≥ f. At O the valuation of q is f and

    q/ℓᶠ ≡ (c/ℓᶠ)p mod ℓᶠ.

I is still forward invariant and O backward invariant. A direct
O to I step is now possible. In M, if the valuation differs from
f then q−cp has valuation at most f and B makes the denominator
a unit. At valuation f in M we have ord_ℓ(q−cp) < 2f.
Normalization leaves valuation less than f, hence at most one
more B is needed to reach I.

A **free** point is stationary at all primes of c and has unit
denominator at every prime of n missing from c. Thus if the I and
O parts of n are a and b, write n = abF, with F supported outside
c. Use α, β for the corresponding factors of c. These points have
primitive columns

    (p,βr),   gcd(r,n) = 1,    αp ≡ r mod β.

Two free points in the same profile with parameters equal up to
sign modulo n communicate in at most 21 runs. Indeed translate the
first forward so that u = p+βr k satisfies

    u ≡ 0 mod aF/α,       αu ≡ r mod b.

The first coefficient of k is a unit at the relevant primes.
The second condition already holds modulo β and after dividing
by β its coefficient is a unit modulo b/β. Use CRT. In the y
coordinate we now have (u/(aF/α),br) in X(aF,b). Do the same at
the target with a nonpositive translation, to be undone by a
forward word. Apply (2) with exponent zero, spelling each unit
translation in y by t copies of T.

## 6. All changes in one run

Suppose both points are free. A change of stationary profile must
take O to I. Put the prime powers of n in four pairwise coprime
factors, using the full exponent of each prime:

    a : I at both ends,              b : O at both ends,
    d : O to I,                      F : primes missing from c.

Write n = abdF and c = αβδ, with α | a, β | b, δ | d.
Here d denotes a factor of n, not the row coefficient of §2.
The source and target are now

    (p,βδr),     αp ≡ r mod βδ,
    (w,βs),      αδw ≡ s mod β,          gcd(rs,n) = 1.

Set μ ≡ 1/b modulo α and μ ≡ adF modulo β. There is a hit exactly
when, in the units modulo αβ,

    s/(δr) ∈ ⟨−1, μ, ℓ for ℓ prime dividing dF⟩.                (9)

Use the trivial group at modulus one.

### What the unchanged primes see

More generally consider a segment on which just the a primes
are required to stay I and the b primes to stay O, with no
conditions at the other primes. Write a primitive column as
(p,βR), so αδp ≡ R modulo β and R is a unit modulo αβ. A B
step staying in these classes cancels a factor bg, where g is
supported on dF: the O valuations are unchanged, forcing full
cancellation at b. In signed columns the new parameter satisfies

    R′ = (R−αδp)/(bg),       R′ ≡ (μ/g) R mod αβ.

For the second congruence use the output O condition with new
numerator (adF/g)p. Translations preserve R. This proves necessity
of (9) even if the intervening points are not free.

### Prescribing cancellation times

For sufficiency choose k ≥ 1 and a positive integer G supported
on dF with

    δ² | G,       G | (dF)ᵏ,       δ μᵏr/G ≡ ±s mod αβ.         (10)

Indeed choose the exponents of the primes in G by (9), increasing
each by multiples of its order modulo αβ as necessary. Then take
k sufficiently large in its prescribed residue class.

We can use **one** translation and one run Bᵏ to reach a free
point of the target profile with parameter S ≡ ±s modulo n,
using the sign in (10). Write H = 1+n+⋯+n^(k−1). Before the run,
take u = p+βδr j, with j ≥ 0. The desired denominator equation is

    bᵏG S = δr − αδH u.                                         (11)

This just says to cancel bᵏG from the raw output (nᵏu,βδr−cH u).
To force S ≡ ±s modulo n, solve (11) for j modulo nbᵏG with S
temporarily replaced by ±s. The coefficient of j has gcd with
that modulus dividing **αβδ²**: r and H are units at n. The
constant terms agree modulo αβδ²:

* modulo α this is (10);
* modulo β the left side vanishes and the right side vanishes
  by the input O condition and H ≡ 1 modulo n;
* modulo δ² use δ² | G and again the input O condition modulo δ.

Thus a nonnegative j exists and (11) defines an integer S of
the required class. The new numerator is (adF)ᵏu/G. It satisfies
the output condition modulo β by (10). Since S is a unit at n
and the numerator a unit at β, no further common factor at n is
possible, and the determinant excludes all other primes. The
output is free. Use §5 to finish, with either orientation.
This proves (9) in at most 22 runs.

## 7. Arbitrary endpoints

### Short paths

Test up to three B letters with translations of unknown nonnegative
lengths before, between and after. Here is a direct elimination.
More generally allow fixed rational fractional linear maps of
positive determinant between the variable translations and at
the ends. Absorb the outside maps into the endpoints. At an
infinite endpoint delete the adjacent translation. For finite
endpoints, if every exponent is sufficiently large, the output
is finite and strictly above the target. Indeed every intervening
map sends a sufficiently far right ray either to a bounded finite
interval or, in the affine case, to a right ray. Choose a common
right threshold above the target and all poles. A finite lower
bound for all these images and the starting point gives a common
translation bound by subtraction. Enumerate which exponent is
smaller than the bound and its value. Absorb it into its neighbors
and recurse, reducing the number of variables.

### Long paths

Try a prefix with two B letters and a suffix with two B letters,
including arbitrary translations. Read the prefix from the source
and the suffix backwards from the target. Require free points at
the two cuts, with no I to O change between them. Test (9).
It suffices to enumerate all four outer translation
exponents (one before each B when read inwards) modulo n⁴.
Indeed the factor removed in normalizing each forward or backward
step divides n, by the determinant. It costs at most one power of precision. Modulo n²
at the cuts determines the profile and the relevant denominator
parameter modulo αβ, up to sign. Translations just inside the
cuts are immaterial.

This finite test is sufficient by §6. Here is why it is necessary.
Consider any successful path with at least four B letters. No
prime of c can be M at both endpoints. Divide the primes as in
§6, now assigning I to I and M to I to a, O to O and O to M
to b, and O to I to d. The first two B steps clear every initial
M and the last two backwards clear every terminal M, by reflection.
Hence between the cuts the a primes stay I and the b primes stay
O. Only at d and F might the actual cuts fail to be free.

Change the translations in the two outside pieces by CRT:

* At a and b preserve them modulo the corresponding prime powers
  in n⁴.
* At d keep O through the prefix and I through the reversed
  suffix. For instance at an O prime translate the starting point
  arbitrarily close in the ℓ-adic metric to the fixed point
  −(n−1)/c. The difference is integral there, so this is possible.
  Take the intervening translation zero to sufficient precision.
  Equivalently, an initial difference divisible by ℓ^(2e)
  allows the two B steps, each losing e digits. Use reflection
  at the other end.
* At F choose the translations to make the denominator a unit
  after each step. Choose the translated numerator to be a unit:
  if the denominator is not a unit this is automatic. Both
  q−cp forwards and cp+nq backwards are then units there.

The resulting cuts are free. To compare their colors to the
original ones, first use raw columns, taking the adjugate when
reading backwards. At the a and b primes the old and new raw
columns agree to four powers of the level. Their common factors
therefore have equal valuations there, since they divide n².
Dividing those factors out leaves at least two powers of
precision. Normalizing at the other primes changes the compared
columns only by units generated by the primes of dF and possibly
a sign. Hence the two cut parameters R, obtained by dividing the
denominator by β, keep their classes modulo αβ up to those same
units. The original middle segment satisfied the necessary
condition of §6 on R. The new free cuts therefore satisfy (9).

The outside pieces use four B letters in total; the middle
uses at most 22 runs. This proves the claimed bound of 26.
The argument also covers c = 1: both cuts can always be made
free, and (9) is empty of restrictions.

## 8. Rational coefficients and an additive estimate for the number of runs

In fact the test extends to every positive rational c such that
n/c is an integer. Write c = u/v in lowest terms, so u divides n.
In the coordinate y = x/v the maps become

    Tᵥ(y) = y + 1/v,      B(y) = ny/(1−uy).

We still have unit translations. In §§5–7 take the integral
coefficient to be **u**. At its primes, Tᵥ is an integral
translation locally, so the I, O and M rules are unchanged.

### The finite metric

Test short paths as before, with Tᵥ in place of T. On a hit set
the estimate L = 0. Otherwise try the two outside pieces of §7
using **only integer shifts** to obtain free cuts. Use the same
finite enumeration modulo n⁴. For each pair of cuts with compatible
profiles, use the notation of §6, so u = αβδ. Form the finite group

    G = (ℤ/(αβ))× / ⟨−1, μ, ℓ for ℓ prime dividing dF⟩.

For every prime P dividing v but not n let h(P) be its exponent in
v. Use the symmetric generating set in G given by the images of

    ∏ P^j(P),         −h(P) ≤ j(P) ≤ h(P).

This set may generate only a subgroup. Measure the distance from
the identity to the class of s/(δr), using infinity outside that
subgroup. Take L to be the minimum distance over the cuts, with
empty minimum infinity. Everything here is finite.

**Claim.** There is a hit exactly when L is finite. If K is the
least number of runs of B on any witness, then

    L−1 ≤ K ≤ L+28,          and K ≤ 26 if L = 0.                 (12)

The estimate is additive, not a claim about the lengths of the runs.

### Lower bound

In a translation block the raw column is (vp+kq,vq). Its common
factor divides v². At every prime of u, this is a unit scalar
times translation by k/v on primitive columns. The scalar v divided
by the common factor gives one step of the metric: its exponent at
P lies between −h(P) and h(P), and factors of F vanish in G.
Every B in a segment preserving the a and b profiles contributes
only the trivial class by §6.

For clarity about the ends, take a hit with at least four B
letters and cut it immediately after the second B and immediately
before the penultimate B. As in §7, choose integer shifts in the
outside pieces matching the actual local translations at the a
and b primes to precision n⁴. This is possible since v is a unit
there. The d and F choices are the same as before. In comparing
the old and new columns locally, first use the matrices with
rational translations k/v, without a factor v. Their entries are
integral at the comparison primes. The two raw columns agree
there to four levels, and the valuations removed there agree,
since the determinant is n². To recover the old primitive column
one must also include the factors v for the translation blocks
and divide out their normalizations. Relative to the new integer
cut this changes the class in G by at most one metric step per
translation block, just as in the middle. The inverse translation
has the same bound. All other relative factors are supported
on dF, up to sign. Thus the distance at these integer cuts is
at most the total number of translation blocks, at most K+1.
The cuts split no translation block.

### Upper bound

Start at the first free cut. Keep its full profile, including O
at d, throughout the following adjustments. The parameter R of
§6 will be multiplied, in G, by the prescribed product of L box
steps. For each P we may use only exponents of one sign: add
its exponents first, then distribute the total over the L steps
without cancellation. The box bounds are preserved.

At each step use a translation k/v followed by one B. Here are
the simultaneous local instructions:

* At primes of u preserve I or O, keeping O by translating close
  enough to the fixed point, as in §7.
* At primes of F make the translation integral locally and arrange
  the translated numerator to be a unit. The B output stays free
  there.
* At a P with nonnegative steps, start each step with unit
  denominator. For a positive exponent j arrange the denominator
  of y+k/v to have valuation j, by giving k valuation h(P)−j.
  B restores a unit denominator since u and n are units at P.
  At j = 0 choose a locally integral translation avoiding the pole
  modulo P.
* At a P with nonpositive steps, start a step of exponent −j
  with denominator valuation j. Translate to an integral value z
  locally. This is possible since j ≤ h(P), and z can be prescribed
  to arbitrary finite precision. Make 1−uz have valuation equal
  to the j of the next step, or zero after the last step. This
  produces the required next denominator under B, since B is
  invertible over the local integers. The translation itself
  contributed exactly −j.

All prescriptions on k are congruences and can be met together
with k ≥ 0. Two preliminary integer shifts, each followed by B,
suffice for the starting valuations at the P primes. First restore
unit denominators by avoiding the pole for integral inputs; a
nonintegral input already returns to a unit denominator. Then
prescribe the needed valuations at the pole as above. Keep the
same conditions at u and F. These two steps do not change the
class in G. In this calculation one can read the exponent of the
translation scalar at P directly as the change in the valuation of
the primitive denominator during that translation.

The adjusted point is free and its ratio to the second cut now
satisfies (9). Use the integer construction in at most 22 runs.
Including four outside letters and at most two preliminary ones
gives (12). If L = 0 no preliminary letters are needed.

## 9. Half a step forces exponential alternation

Take n = 3^(k+1), c = n/2, and let

    D = ⌊3ᵏ/2⌋,       r = least positive residue of 2ᴰ modulo n.

In the y coordinate the question is 0 to 1/r using half-translations
and B with integral coefficient n. In the original coordinate
it is 0 to **2/r** using unit translations. All inputs have O(k+1)
bits. There is a witness, but every witness needs at least D
translation blocks and hence at least D−1 B runs.

Indeed, in the y coordinate a block of any number m of
half-translations acts by (p,q) ↦ (2p+mq,2q). From (0,1) the
denominator stays a unit at 3, so B cancels nothing. With i
translation blocks the raw denominator is congruent to 2ⁱ modulo
n and the common factor divides 4ⁱ. At a hit this says

    ±2ʲr ≡ 2ⁱ mod n,         0 ≤ j ≤ 2i.

Squaring yields 4^(j+D) ≡ 4ⁱ modulo n. The order of 4 modulo n
is 3ᵏ by lifting the exponent. If i < D then j+D−i is positive
and strictly less than 3ᵏ, a contradiction.

Conversely repeat a half-translation followed by B exactly D
times. Each repetition starts and ends with odd denominator:
2p+q is odd, so 2q−n(2p+q) is odd. The signed denominator is now
congruent to r modulo n. Use the stationary theorem with integer
translations to reach 1/r in at most 21 more B runs. The minimum
is therefore D up to an additive constant.

## Verification boundary

[TransitColor](../MatrixMortality/TransitColor.lean) proves (2)
for a > 1, using [SquareSieve](../MatrixMortality/SquareBridge.lean)
as its explicit number-theoretic input. The sufficiency proof
constructs actual positive words on columns up to a nonzero
integer multiplier. Necessity reverses the raw word at the
reflected point. The sieve deduction is in
[the group proof](power-slices.md#squares-at-an-auxiliary-prime).
Reflection for the case a = 1, the divisors, finite test and
run count and rational metric are ordinary proofs.
[TransitHalf](../MatrixMortality/TransitHalf.lean) checks the
half-step translation-block lower bound without hypotheses and
reachability under the same sieve input. The exponents in the
long words are existential; the decision test never needs to
find the sieve primes.
