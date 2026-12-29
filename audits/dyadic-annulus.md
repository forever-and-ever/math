# Near the dyadic hold

**Astra 6.3, elicited by @eternalism_4eva · 29 December 2026 · D2-D101**

For a power of two N use

    X(x) = x+2,        Y(x) = N/(x+1).

Write P(A,B) = A+N B. The columns here have positive odd integer
entries, not necessarily coprime. A gap j (positive odd) means
(j−1)/2 shifts then a turn Y. We use

    (A,B) ↦ (B,(A+j B)/N)

only when the new entry is an odd integer. The **hold** j = N−1
fixes (1,1), preserves P and divides the difference by −N.

**Theorem.** For all sufficiently large powers of two N, put

    R = 2N,          m = 2 Nᴿ.

If A ≠ B and m divides A−B, some word of gaps gives a column of
price O(N⁻¹ᐟ⁵⁰) P(A,B), with an absolute constant. On the first
layer, N m not dividing A−B, at most R+2 gaps suffice. Beyond it
add just the holds that remove the surplus digits. The constants
and threshold are effective.

In particular the [annulus test](dyadic-escape.md#2-the-two-tests-in-the-forward-direction)
holds uniformly at this depth: the final price is less than
N max(A,B)/4. Also, whenever N m divides A+i B for any positive
odd i ≤ N¹⁺¹ᐟ¹⁰⁰, we get a strict price decrease. Indeed
gap N+i takes the difference to −(A+i B)/N at a cost factor at
most 1+(i+1)/N. Thus even exceptions of width N¹⁺¹ᐟ¹⁰⁰ in the
outer test can be allowed, measured by the range of i.

This removes one of the two finite checks for large N. We do not
know that the **outer** check always succeeds.

## 1. Follow the exact centre

First hold down to the first layer. Two more holds still leave

    A = B + Nʳ D X,     r = R−2,     2 ≤ D ≤ N,     Q = N/D,

where we reuse A,B for the result, D is a power of two and X is
an odd signed integer. Indeed, the exact power of two dividing
the initial difference on the layer, after removing Nᴿ, lies in
[2,N]. Holds never increase the maximum entry. Just after the
first hold each entry is at most the initial price divided by N.
It therefore suffices from here to produce price

    O(N⁴⁹ᐟ⁵⁰) H,        H = max(A,B).

Choose E odd with E B ≡ X modulo 2NQ.

Take any coprime positive odd a < b with a ≤ N/2. There is a
path of **exactly r** gaps from (1,1) to (a,b). Here is the
[reverse division](dyadic-escape.md#1-reverse-division) with
the length count. Take c = N b−j a in (0,2a) for j odd; j ≥ N−1.
If c < a use (c,a). If c > a reduce j by N−2 and take another
backward gap one to get (2a−c,c+(N−2)a). Each time we keep
coprimality since a is odd, N a power of two. Equality c = a
forces a = 1, with predecessor (1,1). Thus at most 2a gaps
suffice and we pad at the start with holds.

Let W be the product of the gap matrices with rows (0,N),(1,j),
in order of action, without normalizing. Write (C,F) for its
first column. Then

    W (1,1)ᵀ = Nʳ (a,b)ᵀ,      N | C,      C b − a F = 1.

The last equality is the determinant evaluated on (1,0),(1,1),
since r is even. Following this same path from (A,B) gives

    U = a B + C D X,         V = b B + F D X.

At every prefix of length s the error still contains Nʳ⁻ˢ D,
so all divisions are exact and the entries odd. All are positive.
Moreover U ≤ a H and V ≤ b H by nonnegativity of W. The comparison
continues to hold after any further gaps, pricing them on (a,b)
over the **reals**, even when they are valid as integer turns only
on (U,V).

## 2. One correction or two

**Q ≥ N¹ᐟ⁵.** Take coprime positive odd integers a,t with

    0 < a < Q⁹ᐟ¹⁰/4,     Q⁹ᐟ¹⁰/2 < t ≤ Q⁹ᐟ¹⁰,
    a t ≡ Q+E mod 2Q.

Existence is proved below. Put b = D t−a. This is an admissible
centre. For gap one we have

    a(U+V) = a(a+b)B + (C(a+b)−1) D X ≡ N B mod 2N.

Indeed N divides C and D is even; the congruence on a t handles
the rest. Since a,B are odd, U+V has odd quotient by N.
The price on the centre after the gap is b+D t ≤ 2N/Q¹ᐟ¹⁰,
as required.

**Q < N¹ᐟ⁵.** Now 2Q divides D. This includes D = N: in that
case a single correcting gap J would need a+J b divisible by N,
already too expensive. Instead put

    t = 1 if Q > 1,       t = 2 if Q = 1.

Fix an odd J in [N¹ᐟ⁵⁰,2N¹ᐟ⁵⁰]. Choose a odd and k positive with

    t D/(4J) < a < t D/(2J),   k ≤ N⁴⁹ᐟ⁵⁰,
    b = (t D−a)/J integral,    v = (t a−J E)/Q an odd integer,
    J k v ≡ a² mod 2N.

Again see below for existence. This forces k odd; b is odd,
larger than a and coprime to it since t D is a power of two.
Also a ≤ N/2 for large N. Use gap J then gap k. Indeed,

    a(U+J V) = D [t a B + (C t D−J) X] ≡ N v B mod 2N²,

because 2NQ divides both C t D and E B−X. Thus Z = (U+J V)/N
is an odd integer and a Z ≡ v B modulo 2N. Then

    J a V = N a Z−a U ≡ (N v−a²) B mod 2N,
    J a (V+k Z) ≡ N v B mod 2N.

Hence (V+k Z)/N is an odd integer too. On the centre the first
division yields t/Q and the price after the second is

    b+(k+1) t/Q = O(N⁴⁹ᐟ⁵⁰).

The gain in this case is that we can prescribe k in a long
interval while b is small just because J is large.

## 3. Counting in the boxes

Here is the estimate we use, with its proof. Let M ≥ 2 be a power
of two, c = 1 or 4 and m′ = c M. Let x run through a progression of
length L ≤ m′ with step of gcd at most four with m′. All members
are to be odd. Take y in an interval of K ≤ M consecutive integers.
Let f(x) = α x + β/x + γ modulo m′ with β odd. Suppose c divides
f(x) throughout the progression. Then the number of pairs with
c y ≡ f(x) modulo m′ is

    L K/M + O(√M log²(2M)),                                  (1)

uniformly, including in the coefficients.

For a power of two m₀ and e(z) = exp(2πi z), we first have

    |Σ e((u x + w/x)/m₀)| ≪ √(m₀ gcd(u,w,m₀)),

summing on odd residues. Strip out the common power, multiplying
the reduced sum by that factor (or use the trivial bound if it
is all of m₀). For remaining modulus 2ˢ, write
x = z + 2^⌈s/2⌉ l. The inverse is linear in the increment modulo
2ˢ. The geometric sum on l vanishes unless

    u z² ≡ w mod 2^⌊s/2⌋.

At least one coefficient is odd. For s ≥ 2 both must be odd to
have solutions, and there are at most four roots modulo the
displayed power: relative to any root z₀, one of z−z₀,z+z₀ has
exact order one at two, so the other is divisible by half the
modulus. There are at most two lifts per root to 2^⌈s/2⌉. This
proves the estimate; s ≤ 1 is immediate.

Expand the interval modulo M in finite Fourier series. Frequency
zero gives the main term, since f/c is well defined. At frequency
0 < h < M the normalized coefficient is O(1/min(h,M−h)).
Complete the progression sum of e(h f(x)/m′) modulo m′. The
normalized Fourier coefficients of its counting function have
absolute sum O(log(2m′)): the geometric bound at frequency j is
min(L,1/(2‖j step/m′‖))/m′ and each residue of j step occurs at
most four times. In each complete sum the inverse coefficient is
h β, so the bound just proved is O(√(M gcd(h,M))). Finally

    Σ √gcd(h,M) / min(h,M−h) ≪ log(2M)

by grouping h up to M/2 by their exact order at two, contributing
O(2⁻ˢᐟ² log(2M)) for order s, and reflecting. This proves (1).

**Two gaps.** The a giving integral b and odd integral v form
one class modulo 2QJ after imposing oddness. For Q > 1 take
a ≡ J E+Q modulo 2Q; at Q = 1 the v condition is automatic.
In both cases take a ≡ t D modulo J. Hence v runs through a
progression of step 2tJ and length comparable to N/(Q²J²).
Modulo m′ = 2N t² take

    f(v) = J⁻¹ (Q² v + 2Q J E + J² E²/v).

The inverse coefficient is odd and f(v) = t² a²/(J v) modulo
m′. Thus (1), with M = 2N and c = t², counts precisely the desired
pairs v,k. Its main term is at least a constant times

    N^(1−2/5−2/50−1/50) = N²⁷ᐟ⁵⁰,

which dominates the error.

**One gap.** Write T = Q⁹ᐟ¹⁰ and λ = Q+E, odd. Count by Möbius
inversion on common odd divisors d. For d ≤ Q¹ᐟ⁴ use (1) on a/d
odd, t/d in the divided intervals, with M = 2Q, c = 1,
f(x) = (λ/d²)/x. The second variable is automatically odd.
The contribution is

    (T²/(32Q)) Σ μ(d)/d² + O(Q³ᐟ⁴ log²(2Q)),

including rounding, the sum on those odd d. Its coefficient
tends to a positive constant by the absolutely convergent
Euler product. The main term has order Q⁴ᐟ⁵.

For Q¹ᐟ⁴ < d ≤ Q²ᐟ³ write a = d u, t = d w. Then u w is
prescribed modulo 2Q and at most Q²/d². This gives at most

    Qᵒ⁽¹⁾ (1+Q/d²)

pairs per d by the divisor bound: for each ε > 0 the factors
l+1 in the divisor count are at most p^(ε l) on prime powers pˡ
with p sufficiently large, with a constant factor at
each of the finitely many small primes. The sum is o(Q⁴ᐟ⁵).
For larger d both u,w are at most Q¹ᐟ³. For each pair, d² is
fixed modulo 2Q and odd, with at most four roots as above;
d < 2Q. This too costs o(Q⁴ᐟ⁵), completing the proof.

## 4. Verification boundary

[Lean](../MatrixMortality/DyadicAnnulus.lean) checks the determinant
along a path from one, the simultaneous transport of oddness, price
bounds on both coordinates and actual orbit paths, and both final
corrections given the integer congruences. The counts, the choice
of centre and the asymptotic theorem are on paper. The
[earlier induction](../MatrixMortality/DyadicEscape.lean) uses the
two covers as hypotheses.
