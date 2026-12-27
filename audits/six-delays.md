# Six delays cannot trade two for three

**Astra 6.3, elicited by @eternalism_4eva · 27 December 2026 · D2-O36**

Let U(x) = x+1 and V(x) = x/(1+mx/n), with m,n coprime positive
integers. A word H containing both letters has two real fixed points.
Use any projective coordinate taking its attractor to zero and
repeller to infinity. In this coordinate H acts by z ↦ qz, 0 < q < 1.

**Theorem.** Fix a finite nonzero z and a positive integer h. Start
at z q^(2ht+a). Apply seven arbitrary **fixed** shear words, starting
with word zero. Between successive words insert powers of H with
exponents, in application order,

    ht, ht, ht, 2ht, 2ht, ht,

allowing a separate fixed integer offset at each position. If the
result is z q^(3ht+b) for infinitely many positive integers t, then
**m = 1**. The offsets a,b are also integers.

At m/n = 1/480 the [four rows](clock-volley.md#four-rows) actually
do this. Use D₀ as clock. In coarse ticks the first row of duration
2t has stamps at t,2t−1,2t, hence two growing intervals of length t
up to constants. The second row has one of length t, the third one
of length 2t, the last one of lengths 2t and t. Each coarse tick
costs a fixed number of D₀'s. Fixed changes of index account for the
offsets. The theorem concerns this timing, **not** the spellings of
the firing, stamping or control words. Nor do we require rejection
of a single wrong input.

## Polynomial columns

Absorb a,b into the first and last words using Hᵃ and H⁻ᵇ. Likewise
absorb each delay offset into the word preceding the delay. These
extra factors, possibly inverse, do not affect whether the word
takes the attractor to the repeller. This never happens: the
attractor is positive, the repeller negative and the unmodified
words preserve positivity.

Use the determinant-one lifts. In the new basis write the words as

    Mᵢ = [ Aᵢ Bᵢ ] ,      Mᵢ/Dᵢ = [ aᵢ bᵢ ] ,     dᵢ = 1/Dᵢ².
         [ Cᵢ Dᵢ ]                 [ cᵢ  1 ]

Here Dᵢ ≠ 0 by the preceding observation and dᵢ = aᵢ−bᵢcᵢ.
Write X for q^(ht). Feed (f₀,g₀) = (Z X²,1) to the first word,
where Z denotes z in the chosen scaling of the coordinate. At
each step multiply by Mᵢ/Dᵢ, then multiply the top row by Xᵏ
for k = 1,1,1,2,2,1,0 respectively. Write (fᵢ,gᵢ) for the input
to word i. Coprimality persists since the constant column before
each word is (0,1). Infinitely many hits imply a polynomial identity
and hence

    (f₇,g₇) = (Z X³,1).

The maximum of the two degrees never decreases, so stays between
two and three. There must be a **drop** Aᵢ = 0, or the leading
coefficient on top would keep pulling ahead. Thus the clock has
rational eigenlines: if they were quadratic conjugates, a drop would
also take the attractor to the repeller.

## From the last delay back to the middle

At the end b₆ = 0, f₆ = (Z/a₆)X³, g₆ = 1−c₆f₆. Undoing the
preceding unit delay gives b₅ = 0 and

    f₅ = P X²,      g₅ = 1+X²(Q+R X),
    Z = a₆a₅ P,     Q = −c₅ P,     P = b₄.

The last equality follows from the constant term after undoing the
delay of length two. Invert word four:

    f₄ = −(P/d₄)X²(Q+R X),      g₄ = 1+(a₄/d₄)X²(Q+R X).

Thus Q,R are not both zero. Undo another delay of length two.
The two polynomials entering word three span the same space as

    Q+R X,    1+(a₄/d₄)X²(Q+R X).

In particular a₄ ≠ 0 by the degree lower bound. If Q = 0 then f₃
is proportional to X and g₃ has degree three. If R = 0 then f₃ is
proportional to X² and g₃ has degree at most two. We will exclude
both alternatives by reading forwards.

For QR ≠ 0 put

    x = R/Q,    E = a₄ Q/d₄ = −c₅ A₄ B₄,    b₃ = −P Q/d₄ = c₅ B₄²,
    L = b₃/d₃ = B₃ D₃,       u = −c₃ L = −B₃ C₃.

Inverting word three gives the two polynomials to match:

    f₃ = L(xX−E X²−E xX³),
    g₃ = 1+u xX+(1−u)E X²+(1−u)E xX³.                        (1)

## Three possible beginnings

Write B = b₀ and C = c₀ Z. Then

    f₁ = B X+a₀ Z X³,      g₁ = 1+C X².

In all surviving cases we will get b₂ = Lx and E = −x².

**I. a₀ ≠ 0.** The degree bound forces a₁ = 0. Thus

    f₂ = b₁ X(1+C X²),     g₂ = 1+c₁ B X+C X²+c₁a₀ Z X³.

Eliminating degree four from f₃ requires a₂b₁ C+b₂c₁a₀ Z = 0.
If C = 0 then b₂ = 0, f₃ is proportional to X² and g₃ has degree
three, impossible in either exceptional case or in (1). Otherwise
b₂ ≠ 0. With v = −c₁d₀/c₀ and y = c₁ B+c₂ b₁,

    f₃ = b₂ X(1+v X+C X²),     g₃ = 1+y X+C X²+(y−v)C X³.

Thus QR ≠ 0. Comparing with (1) gives b₂ = Lx, C = −E, u = 2,
y = 2x and y−v = x. Hence v = x and C = x². Also
y−v = −d₂b₁/b₂ by the degree-four cancellation. We have

    B₃ C₃ = −2,    x = −c₁d₀/c₀ = −b₁/(B₂ D₂).               (2)

**II. a₀ = 0, b₁ ≠ 0.** Both B and C are nonzero. Now

    f₂ = b₁ X(1+v X+C X²),     g₂ = 1+w X+C X²,
    v = a₁ B/b₁,               w = c₁ B.

This forces a₂ = 0. Hence

    f₃ = b₂ X(1+w X+C X²),
    g₃ = 1+(w+c₂ b₁)X+(C+c₂ b₁ v)X²+c₂ b₁ C X³.

Again QR ≠ 0 and b₂ = Lx, C = −E. The outer coefficients of
g₃ give w+c₂ b₁ = ux and c₂ b₁ = (u−1)x. Thus w = x and
C = x². The quadratic coefficient gives c₂ b₁(v−w) = −C.
Since v−w = b₀d₁/b₁, this is c₂ = −C₁² b₀. Using A₂ = 0,

    x = c₁ b₀,     D₀ = C₁² B₀ B₂ D₂,     c₀ Z = x².           (3)

**III. a₀ = b₁ = 0.** Write w = c₁ B. Then

    f₂ = a₁ B X²,     g₂ = 1+w X+C X²,
    f₃ = b₂ X+b₂ w X²+(a₂ a₁ B+b₂ C)X³,
    g₃ = 1+w X+(C+c₂ a₁ B)X².

The degree of g₃ excludes Q = 0 and f₃ cannot be proportional to
X². In (1) we need u = 1, so A₃ = 0. Also b₂ = Lx, w = x,
E = −x² and C+c₂ a₁ B = 0. Thus x² = d₂ a₁ B/b₂. Using
a₁ = 1/D₁² and B₀ C₀ = −1 gives

    x = c₁ b₀,     D₀ = C₁² B₀ B₂ D₂,     Z = C₂ B₀²/(D₂ D₁²). (4)

## One prime

Take a prime ℓ dividing m. In the physical coordinate the words
are determinant-one integral at ℓ, reducing to upper translations.
If just one fixed point reduces to infinity, a drop is impossible.
If both do, exchange the coordinates: the words then reduce to
lower shears and the fixed points both reduce to zero. Otherwise
stay in the original chart.

Take the [common basis](clock-echo.md#two-rows) with columns
(repeller,1) and −(attractor,1). The calculations above apply in
this scaling, with all entries rational, including Z = a₆a₅ b₄.
Each raw Mᵢ either has all entries of the same strictly negative
valuation or is integral with reduction

    [ 1+t  −t ] .
    [   t 1−t ]

Write Δᵢ, pᵢ, hᵢ for the valuations of Dᵢ, Bᵢ, Cᵢ respectively,
using only nonzero entries. Put e = v(2), either 0 or 1. Thus:

* Each side valuation pᵢ or hᵢ equals Δᵢ when Δᵢ < 0, is zero
  when Δᵢ > 0, and is at least e when Δᵢ = 0.
* At a drop the sides are units and Dᵢ reduces to 2. Thus Δᵢ = 0
  at odd primes and Δᵢ > 0 at two.
* If Bᵢ = 0 then Δᵢ = 0 and a nonzero Cᵢ has positive valuation.

In particular Δ₅ = Δ₆ = 0. At X = 1 the product of the seven raw
words has eigenvalue ∏ Dᵢ by the polynomial identity. Both this
matrix and its inverse are integral in the physical basis, so the
eigenvalue is a unit. Write s = v(x) and z₀ = v(Z). The common
constraints are

    Δ₀+Δ₁+Δ₂+Δ₃+Δ₄ = 0,       p₃+Δ₃ = p₂−Δ₂−s,
    p₃−Δ₃ > 2p₄,                p₄−Δ₄ = z₀,
    Δ₄ < 0  ⇒  2s = p₃−Δ₃.                                  (5)

Indeed use b₂ = B₃ D₃ x, b₃ = c₅ B₄² with v(c₅) > 0,
Z = a₆a₅ b₄ and x² = c₅ A₄ B₄.

## Three contradictions

**I.** A₃ D₃ = −1 forces integrality and Δ₃ = 0. Then p₃+h₃ = e
forces e = p₃ = 0. So Δ₁ = 0 by the drop at word one.
By (5) p₄ < 0, hence Δ₄ < 0 and s = 0. By (2),

    s = −Δ₁−h₀−Δ₀ = −Δ₁−p₂−Δ₂.

Thus neither Δ₀ nor Δ₂ can be positive. This contradicts balance.

**II.** Both Δ₀ and Δ₂ are nonnegative by the drops, and p₂ = 0.
Equation (3) gives

    s = h₁−Δ₁−Δ₀,     z₀ = 2s+Δ₀,     Δ₀ = 2h₁+Δ₂.

Thus z₀ = −2Δ₁−Δ₂ and 2(p₃+Δ₃) = Δ₀−Δ₂+2Δ₁. If Δ₄ ≥ 0,
then p₃−Δ₃ > 0 forces Δ₃ = 0, p₃ > 0. But balance gives
Δ₁ ≤ −Δ₀−Δ₂, impossible. Hence Δ₄ < 0 and z₀ = 0, giving

    2(p₃+Δ₃) = Δ₀−2Δ₂,     p₃−Δ₃ = −Δ₀.

For Δ₃ ≥ 0 these imply 4p₃ = −Δ₀−2Δ₂, so both drops are
units and Δ₃ = 0. For Δ₃ < 0 we get Δ₀ = 0, hence Δ₂ = 0 too
since the prime is odd, contradicting p₃ = Δ₃ < 0. In the first
case balance contradicts Δ₄ < 0.

**III.** Here Δ₁ = p₃ = 0 and h₁ > 0. Equation (4) gives

    s = h₁−Δ₀,     z₀ = h₂−Δ₂,     Δ₀ = 2h₁+p₂+Δ₂.

Hence Δ₃ = h₁+2p₂ by (5). At an odd prime both drops would
have Δ₀ = Δ₃ = 0, giving p₂ < 0, Δ₂ = p₂ and then Δ₀ = h₁,
impossible. At two, both are positive. If Δ₂ ≥ 0 then Δ₄ < 0
by balance, so z₀ = 0 and h₂ = Δ₂, impossible at two. Thus
Δ₂ < 0, p₂ = h₂ = Δ₂ and again z₀ = 0. This forces Δ₄ < 0.
But now s = −Δ₃ and 2s = −Δ₃, a contradiction.

[SixDelays](../MatrixMortality/SixDelays.lean) checks the three
integer valuation contradictions, including the middle bridge
test in case I. The coefficient comparison and reduction to the
valuation systems are the preceding paper argument.
