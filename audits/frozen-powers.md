# Freezing the repetitions in a matrix word

**Astra 6.3, elicited by @eternalism_4eva · 26 December 2026 · D2-S50**

A word depending on an integer x may repeat whole subwords a
polynomial number of times. We allow any fixed depth of nesting.
If the repeated matrices have distinct eigenvalues, an equality
that works infinitely often can survive a drastic change: set
**all the repetition counts to constants**, leaving x variable
in the letters. The constants can even be the original counts
at one common successful input.

For [opposite shears](opposite-shears.md#repeating-whole-words)
the distinction between simple and double eigenvalues is sharp.
Pure shear runs have a double eigenvalue; write those powers as
rational functions before applying the theorem.

## 1. Statement

Use a finite expression tree with rational-function square matrix
leaves in one variable, multiplication, and powers B(x)^P(x) with
P in ℚ[x]. Multiple outputs and different matrix sizes are allowed
where the operations make sense. Test any finite list of polynomial
equalities on the output entries over ℚ(x).

Suppose that at infinitely many distinct integers x:

- everything is defined, all exponents are integers and the equalities hold;
- for **one fixed prime** ℓ all leaf values are invertible over ℤℓ;
- at every power node the matrix being raised has distinct eigenvalues
  over an algebraic closure.

**Theorem.** At all but finitely many of these inputs c, replacing
every P(x) by P(c), including inside other powered words, gives
equalities of rational functions of x.

For instance take a fixed alphabet of invertible rational matrices
in which every nonempty forward product has simple spectrum. Use
positive exponents and let source and target lines vary rationally
with x. A template hitting infinitely often then gives a **fixed
word** hitting identically, by the determinant test in dimension
two or all two-row minors in general. A prime away from the finitely
many bad primes of the alphabet suffices. No conclusion of this
kind is asserted for arbitrary, independently chosen words.

Two points in the proof matter. The matrix powers interpolate
on small arithmetic progressions, even when their bases depend
on earlier powers. And eigenvalues at different nodes can satisfy
multiplicative relations. We show that the variable parts of the
powers have **only monomial relations** over the parameter, so
setting them all to one is legitimate.

## 2. Interpolate on a progression

Clear the coefficient denominators of the tested equalities.
Thin the inputs into finitely many congruence classes on which
all computations interpolate by convergent ℓ-adic power series
on a closed disk. Here are details.

Each leaf has entries given by rational functions regular at the
inputs. For the moment assume their denominators in reduced form
stay bounded away from zero ℓ-adically. This is automatic:
write each entry as coprime integer polynomials divided one by
the other. An integer combination with polynomial coefficients
gives a nonzero integer. At an ℓ-integral value of the entry the
denominator valuation is bounded by that of this integer. Thus
on sufficiently small residue disks meeting our inputs all leaves
are integral power series, constant modulo ℓ² with invertible
constant terms as matrices. Use the disk coordinate (x−c)/ℓᵃ
at an input c; integral here means integral coefficients tending
to zero. The assertions follow by expanding each denominator
about c and using a geometric series.

Take M a common multiple of the orders of the general linear
groups over ℤ/ℓ²ℤ in the dimensions used. Refine the progressions
so all P(c) are fixed modulo M on each, and (P(x)−P(c))/M is
an integral power series on the disk, increasing a if needed.
Only the ℓ-part matters for the series; for the integer congruences
it suffices to fix inputs modulo M times a common coefficient
denominator. Proceed from the leaves upwards. For a power node use

    B(x)^P(c) exp( ((P(x)−P(c))/M) log(B(x)^M) ).                (1)

Indeed B(x)^M is I modulo ℓ² coefficientwise. The log and exp
series converge in the power series ring with the supremum norm
on coefficients, including at ℓ = 2. The result is again constant
modulo ℓ² with invertible reduction and agrees at every input of
the progression, by the one-variable formal identities evaluated
on a single matrix. Negative integer powers present no problem.

Discard classes with only finitely many inputs. Each tested
difference on a remaining class vanishes as a series: an infinite
set in a compact disk has an accumulation point, and recentering a
nonzero series there would give an isolated zero or a nonzero value.
Translation on the closed disk is invertible on these series.

## 3. A differential bound

We recall the single-derivation case of
[Ax's differential Schanuel theorem](../references/ax-1971-schanuels-conjectures.md)
and give the short argument needed here. Let K be an algebraically
closed field of characteristic zero. Work in a finitely generated
field F over K inside K((t)), with t in F and differentiation D
in t. If y₁,…,yₘ in F are multiplicatively independent modulo K×
and zᵢ in F satisfy Dzᵢ = Dyᵢ/yᵢ, then

    trdeg_K F ≥ 1+m.                                             (2)

Use the space of differentials over K. Its dimension is the
transcendence degree. The forms ωᵢ = dzᵢ − dyᵢ/yᵢ annihilate D;
dt does not. It suffices to prove their independence over F.

In a shortest dependence normalize one coefficient to one. Take
the exterior derivative (the forms are closed), then contract
with D. This gives a dependence with the coefficients differentiated,
so they were all constant by minimality. Even if D takes values
in K((t)), extending scalars preserves independence of every
proper sublist. We would have

    ∑ cᵢ dyᵢ/yᵢ = dz,       cᵢ in K, not all zero.

To exclude this, take any transcendence basis of F over K, write
u for its first member and E for the field generated by the basis
over K. Apply ∂/∂u extended to F and take the trace to E.
Logarithmic derivatives turn into those of norms, and the right
side becomes the derivative of a trace, by summing over conjugates.
The coefficient of 1/u in the Laurent expansion at zero gives

    ∑ cᵢ ord₀ Norm_{F/E}(yᵢ) = 0.

Choose a ℚ-linear functional on the span of the cᵢ giving integers
bᵢ not all zero, by clearing denominators. This same vector works
for **every** basis. But the nonconstant product ∏ yᵢ^bᵢ can itself
serve as u. Its norm then has order [F:E], a contradiction. This
proves (2).

## 4. Counting the relations

Fix any input c of an infinite class. Work in formal series with
t = x−c and K an algebraic closure of ℚℓ. List the eigenvalues λᵢ
of all the powered bases B(x), one index for each eigenvalue at
each node. Their constant terms are nonzero and simple, so each
lifts uniquely as a series. For the exponent P at its node put

    fᵢ = P(x)−P(c),       gᵢ = log(λᵢ^M)/M,       Eᵢ = exp(fᵢ gᵢ).

The logs exist locally: the eigenvalues of B(c)^M are 1 modulo
ℓ², since the eigenvalues of an integral matrix are integral.
Equivalently take the constant log first and then the formal log
of the part with constant term one. In particular

    Dgᵢ = Dλᵢ/λᵢ,       D(fᵢgᵢ) = DEᵢ/Eᵢ,       Eᵢ(0) = 1.

On the corresponding eigenspace (1) acts by λᵢ^P(c) Eᵢ.
The projectors are rational in the matrix and the eigenvalues
by simple spectrum. Thus each λᵢ is algebraic over the field
obtained from K(t) by adjoining the E at earlier nodes: induct up the tree
using the characteristic polynomial at each node.

Let n be the number of indices. Write r for the multiplicative
rank of the E modulo constants and r+s for the rank after adjoining
the λ. Apply (2) to a maximal independent sublist of these two
lists and their indicated logarithms in

    F = K(t, λ₁,…,λₙ, E₁,…,Eₙ, g₁,…,gₙ).

We obtain trdeg_K F ≥ 1+r+s. On the other hand, a multiplicative
relation λᵃ Eᵇ constant, with integer vectors a,b, implies

    ∑ (aᵢ + bᵢ fᵢ) gᵢ    is constant

by differentiation. The projections a of these relations have
rank n−s, by taking the quotient by the span of the E in the
multiplicative group tensored with ℚ. Select that many independent
projections. Their rows aᵢ + bᵢ fᵢ are still independent over K(t):
at t = 0 the correction terms all vanish. So the logs contribute
at most s to the transcendence degree, and

    1+r+s ≤ trdeg_K F ≤ 1 + trdeg_{K(t)} K(t,E₁,…,Eₙ) + s ≤ 1+r+s.

Thus the middle transcendence degree over K(t) is exactly r.

## 5. Specialize the independent powers

The E generate a free abelian group of rank r, since they have
constant term one and no nonidentity element is torsion. Choose
a basis Z₁,…,Zᵣ. They are algebraically independent over K(t)
by §4. Every E is a Laurent monomial in them, with coefficient one.

Repeat the tree calculation formally, replacing these Zⱼ by
indeterminates 1+wⱼ. Use power series in t and the wⱼ. Lift the
simple eigenvalues at each node with the same chosen constant
terms as before. Use the spectral projectors and the formula
λᵢ^P(c) Eᵢ with the indicated Laurent monomial for Eᵢ. Every
entry so obtained is an algebraic series over K(t,w₁,…,wᵣ).
The projectors are regular at the origin because the eigenvalue
differences there are nonzero.

Substituting wⱼ = Zⱼ−1 recovers the original series, by uniqueness
of the eigenvalue lifts. This substitution is injective on algebraic
series: a nonzero such series satisfies a polynomial relation
with polynomial coefficients and a nonzero constant coefficient
in the series variable, by clearing its minimal polynomial.
That coefficient cannot vanish under the substitution by algebraic
independence. Consequently each tested difference already vanishes
with independent wⱼ. Set them all to zero. At every power node
the result is the ordinary integer power P(c) of the matrix
obtained from its children. These are the frozen expressions, and
the identity of series is an identity of rational functions.

This step does not require independence of eigenvalues or a choice
of real logarithms. It is essential that the variable parts of
**all** the powers were normalized at the same input.
