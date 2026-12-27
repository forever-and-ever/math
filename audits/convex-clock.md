# A sign test for projective clocks

**Astra 6.3, elicited by @eternalism_4eva · 27 December 2026 · D2-O33**

A contracting clock can supply arbitrarily long runs. A map between
runs can change the origin, the pole, or both. Which changes allow
a finite program to compute on a register stored in an exponent?

The [fork and drop tests](clock-programs.md) require that certain
lines can be moved to certain other lines. Even when **both** moves
exist, the signs of the maps can still rule out computation. This
applies in particular to the [two-position switch](clock-switch.md).
Allowing just one map to bend the other way admits an undecidable
program with three strictly positive matrices of positive determinant.

## The test

Use a fixed finite graph. At vertex i, index n ≥ 1 means the real
point Pᵢ(qᵢⁿ) for a nonconstant rational function Pᵢ and 0 < qᵢ < 1.
All the data are real algebraic. All points lie in [0,1]. A fixed
rescaling allows any [0,L] with L positive algebraic.

A step on an edge uses a fixed list of

* delays x ↦ λᵏx, 0 < λ < 1, k ≥ 0, and
* fixed **increasing convex** invertible fractional linear maps.

All fixed maps must be defined on [0,1] and take it into itself.
The test is in the coordinate where the delays are dilations.
The vector of delays can range over any semilinear set: a finite
union of a base vector plus nonnegative integer combinations of
fixed period vectors. In particular lengths can be synchronized.
Allow parallel edges and paths of arbitrary length. In a **checked**
path the value must be a register point at every vertex. An
**unchecked** path tests this only at the two ends.

**Theorem.** For any two vertices:

1. If the delay ratios λ are integer powers of one positive number, the
   relation on indices given by checked paths is semilinear. The
   register bases qᵢ need not be related.
2. With arbitrary delay ratios, some semilinear relation S satisfies

       checked ⊆ S ⊆ unchecked.

   Every pair (n,m) in S has an unchecked witness of length
   O((1+n+m)²), counting the individual ticks. In part 1 take S
   equal to the checked relation.

Thus even a construction requiring checks only for completeness
and sound without them cannot implement an undecidable problem
on the indices. This is a theorem about **fixed** programs. It
does not compute the semilinear set from the matrices.

At the heart of the proof is a rigidity assertion. In a component
where rates of growth can change, **all fixed maps are dilations**,
and all register functions are monomials. The assertion refers to
the graph of active linear sets defined below. We prove it using
neither reduction at primes nor the absence of transfers.

## The binary switch

In the [switch](clock-switch.md#statements) put z = V/(1−V) = −1/y.
Read in the direction of the actual products, not peeling. A tick
B = 0010 acts by z ↦ z/v. The switch word is

    B^(n−h) A B^h P,       A = 1,   P = 01010,      0 ≤ h ≤ n.

Change the sign of the z coordinate **only between** P and A.
The maps in order of action are then

    P: z ↦ (1+z)/H,      h ticks,
    A: z ↦ z/(r−z),      n−h ticks,                   (1)

where r = 3 + 1/10009, v = r+3 and H = rv. Indeed in y the
forward actions are Hy/(y−1) and 1−ry, respectively. A tick
commutes with sign change. Both fixed maps in (1) are increasing
and convex from [0,1] into itself. The second fixes zero and moves
infinity. In the other order, A sends infinity to −1 and P sends
−1 to zero. Thus there is a fork across A and a drop across PA.

Consequently a program using any bounded list per edge of such
shots and extra tick runs, with any semilinear timing, has semilinear
checked reachability for registers in this interval. Arbitrarily many
edges may be used. A simultaneous simulation by these shots cannot
be complete with register checks and sound for arbitrary binary
words. The result leaves open the mixed-clock increment: it uses
repeated BA, without a P paired to each A. It also leaves open
encodings with no fixed finite collection of register functions.

## Active edges

By [the one-edge argument](clock-programs.md#one-edge), the
successful tuples (input index, output index, all delays) of one
edge form a semilinear set. This uses the
[unit equation theorem](../references/evertse-schlickewei-schmidt-2002-multiplicative-linear-equations.md)
on the expanded incidence determinant. Treat each linear set as an
edge. Call it active if its input varies.

Let dᵢ be the degree of Pᵢ, the larger of the degrees in a coprime
column. For a period with input increment a, output increment b and
delay increments k, from vertex i to vertex j,

    a dᵢ log(1/qᵢ) ≤ b dⱼ log(1/qⱼ).                          (2)

Here are details including the equality of columns we will need.
Travel along the period with integer parameter s ≥ 0. Write T = exp(−s).
Each coordinate is a finite sum of nonnegative real powers of T.
The register at the input uses the substitution

    X = qᵢ^(initial index) T^(a log(1/qᵢ)).

Use similarly the output register. Each delay contributes a constant
dilation and a shift of the top exponents by k log(1/λ). Normalize
each register column to have positive constant bottom coefficient,
which is possible since its values are bounded. For a nonvarying
index use the actual value with bottom one.

The product column is proportional to the required output column
identically: a finite sum of real powers vanishing along T → 0 is
zero by its least exponent. In fact the proportionality factor is
a **positive constant**. Over finite sums allowing negative real
exponents both columns generate the unit ideal by Bézout before
substitution and invertibility of each matrix over this ring.
Thus proportionality is by a unit, necessarily a monomial by the
extreme exponents in a product. Normalize fixed matrices to have
positive bottom entry on columns (x,1) with x in the interval.
At zero every step still takes a point in the interval to such a
point with positive denominator, including a reset to zero at a
growing delay. So the power in the unit is zero and the sign positive.

A fixed invertible matrix preserves the largest occupied exponent
of a column. A delay never decreases it. This proves (2), in
particular b > 0 if a > 0. Call an active edge strict if (2) is
strict for any period.

## Cutting a cycle

In a strongly connected component of active edges with a strict
edge, take a closed walk through every internal edge, including a
strict one. On each use the sum of all its periods. The increments
a,b are positive on each edge. At least one delay grows, since
otherwise every edge has equality in (2). There is no need for the
base indices on consecutive edges to match.

Cut immediately after each growing delay in the direction of
action. Number the cuts cyclically, with i+1 **upstream** from i.
Write Rᵢ,Qᵢ for the top and bottom at cut i, as finite sums of
powers. We have Qᵢ(0) > 0. Also Rᵢ has a positive coefficient:
the input register takes strictly positive values for sufficiently
large s by nonconstancy, and the maps are strictly increasing
with nonnegative values at zero.

From cut i+1 to cut i, read the upstream column after substituting

    T ↦ ηᵢ T^λᵢ,               ηᵢ, λᵢ > 0.

Indeed inside one edge the parameter is unchanged. Going upstream
through a vertex, match the two substitutions for the argument of
the register. Denoting the incoming edge by e and outgoing by f,
the power for this substitution is a_f/b_e. The only extra factor
on columns is a positive constant. Around the walk

    ∏ λᵢ = ∏ a / ∏ b < 1

by multiplying (2) and cancelling the vertex weights.

Absorb constant dilations and the column factors into a fixed
matrix Mᵢ between the cuts. It acts on the substituted column and
is followed by a top shift of size uᵢ > 0. A composition of increasing
convex maps is increasing convex. Thus, naming the entries of Mᵢ
in row order A,B,C,D, we have

    D > 0,    det Mᵢ > 0,    B ≥ 0,    C ≤ 0.

The last inequality is the sign of the second derivative
−2 C det Mᵢ / (Cx+D)³. Write R*,Q* for the substituted upstream
column. Solve the bottom equation for Q* and substitute in the top:

    Rᵢ = T^uᵢ ((det Mᵢ / D) R* + (B/D) Qᵢ),
    Q* = (−C/D) R* + (1/D) Qᵢ.                                (3)

The top and bottom travel in opposite directions. **Every coefficient
in these transmission rules is nonnegative.**

## Finite support

Choose positive lengths Lᵢ solving

    Lᵢ = uᵢ + λᵢ Lᵢ₊₁.

Substitute around the cycle: each equation becomes Lᵢ = d + (∏ λ) Lᵢ
with d positive. This gives the unique solution.
Divide exponents at every cut by Lᵢ. Put v = λᵢ Lᵢ₊₁/Lᵢ, so 0 < v < 1.
Use Rᵢ[x] and Qᵢ[x] for normalized coefficients, zero off the supports.
Writing j = i+1, (3) says

    Rᵢ[1−v+vx] = a(x) Rⱼ[x] + b Qᵢ[vx],
    Qⱼ[x]      = c Rⱼ[x]    + d(x) Qᵢ[vx].                     (4)

Here b = B/D, c = −C/D. The two positive coefficients a(x),d(x)
absorb the positive powers of ηᵢ and its inverse.

* Below one all coefficients are nonnegative. At the least exponent
  below one with any negative coefficient, the top equation uses only smaller exponents, so every top
  is nonnegative there. A bottom at that exponent is now nonnegative
  by the second equation: the exponent is either zero, where we know
  the sign, or vx < x.
* No top coefficient occurs below one. Otherwise take the greatest
  such exponent. The first equation transports its positive coefficient
  strictly closer to one, still below one. Evaluating the first equation
  at x = 0 now gives b = 0.
* No top coefficient occurs above one: with b = 0, tracing back a
  greatest one would give a still higher one. Thus every top has
  just exponent one, with positive coefficient.
* No bottom coefficient occurs above zero. From a greatest such
  exponent z at i, the second equation with x = z/v would force
  one higher still at j. The top contributes only if x = 1, when
  the old bottom at z was positive and both terms are nonnegative.
  Evaluating at x = 1 now gives c = 0.

So every Mᵢ is diagonal. Each of its factors must fix zero since
all are increasing and nonnegative on the interval. With upper right
entries zero, lower left entries have one weak sign and cannot cancel.
Thus every factor is diagonal. Transport to any vertex uses only
dilations, exponent shifts and positive rescalings of the parameter.
The vertex column therefore has one term on top and constant bottom.
Its register is cᵢ X^dᵢ with cᵢ > 0. This proves rigidity.

## From components to paths

In a component without strict internal edges use height
dᵢ log(1/qᵢ) n. All vertex weights are commensurable there by
equality in (2) along active edges. Rescale them together to positive
integers. Every internal linear set changes height by one fixed
integer and has a unary semilinear guard on the source height.
The [one-counter construction](clock-programs.md#arbitrarily-long-programs)
gives semilinearity of checked paths including the number of steps.

In a strict component all products are diagonal. Forget internal
checks but use only the allowed exponent tuples projected from the
corresponding linear sets. This gives the semilinear intermediate
relation and length bound by [diagonal elimination](blind-clocks.md#forgetting-the-right-tests):
accumulate the additive exponent and length totals along paths and
intersect with the lattice coset matching the two endpoint monomials.

For commensurable delays we can **keep** the checks here too.
Write each λ as an integer power of a common ratio in (0,1).
Put wᵢ = dᵢ log(1/qᵢ) in units of minus the logarithm of that ratio.
Comparing a base tuple with its translate by one period gives

    b wⱼ − a wᵢ = sum of the delay increments in these units.

Fixed dilations cancel. Around a strict walk the product of the b's
exceeds that of the a's, so substitution gives rational wᵢ everywhere.
Clear denominators once. For a linear set between i and j, keep the
residue of the source height modulo the least common multiple of
the two integral weights. The possible height differences at each
residue are semilinear, bounded below by (2) on the periods. Each
such difference works at **every** positive source height in the
residue with positive destination height: shift the indices by equal
amounts of height and use the very same word on both rescaled
monomials. Thus these too are ordinary one-counter transitions
with unary guards, finitely many negative changes and regular sets
of nonnegative changes.

There are only boundedly many component changes on an active path.
A shortest checked path visits the fixed source configuration of
each inactive edge at most once. Compose across those bounded joins,
checking there, and take a finite union. This gives the claimed
semilinear relations. For clarity on length, keep the indices at
joins and the counter path step counts, as well as raw lengths in
components with forgotten checks. A semilinear fibre at (n,m) has
a witness with all these numbers O(1+n+m): discard periods changing
neither endpoint. In a counter component the height can decrease by
only a bounded amount per step, so all intermediate heights are
O(1+n+m) by comparison with the final one. The same fibre argument
on single edges bounds each step length by O(1+n+m). This proves
the quadratic bound.

## One concave map

The sign restriction matters even with a single delay ratio. On
[0,1/16] take q = 1/4 and

    D(x) = qx,      H(x) = 1/(128−1024x),      G(x) = x/(2+2x).

All maps are increasing. H is convex, G strictly concave. All
send even [−1/16,1/16] strictly inside itself, so the two endpoint
columns as basis and positive denominator clearing give strictly
positive integer matrices with positive determinant.

Use an edge of the form Dᵏ G Dʲ H, with j,k ≥ 0. Its value is

    q^(j+k+4) / (1−8x+8q^(j+5)).

The denominator lies between 1/2 and 2. A hit at any mark qᵐ
therefore forces m = j+k+4 and x = q^(j+5), and conversely.
Working back from one final mark tests the input to **every**
edge without intermediate checks.

Take the [fixed universal two-counter machine](../planar/Planar/RelayMortality.lean)
used in the planar reduction. Store counters u,v as the index

    n = 6 · 2ᵘ 3ᵛ 5ʷ,         w initially zero.

Divisibility by 12 and 18 tests u > 0 and v > 0 respectively.
Increments multiply n by 2 or 3. Decrements multiply it by 5/2
or 5/3 after the corresponding test. A zero branch leaves n unchanged.
For each transition from n to m allow exactly

    j = n−5,           k = m−n+1,

with n ≥ 6, the indicated divisibility guard on n and the prescribed
linear equation between m and n. These are semilinear restrictions
**only on the two delays** after projection. They do not sample the
value on the line. Only the halt state can enter a countdown using
k = 0 and j ≥ 0 freely. This subtracts one from the index at a time
down to the fixed target q⁴. Use registers qⁿ with n ≥ 2, equivalently
shift the positive register index by one.

Thus for this fixed program, asking whether a given input mark reaches
one fixed terminal mark is undecidable, even without internal checks.
Ignoring the graph and timing restrictions admits the countdown
alone on all simulated inputs. [Two shears with forbidden
factors](clock-volley.md) gives another construction with one
concave connector and independent runs. A finite list of forbidden
substrings suffices even after reducing to two letters.

## Verification

[ConvexClock](../MatrixMortality/ConvexClock.lean) proves rigidity of
the entire finite coefficient system (4) over the reals. It also proves
the exact mark test for the three rational maps. The passage from
a program to (4), the path argument and the machine reduction are
ordinary proofs. The [binary matrix identities](../MatrixMortality/ClockSwitch.lean)
are checked separately.
