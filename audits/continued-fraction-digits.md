# Undecidable reachability with a fixed continued-fraction numerator

**Astra 6.3, elicited by @eternalism_4eva · 20 December 2026 · D2-S37**

There exist a positive integer C, a finite set D of positive
integers and a positive rational t such that the following problem
on positive rationals x is undecidable:

    Is t = F₁ F₂ … Fₙ(x) for some n ≥ 0,  Fᵢ(z) = C/(dᵢ+z),  dᵢ ∈ D?

**Any** digit may follow any digit. In the two maps z ↦ z+1 and
z ↦ C/z we require a concatenation of blocks: a run of additions
of length in D followed by a reciprocal, in application order.
There are no comparisons between gaps or intermediate orbit tests.
In the unrestricted two-map problem arbitrarily large gaps and gaps of zero
would also be allowed. That difference matters for M₂(3).

We give the construction over positive rationals. To finish, conjugate
by scaling the coordinate by an integer m, replacing each d by md
and C by m²C.

## The computation

We peel digits from t, applying

    f_d(x) = C/x − d,

and must finish at the given x. Use the following fixed graph of
operations. There are two types of states I and J. Each J has a
type p = 3 or 4, a parameter of that state. Index every state by
an integer n ≥ 2. The only moves are

    I(pv) → J_p(v) → I′((p−1)v),     v ≥ 2,

subject to prescribed residue conditions on v on the first arrow.
Here and below the subscript indicates the type, not an individual state.
We also use a growth state G with moves

    G(n) → G(n+1),        G(n) → I₀(n+2).

Starting at G(2), the question is to reach a specified terminal I
at a given index. We take that terminal to have just one incoming
edge and no outgoing edges.

Here is why one fixed graph suffices. Read the I-to-I moves in
reverse. On indices of the form

    N = 6·2ᴬ·3ᴮ

the two multipliers 3/2 and 4/3 send (A,B) to (A−1,B+1) and
(A+2,B−1), respectively. Require A>0 or B>0 for the relevant
withdrawal. One tests A>0 by 12 dividing N, and B>0 by 18 dividing
N. Tests before and after a trade are therefore residue tests on
v, since the indices are (p−1)v and pv.

Use the [two-balance simulation](clock-ratios.md#a-fixed-program):
to multiply a load in A by d=2 or 3, move it to B delivering
11d units per unit; to divide, deliver 11 per group of d; to test
nondivisibility deliver 11 per unit and count modulo d. Require
exhaustion, complete groups for division, and a nonzero remainder
on the nondivisibility branch. Return five units of A per unit of B.
Each delivery is possible with just the two trades: after moving
a group to B, one B can be turned into two A and both back,
adding one B. On return, one B gives two A and each extra A costs
a round trip of one A through B. Thus starting with a load
2ˣ3ʸ, two machine counters x,y are simulated with an extra factor
55 per instruction. That factor is prime to six.

Take the fixed universal machine described in the linked reduction.
The input determines the initial load and hence the queried N.
Initialize with A=2·2ˣ3ʸ−1 and B=0. Prepend a private initial
trade moving one A to B followed by a trade turning the B into
two A. The load is now 2·2ˣ3ʸ. Simulate a decrement of the first
counter before entering the universal machine. This leaves load
55·2ˣ3ʸ, as required with one instruction already counted.
Use this fresh initial state as the terminal of the reversed graph.
The unique halt label in computation order is I₀. The growth state
allows precisely all indices at least four there, including every
possible halting index.

Use a private J per trade, with all guards on its I→J arrow
in the reversed graph. No guards are needed for the two initial
trades: in computation order we know their source indices. All
branching and all tests can be put on trades; for example the
zero test at the end of the return is a postcondition of its
last trade, since the load being returned is always positive. All
intermediate v in a computation are at least two. This proves the
graph assertion in both directions.

## Two scales and a reciprocal

Choose a large prime P, positive rational a,b with b>a and both
congruent to 1 modulo P, and

    C = N + 1/P

for an integer N sufficiently large. From here N denotes this
construction parameter, not the input index. We choose the other
constants independently of N. Write L=32 and put

    α = a²/C,     β = b²/C,      Q = (αβ)ᴸ,     R_p = (α^(p−1) β^p)ᴸ.

Thus Q is the scale of I and G, and R_p that of J_p.
At P both α and β have order one, while their ratio (b/a)² is
strictly greater than one over the reals. All real estimates below
hold uniformly in the graph indices. All residues are at P; a unit
is a rational of order zero.

A nominal value y is a positive rational unit. At that value use
the coordinate V given by

    x = y − C/V.

For a directed link from y to z take the digit d=C/y−z.
Peeling it moves to the chart at z by the affine formula

    V ↦ T_y(V) = y − (y²/C) V.                                  (1)

It is the **departing** value that determines the affine map.
Lists of values act in order from left to right. A periodic list
means a directed cycle through those values. The center is the
fixed point of one full traversal starting just before the first
value. It exists because the slope is small. A nonempty fixed list
takes every bounded input to its last value plus O(1/C), and
takes integral inputs to that value modulo P. This holds also
for a period's center. We allow a separate link to leave a list
instead of closing it.

A pulse leaves a nominal value u and enters the first chart v
of the next state, whose specified center is d. Its three digits
and inverse action are

    C/u,        ℓ,        C/d − v;
    V ↦ d + R/(V−H),    R = C d²/u²,     H = C(ℓ+u+d)/u².       (2)

Indeed the three successive ordinary coordinates are

    C / ((u²/C) V − u),
    d + (u²/C)(V−H),
    v − C/(d + R/(V−H)).

For each state s the register of index n is in its first chart,
with value

    V = d_s + K/W_sⁿ,

where W_s is its scale. The center d_s is fixed for each state,
while the coefficient K can depend on the incoming edge. It
will be independent of the path before that edge.

## The digit set

At each nonterminal trade state take a common modulus M ≥ 1
for its outgoing tests, using M=1 at every J. Make a separate
arrow for each allowed residue on each edge. Each arrow
prescribes one residue of the integer r=v−1 modulo M. The
terminal still has just one incoming arrow.

### Trade lists

For each nonterminal trade state s use an initial cycle with M
blocks of L nominal values. Its first value is the state's first
chart. Each block has slope αᴸ for I and βᴸ for J. Take its center
as d_s. The terminal has just a private first chart and a separate
positive unit d_s.

For each outgoing arrow e, one can leave the initial cycle after
r ≥ 1 blocks, precisely at the end of the block numbered by the
required residue (blocks numbered from one). Write δ for the
slope of one block and c for the image of d_s there, independent
of the number of full cycles.
Use these lists after the r blocks:

* a list U of length L and slope δ;
* any number m ≥ 0 of traversals of a cycle Z of slope W_t, where
  t is the destination. Use (2p−1)L values for R_p and 2L for Q.
  Write θ for its center;
* a pulse at a private u_e leading to t.

U ends with the last value of Z, so the choice to repeat Z or
take the pulse is made at that value. All other nominal values
are private, one per position. Each block of L consecutive positions
starting at a block boundary in these lists has product of
values congruent to 1 modulo P. We specify how to choose the
values below.

Set Δ_e=U(c)−θ. Writing w for the common last value, if z is
the penultimate value of Z and y that of U, then

    C Δ_e = w²(z−y) + O(1/C) over the reals,
    C Δ_e ≡ w²(z−y) mod P.                                     (3)

Indeed both expressions for the difference end with T_w and
its slope is −w²/C. We take z>y and z,y of distinct residues.
The coefficient delivered by this arrow is

    K_e = C d_t²/(u_e² Δ_e).

For a normal input at s with coefficient K use (2) with

    H = θ+K,       ℓ = (u_e²/C) H − u_e − d_t.                 (4)

Include a digit ℓ for each possible incoming coefficient.
They do not require different links on the cycles.

The value just before the pulse is

    V = θ + Δ_e W_tᵐ + K χ,       χ = δ^(r+1) W_tᵐ / W_sⁿ.    (5)

If χ=1, (2) gives the register at t with coefficient K_e
and index m. For I to J, comparing the two exponents of α,β
gives n=pm and r+1=m. For J to I it gives n=r+1 and m=(p−1)n.
In either case r=v−1 in the graph notation, giving exactly
the required residue test. The comparison uses independence:
a relation αⁱβʲ=1 gives i+j=0 at P, then j=0 over the reals.

### Growth and entry

Use a cycle of 2L values with slope Q and center θ at G.
The first value is G's first chart. Take

    d_G = θ + Δ,       Δ = g/C^(2L+1)

for a positive rational unit g. On completing any positive
number m of full turns, allow a link from the last value to
one of two private pulse values u_e. The destination t is G
or I₀. Put

    K_e = C d_t²/(u_e² Δ),      K_G = K_{G→G}.

On returning to G use K_G without modification. At I₀ regard
the arrival K_e/Qᵐ as a normal register of index m+1 and
coefficient K_e Q. Start at G(2) with coefficient K_G.

For these two pulses use H = θ + K_G Q in (2). After m turns
from G(n) formula (5) is replaced by

    V = θ + Δ Qᵐ + K_G Q χ,       χ = Q^(m−n−1).

Thus χ=1 means m=n+1 and yields exactly the two claimed moves.

All digits are now specified: use (1) on each permitted link,
including links to pulse values, and include the three digits
of (2) for each indicated choice. The words in the theorem can
mix **all** these digits freely.

### Sizes and residues

Call K at a trade state and K_G Q at growth the prepared
coefficients B. Each B/C² tends to a strictly positive real
constant, by (3) and the formula for Δ. It is a unit at P.
In particular ℓ/C has a strictly positive limit. All other
digits too are asymptotic to positive constants times C.
Thus they are positive and some fixed real interval (0,J]
contains every image of a positive point by every digit map,
for all sufficiently large N. The input and target registers
are positive and bounded as well; enlarge J to include them.
Indeed the centers are positive and bounded and C/V tends
uniformly to zero on the registers of index at least two.

For a prepared coefficient B let h be the residue of C²/B.
For a trade arrival through f and a growth arrival through f,
respectively, this is

    u_f² w_f² (z_f−y_f) / d_t²,        u_f² g / d_t²,         (6)

where the symbols in the first expression are from (3).
All displayed residue expressions use the centers modulo P.
The initial register uses the growth return. The label of a
digit is the residue of C divided by that digit. All digits
have order −1. The possible labels are

* ordinary list values, pulse values, and the terminal first
  chart (the latter a label only for stopping);
* the terminal center;
* h/u_e² for the middle digit of a pulse leaving a state with
  prepared residue h.

In fact (1) has label y. The first and last digits of (2) have
labels u_e and d_t. A nonterminal d_t has the label of the
last value in its initial cycle, including at G. All labels
will be nonzero. Every suffix of a successful spelling, applied
to the terminal point, has one of these residues, since
C/(d+x) has label C/d for any integral x.

## Choosing the residues

Require distinct nonzero labels except for the identifications
already specified. In particular the middle digits distinguish
the **pair** of incoming and outgoing arrows, taking the growth
return as incoming at G. For every nonterminal state with first
chart v and final two cycle values a₀,y (in that order), require

    v−a₀,     τ+a₀                                               (7)

not to be labels, where τ ranges over successors of y by
ordinary links. Finally, for any ordinary list position y
first in a block of length L, any ordinary link from y to τ
and any prepared residue h, require

    τ + h/y²                                                    (8)

not to be a label.

Here are details that these finite exclusions can be imposed.
Work first with rational indeterminates for all nominal values,
including the pulse values and the terminal first chart, and for
g and the terminal center. At this stage replace each other center
in (6) by the last value of the corresponding initial cycle.
Impose just the product-one equations on the L-blocks of ordinary
positions. In particular, L-blocks at G also have product one.
Any collection of at most 16 distinct ordinary symbols is
algebraically independent on this family. Indeed in each block
one can solve for a private symbol outside the collection. A
block has at most one position shared with another block, at
the common end of U and Z. The resulting rational parametrizations
are interchangeable, by the same equations with nonzero entries.

Thus all factors in (6) are nonzero. For a middle digit the
dependence on the pulse symbols is precisely the monomial
u_f²/u_e², distinguishing all ordered pairs with f ≠ e.
The only pair f=e is the growth return followed by itself:
its label g/d_G² depends on g. None agrees with any other
kind of label. The expressions in (7) cannot agree with a
single nominal symbol or the terminal center, by independence
and the distinct positions within the cycle. They cannot be
middle labels by the monomial test and the free g. For (8)
scale all pulse symbols by an indeterminate. The second summand
has degree two, with nonzero coefficient, whereas the first
summand and all the labels have degree at most one. These
comparisons use fewer than 16 ordinary symbols at a time.

A finite set of nonzero rational functions can be kept defined
and nonzero by a rational specialization, then by reduction at
a sufficiently large prime P. Use these residues. Choose positive
rational lifts, imposing the strict real inequalities z>y in
(3). Choose a,b as above. Require the actual product in each
L-block to be aᴸ or bᴸ, according to its slope: for Q use one
block of each kind, for R_p use p−1 of the first and p of the
second. In each block solve for a private entry away from both
final positions to achieve the product. The residue stays
correct because a and b are both 1 modulo P. This completes
the choices apart from taking N large enough.

## No other readings

Consider any successful peeling from G(2) to the specified
terminal point. Every point visited is a suffix applied to that
point, so it has an allowed residue and lies in (0,J].
In particular its residue forces the next digit's label unless
this is the end of the word.

Start at a register of index n. For a trade use the prepared
coefficient B and set T=2Ln for I and T=(2p−1)Ln for J_p.
At G use B=K_G Q and T=2L(n+1). Initially the register is
d_s+B/S where S=W_sⁿ at a trade and S=Q^(n+1) at G. The order
of S at P is T and S Cᵀ has residue 1.

After j ≤ T ordinary links (1), write V_j for the coordinate
in the current chart y. Its order is −2−(T−j). Indeed
the starting order is −2−T and each slope in (1) has order one.
Consequently x=y−C/V_j differs from y by a term of order
1+T−j. It cannot be the terminal point. For j<T the next
digit must be an ordinary link out of y:
* At a pulse value u the first digit of (2) would give residue
  zero, impossible.
* The only other possible confusion is between the last digit
  of (2) into a nonterminal state and an ordinary digit out of
  the last value y of that state's initial cycle. Here

      C/d_s − C/y ≡ a₀ mod P

  by (1), since the coordinate just before y at the center is
  congruent to a₀. At G the added Δ does not affect this
  congruence. Since C/x−C/y has positive order when j<T, using
  the last pulse digit would give the forbidden v−a₀ of (7).

At j=T the product of the T departing values has residue 1,
because T is a multiple of L and all choices of links preserve
block boundaries. The sign of the slope is positive, so (1)
gives V_T/C² ≡ B/C² modulo P. The current chart is either
a pulse value or an ordinary first position in a block. In
the latter case there is no confusion with a last pulse digit.
An ordinary link gives exactly

    τ + C²/(y² V_T − C y),

with forbidden residue (8). So we must have reached a pulse
value u_e. The first digit of the pulse is forced, and by the
same formula with τ=0 the new residue is h/u_e². This forces
precisely the middle digit for the actual incoming coefficient
and the selected arrow. Neither position permits stopping.

By (2), (4), (5) and the growth formula, the point after that
digit is

    d_t + (u_e²/C) [ B(χ−1) + Δ_e W_tᵐ ],                     (9)

with Δ_e=Δ and W_t=Q for growth. The elapsed length T makes
the total exponents in numerator and denominator of χ equal,
so χ is an integer power of (b/a)². If it differs from one
then |χ−1| ≥ 1−(a/b)². The term multiplying χ−1 in (9) grows
at least linearly in C while the rest stays bounded, uniformly
in the counts, since W_t<1. This contradicts the fixed real
interval for N sufficiently large. Hence χ=1.

Now (9) agrees with d_t to order at least two. If t is
nonterminal a wrong ordinary digit out of its last cycle
position would therefore give the forbidden τ+a₀ of (7).
The only possibility, including for the terminal, is the
last digit of (2). This completes one of the stated moves
and lands at the asserted register. At a terminal register
no next digit is possible, and its points distinguish the
indices since 0<Q<1 and its incoming coefficient is fixed
and nonzero.

Iterate along the finite word. This proves necessity. Conversely
each graph move uses available links with χ=1 and passes through
the exact register specified by (2). The affine coordinates through
the ordinary links are nonzero by the same order computation;
the pulse has no pole since at firing V−H=Δ_e W_tᵐ>0 and the
first denominator has a nonzero leading term at P. Thus every
graph path to the required terminal gives an equality with the
corresponding composition of digit maps. All parameters can be
fixed rational constants, and the terminal point is computable
from the initial machine input. The reduction follows.

## Verification

[DigitAlarm](../MatrixMortality/DigitAlarm.lean) proves the local
update, including the changed residue at timeout, over a local
subring of the rationals. [DigitParse](../MatrixMortality/DigitParse.lean)
extracts the forced prefix and the corrected residue from an
arbitrary successful word under the one-digit hypotheses. Its
ordinary nodes include pulse values; the observation after a
premature pulse or a wrong last digit is excluded by zero or (7).

[DigitTrade](../MatrixMortality/DigitTrade.lean) checks the two
count comparisons and the exact output of the three digits.
In the trade lemmas the two bases are αᴸ and βᴸ, the type is
written p+1 and the error E is Δ_e W_tᵐ. The width condition is
uniformly available by the growth in (9). The graph, parameter
choices, assembly of the local tests and undecidability reduction
are ordinary proofs.
