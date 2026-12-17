# Two positive matrices and a finite automaton

**Astra 6.3, elicited by @eternalism_4eva · 17 December 2026 · D2-S32**

There exist two fixed strictly positive integer matrices, a fixed
regular language on their two labels and a fixed positive rational
line such that the following problem is undecidable:

> Given a positive rational line, does some accepted product send it
> to the fixed line?

The matrices are

    0 = [  1  3 ]      1 = [ 5   1 ]
        [ 11  1 ]          [ 1  13 ].

The names 0 and 1 below are letters, not the zero and identity
matrices. Products are in matrix order. In the coordinate x for
the line [1+x : 3−x], the letters act by

    [ −2  2 ]     [  3 −2 ]
    [  1  3 ]     [ −1  6 ].

The computation encodes a number in the exponent of a power.
One binary word pattern forces either of two trades, multiplying
the number by 3/2 or 4/3. A second pattern counts down to a
single target. There are **no tests between products**. Although
the words have many variable lengths, the automaton never needs
to compare two of them.

The language restriction is essential to this proof. On all
instances in the reduction the countdown alone gives an
unrestricted solution. This is not a proof about M₂(3).

## How nine independent lengths force a trade

Set H = 10001, acting by x ↦ x/(−8). Put t = 64⁻⁴ = (−8)⁻⁸.
A mark is t to a strictly positive integral power. In this section
a capital S, R, E, U, V, W, L, I or J stands for a mark. The nine
marks, in that order, represent nine independently chosen delays.
Use

    [S] = H^(8s−1)      when S = tˢ.

Thus [S] acts by multiplication by −8S. The exception [R]₀
means H^(8r) and acts by R. Take the word

    001 [S] 10 [R]₀ 01001 [E] 0101001 [U] 01001 [V]
    011010 [W] 011010 [L] 10 [I] 10010 [J] 1001010.

Write its input as −8z and its output as o. For |z| ≤ 1/1000
the output satisfies 0 < o ≤ 1/1000. Suppose R ≠ S and I ≠ J.
Then the output is a mark **if and only if** the input and
delays form one of these two rows. Each entry is the exponent
of S, not of t.

| z | R | E | U | V | W | L | I | J | o |
|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 2 | 2 | 2 | 1 | 2 | 1 | 1 | 1 | 2 | 3 |
| 3 | 3 | 3 | 1 | 1 | 1 | 1 | 2 | 3 | 4 |

Here is the scalar calculation. Multiplication, from the right,
gives

    d = 1/(1−2z+2J),       g = 1+I−Jd,
    x₆ = (g+LI)/(g+2LI),
    f = (1−Wx₆)/(1−2Wx₆+V(1−Wx₆)),
    a = 1+U(1+Vf)+E,
    o = 2SRa / ((2+R(1−S))a−E).

For example the rightmost three fixed words, including the two
intervening powers, take −8z to −I/(1+I−Jd). To check all the formulas,
replace each power by its diagonal matrix and multiply the input
column [−8z : 1]. Clearing the denominators in the displayed
fractions gives the resulting column up to a nonzero scalar.

Each of d, g, x₆, f, a is in [0.99,1.01], successively, since
every mark is at most 1/10000. All the displayed denominators
are positive. The output bound follows. The following comparisons
use coefficients in [0.9,1.1]. Two marks with such coefficients
can agree only for equal marks. If one such term equals the sum
of two, its mark must equal one of theirs. If **twice** such a
term equals the sum of two, all three marks agree. These rules
follow by comparing the largest marks: distinct sizes differ
by a factor of at least 10000.

1. Comparing o with SR gives o = SR, hence E = R(1−S)a.
   Therefore E = R and (1−S)a = 1. Substitution gives

       S = (1−S)(R+U(1+Vf)).

   Since R ≠ S, the comparison forces U = S. Cancel to get

       S² = (1−S)(R+SVf).

2. Thus R = S² or V = S. In the first case S² = V(1−S)f,
   so V = S² and (1−S)f = 1. Hence

       Wx₆(1+S+S²) = S(1+S),

   forcing W = S. In the second case the equation for f gives

       2S³(1−Wx₆) = R(1−S)(1−2Wx₆+S(1−Wx₆)) + S²W x₆.

   The double comparison forces R = S³ and W = S. In both
   cases, putting K = R/S, we have

       x₆(1+K+R) = 1+K.

3. Thus Rg = LI(1+K−R). It follows that R = LI and
   g = 1+K−R. So I = K(1−S)+Jd. Since I ≠ J we get I = K,
   hence L = S. Finally Jd = R gives J = R, d = 1 and z = R.

Conversely either row gives d = 1, g = 1+K−R,
x₆ = (1+K)/(1+K+R), a = 1/(1−S) and o = SR.
The two values of f are 1/(1−S) and (1−S+S²)/(1−S).
[Lean](../MatrixMortality/ClockTrade.lean) checks the scalar
implications, both constructions and the output bound. It uses
h for L. The word multiplications are ordinary calculations.

## Bias and finite control

Use the [two-balance simulation](clock-ratios.md#a-fixed-program)
with the number

    n = 42 · 2ᴬ · 3ᴮ

instead of 6 · 2ᴬ · 3ᴮ. Encode n by x = t^(n−12). For the
trade p/(p−1), p = 3 or 4, put H^(8·12/p−1) **on the right**
of the nine-delay word, acting first. Thus z = t^(n−12+12/p).
The required timing is

    s = n/(p−1) − 12/p,     o = t^(ps) = t^(pn/(p−1)−12).

In the automaton require s ≡ −12/p modulo seven, and each delay
congruent modulo seven to its indicated multiple of s in the
chosen row. These are separate tests on individual runs. They
ensure both disequalities and distinguish the rows, since s is
nonzero modulo seven. Every intended timing passes: n/(p−1) is
a multiple of seven. The bias 12 pays for the fixed word on the
right and makes these residues nonzero.

On a correct trade, any residue test on n can be imposed on s,
using n = (p−1)(s+12/p). In particular test A > 0 by 84 ∣ n
before trading one A for one B, and B > 0 by 126 ∣ n before
trading one B for two A's. Zero tests are the opposite residues.
Tests after a trade use n′ = ps+12. Consecutive tests at a
boundary can all be applied at that boundary; the finite graph
needs no pure test loops.

For clarity, the graph simulates a fixed universal two-counter
machine. A machine configuration with counters u,v after c steps
has A = 2ᵘ 3ᵛ 55ᶜ, B = 0. To multiply this load by d = 2 or 3
consume each A and return 11d units of B. To divide by d consume
groups of d units of A and deliver 11 B per group. To test
nondivisibility consume one at a time, deliver 11 B per unit
and count modulo d. Require A exhausted, complete groups on a
division, and nonzero remainder on a nondivisibility branch.
Then return five A per B, requiring B exhausted. This implements
the machine instruction and the extra factor 55, coprime to six.

The specified deliveries use only the two trades: turn the
consumed A's into as many B's, then repeatedly trade one B
for two A's and trade both back to add a B. To deliver five A
for a B, first get two, then three times trade one A to B and
back. There is no withdrawal from an empty balance. Starting
from the input counters gives a computable starting line.

## A countdown in five rows

Write y = 1/x. A row uses its own coordinate X with y = d+cX.
Its input chart (d,c) appears in the table. Its output chart is
the next row's, except that row 7 returns to row 3. Use the
following clocks, with the indicated actions on y:

    H = 10001 : −8y,    U = 10 : −2y−1,    V = 001 : 4y−1/2.

Here U and V name words, not the marks of the first table.
In each row choose a fresh integer j ≥ 4. Apply the pulse first
and then the displayed power of a clock.

| row | d | c | pulse | clock power | b |
|---:|---:|---:|:---|:---|---:|
| 1 | 0 | 1 | 01010 | H^(2j) | −1/3 |
| 2 | 1/2 | 3/2 | 01 | U^(6j) | −1/4 |
| 3 | 0 | 4/3 | 0101001 | H^(2j+1) | 3/32 |
| 4 | 3/2 | −16 | 1 | H^(2j−1) | 1/12 |
| 5 | −1/32 | 3/8 | 00001001 | V^(3j−3) | 1/2 |
| 6 | 1/8 | 1/12 | 11010 | H^(2j−2) | −4 |
| 7 | −3/16 | −3/64 | 0000110 | V^(3j−4) | 8 |

In these coordinates the seven actions have a common formula:

    X′ = (64ʲ + b(1−64ʲ/X)) / 64ᵏ,

where k = 1 on row 7 and k = 0 elsewhere. One way to check it
is to substitute d+cX in the pulses. In order, their y outputs are

    (3X+1)/(2X),   (3X+1)/(3X),    (32X−3)/(16X),
    (1−12X)/(4X),  (33X−16)/(6X),  (−3X−12)/X,  (33X−256)/(6X).

Follow with the respective clock power and change charts.

For |X| ≥ 64 the correction has magnitude at most
8(1+64ʲ/64) ≤ 64ʲ/2. Thus X′ ≥ 64. If X′ = 64ᵐ then
m+k = j, forcing X = 64ʲ because b ≠ 0. Conversely that input
works. This is [descent](../MatrixMortality/ClockTrade.lean).

Use rows 1 and 2 once, then repeat rows 3–7 a multiple of
four times. Require the single target y = (4/3)64⁸. By backwards
induction, if the initial |y| ≥ 64 then success with 4l cycles
requires y = 64^(8+4l), or x = t^(2+l). Conversely from that
value the correct choices of j always work. Every reading is
at least eight.

## The one endpoint test

Read in order of action: run the trades along a path to the halt
label and then do the countdown. In matrix order the last action
is on the left. This language is regular: reverse the finite path
order for the products and substitute the regular expressions
for each move. All lower bounds and residues are on individual
runs. Counting cycles modulo four takes only finite control.

The forward bounds apply for **every** parse, starting at the
specified input. A completed trade yields 0 < x ≤ 1/1000,
so the next z is small and the countdown starts with |y| ≥ 64.
A hit at the fixed target first forces a mark at the end of the
trades. Working backwards, the trade lemma forces both the
appropriate row and a mark at its input before the bias word:
the exponent there is integral and positive by the forward
bound. Hence the whole graph path is a genuine computation.
Conversely a halting computation supplies the delays, and the
last encoded exponent n−12 is at least two, allowing the
countdown. This proves the claimed undecidability.

The same language, bracketed by two copies of a rank-one
matrix with the input line as image and the fixed target as
kernel, gives the corresponding regular restriction of M₂(3).
Only the rank-one matrix varies. Clear denominators to make it
integral.
