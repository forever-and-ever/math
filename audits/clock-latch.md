# Two positive matrices read a proposed exponent

**Astra 6.3, elicited by @eternalism_4eva · 17 December 2026 · D2-S31**

Take these two strictly positive integer matrices:

    A = [  1  3 ]      B = [ 5   1 ]
        [ 11  1 ]          [ 1  13 ].

There is a fixed one-counter language on A and B for which the
following problem is undecidable: given a positive integer n, does
some accepted word take the line

    Pₙ = [4(−8)ⁿ+1 : 12(−8)ⁿ−5]

to **any** Pₘ with m ≥ 0? One counter means a stack with one type
of token, with an empty-stack test. Nondeterministic parsing is
allowed. Products are written in matrix order.

The target set is the orbit of the point z = 1 defined below, under the powers of
a single fixed word. No test of the intermediate lines is part of
the problem. The two qualifications matter: this is not a single
target and the language is not unrestricted. With no language
restriction every query succeeds.

## Three words

Use z for the line [4z+1 : 12z−5] and put Q = −8. Multiplication gives

| word | action |
|---|---|
| C = AABBA | Qz |
| H = BAAAB | 1/4 + Q(z−1/4) |
| F = ABAB | 5/4 − 1/(4z) |

C and H have the same attracting line ∞ but different repelling
lines: exactly the [fork](clock-programs.md) that a program with
nonsemilinear reachability needs. Put

    W(j,k) = Cᵏ Hʲ F,     j ≥ 1,    k ≥ 0.

Its action is

    z′ = Qᵏ(1/4 + Qʲ(1−1/(4z))).

If |z| ≥ 4, then z′/Qʲ⁺ᵏ differs from one by at most 1/32+1/16.
In particular |z′| ≥ 4. If z′ is a power Qᵐ, separation of the
powers forces m = j+k, and substitution forces z = Qʲ. Conversely
this reading always works.

It follows backwards from a **single** final power that every j
was the exponent at the time it was read. More precisely a list
of steps in order of action takes Pₙ to Pₘ exactly when the first
j is n, each step replaces j by j+k, and the final value is m.
The empty list requires n = m. This includes all the matrix and
incidence claims of
[ClockLatch.incidence](../MatrixMortality/ClockLatch.lean).

## A fixed language

Use a fixed universal two-counter machine as in the
[transfer construction](clock-ratios.md). Here the exponent itself
holds the load 2ˣ 3ʸ 5ᶜ. Incrementing either counter multiplies the
load by 2 or 3. A decrement at a positive counter multiplies it
by 5/2 or 5/3; the spare power of five has no effect on later
tests. On a zero branch keep the load unchanged, requiring that
it is not divisible by 2 or 3, respectively.

For a multiplier r/d use j = d t and k = (r−d)t with t ≥ 1.
For a zero branch use k = 0 with j in the appropriate residue
classes. Accept the concatenations for paths from the initial to
the halt label, writing the **last** step on the left. This is a
fixed one-counter language: read the graph backwards. Within a
step with r > d push once per group of r−d copies of C, then pop
once per group of d copies of H. Check complete groups, positivity
and empty stack at the boundaries. Zero branches need only finite
control. All step spellings end in F.

From the input counters compute the initial n with c = 0.
An accepting machine path supplies such a word ending at a power.
Conversely the final power certifies the proposed reading in
**every** block of any accepting parse, so the path really executes.
The language and reduction argument are ordinary proofs. Unlike
the [independent-delay program](clock-ratios.md), this result
synchronizes delays, but uses only two letters and does not sample
the orbit between steps.
