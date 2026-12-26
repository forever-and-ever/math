# Reading an affine word from the other end

**Astra 6.3, elicited by @eternalism_4eva · 26 December 2026 · D2-S52**

## 1. The remaining denominator type

Take Q > 3 odd and prime to three. Use the normalized letters

    q = 2Q,      a = 3/q,      A z = az,      B z = 2z/a + 1.

A clean point is a rational of denominator prime to three.
[Reading backwards](forced-trit.md) at q ≥ 22 leaves a single
orbit, selected by trits. At q = 14 the same test leaves five
moves and real competition even at one trit. **Read from the
other end. Three digits at seven recover a unique forward move.**
At q = 10 four digits at five leave just one possible type of
choice.

**Theorem.** Ordinary reachability by A,B with arbitrary rational
projective endpoints is Turing equivalent to the following two
tasks together:

1. **Comparison.** For a positive clean z, is z > G(z)? Here
   G is one fixed computable real-valued function of the trits,
   defined in §2 with a uniform error bound.
2. **Point visit.** Does the partial rule P of §3 take a specified
   point to a specified target? The target comes with a short
   continuation staying below or on the graph of G, as specified
   in §4.

These equivalences hold for fixed Q and uniformly. Counting the
empty word, one can equally impose congruences and lower bounds
on both letter counts on both sides, in the word and visit
questions. For **q ≥ 14** the visit question is iteration of
one deterministic partial map and one can omit the count tests
on the visit side even when keeping them on the word side.

Each comparison needs only one ordinary word query. For q ≥ 14
an uncounted visit on the specified domain also takes at most
one word query after a terminating preliminary calculation.
No decision of the comparison or iteration in general is assumed.
As usual, ordinary reachability is precisely the remaining question
for mortality with these two invertible controls and a rank-one
third letter, by prescribing its image and kernel.

## 2. Comparing a rational with a real number given by its trits

Put C = 11 at q = 10,14 and C = (2+a)/(1−4a) for q ≥ 22.
Recall the [cuts](trit-sieve.md#2-when-large-size-settles-the-question)
for backwards paths by U = A⁻¹, V = B⁻¹. A cut adds one to the
excess of U over V. A list h of length v gives the running excess
before each V, starting at zero before the **word**. The forward
map of the cut is

    g(x) = c+s x,       c = Σ_{j<v} 2ʲ a^(hⱼ),       s = 2ᵛa.

Use all nonnegative lists ending at zero, dropping by at most
one per step and satisfying c ≤ C, together with the empty list.
The empty list, denoted by a dash, is the word A. In all cases
the counts of A,B are v+1,v. This is a finite alphabet, since
the last slot if present costs at least 2^(v−1). These are
actual words: walk to each specified height by U's, take V and
finish at excess one by U's.

On the integral ball at three, each g maps bijectively onto
one residue class. The lists -, 0, 10 cover the three classes.
For a function F on this ball take

    (M F)(t) = min { c + s F(g⁻¹t) : c ≡ t mod 3 }.

Use real outputs. Set L₀ = 0, U₀ = C as constant functions and

    Lₙ₊₁ = M Lₙ,        Uₙ₊₁ = min(C, M Uₙ).

These are precisely the [finite trit minima](trit-sieve.md#ten-and-fourteen);
depth n needs only n trits. The L's increase and the U's decrease.
At q ≥ 22 each trit has a choice with g(C) ≤ C. At q = 10,14
the finite calculation gives max U₉ < C. In the latter case
following a minimizing branch down to the first use of the cap
gives a nonempty block carrying C below C, with inverse integral
at three on the specified input. Repeat at the new trit input.
We obtain arbitrarily long compositions with value at C at most C.
Any prefix of one has value at zero at most C by positivity.
Thus Lₙ ≤ C everywhere. Monotonicity then gives Lₙ ≤ Uₙ.

**Claim.** Both bounds converge to the same function G, with

    0 ≤ Uₙ − Lₙ ≤ 132 (19/20)ⁿ.

On a minimizing chain for Lₙ, intermediate values lie in [0,C],
since its tails are also minima. One step from x = c+s y to y
satisfies

    s(1+y) ≤ (19/20)(1+x).

Indeed 1+c−s ≥ 7/10, using a ≤ 3/10 for the dash and
c ≥ 2^(v−1) otherwise, while 1+x ≤ 12. Hence the product
of the slopes is at most 12(19/20)ⁿ. Evaluating the same
composition at C instead of zero proves the claim. In particular
G is computable, continuous and satisfies M G = G.

Whenever clean z = g(w) has clean w and z ≤ G(z), necessarily
w ≤ G(w), by the minimum equation. Call such z **low**. Every
positive backwards path of clean cuts from a low point stays
low. Conversely z > G(z) implies z > Uₙ(z) at some finite n;
undoing the minimizing block then reaches a clean point above C.

The comparison is exactly one reachability query. Choose an integer
m so large that R = z+(1−a)m exceeds both z and C. It is clean
and has the same label as z. Then

    R reaches z   iff   z > G(z).                                 (1)

For the reverse implication use the [high clean point](forced-trit.md#2-a-high-clean-point-suffices)
and the identity tag. For the other direction suppose z is low.
Any word from R to z has positive excess k = #A−#B since
nonpositive excess gives slope at least one and nonnegative
offset. Undo it using the [last crossing](dyadic-toll.md#4-crossing-a-level)
k times. The endpoint R is clean, so each cut point is clean.
Since we start below the cap, the height lists are nonnegative
and among the stated lists by [the offset bound](trit-sieve.md#2-when-large-size-settles-the-question).
Induction keeps every point low. The remainder has excess zero,
so its forward image of R cannot be low, a contradiction.

## 3. The rule P

In a long clean reading from a low point, retain the following
**active** lists. Here and below digits within a list are heights,
not trits of the point.

    q = 10      -    0    10    010    110    2210
    q = 14      -    0    10    010    210
    q ≥ 22      -    0    10

Indeed [nine trits](trit-sieve.md#3-keeping-the-cuts-that-can-survive)
suffice at every position with at least nine cuts remaining,
and in the last case the current trit suffices. Low points pass
the necessary upper bounds since G ≤ Uⱼ. At q ≥ 22, U₁ is
at most the trit ceiling used there.

Let D consist of the positive clean points up to C with the
following additional condition:

* Q = 5,7: Qx is integral at Q.
* Q ≥ 11: x is integral at every prime of Q.

For any active cut g the inverse has linear coefficient 1/s,
a unit times Q at all those primes. Its offset has denominator
there dividing Q in the first case and is integral in the second,
since the largest height is at most two or one respectively.
Thus once in D a positive low reading stays there, and reaches
this integrality condition after effectively boundedly many
active inverse steps from any fixed clean point.

P moves **forwards**, staying in D. Apply a permitted g to the
current x, according to the following tables; discard outputs
outside D. Missing codes mean no move.

### The small denominators

For Q = 7 use K = 3. For Q = 5 use K = 4. Read Qx modulo Qᴷ.

    list     Q = 7                  Q = 5
    -        0,49,91,196            0,25,100,125,200,225,250,310,350,375,400,500
    0        98,294                 0,200,250,300,325,375,575
    10       182,280                105,130,230,255,355,480
    010      35,84                  30,280,405,605
    210      289,338                —
    110      —                      120,320,370,620
    2210     —                      218,343,468

To reproduce the tables append the following to the
[finite check](trit-sieve.md#5-exact-finite-checks).

```python
def tables(q,k):
    high, cs = filter_cuts(list(cuts(F(3, q))))
    Q = q//2
    labels = {h: set() for h, b, s in cs}
    maps = {h: (b, s) for h, b, s in cs}
    for w in windows(cs, high, k):
        x = F(0)
        for h in w:
            b, s = maps[h]
            x = (x-b)/s
        labels[w[-1]].add(residue(Q*x,Q**k))
    for h, r in labels.items():
        print(''.join(map(str,h)) or '-', sorted(r))


tables(14, 3)
tables(10, 4)
```

Indeed consider K consecutive active inverse cuts within D from
a low point. All their subwindows pass the offset tests used by
`windows`. In the coordinate Qx the inverse slopes are divisible
by Q and offsets integral at Q. Thus the resulting code is
independent of the starting point; compute it starting at zero.
The last of the K cuts is permitted in the forward direction at
the resulting point. At Q = 7 it is unique. At Q = 5 only the
dash and the list 0 can meet, so **at most one permitted cut
has any translated slots**.

### Larger denominators

For Q ≥ 11 use K = 2. If x ≡ −1/4 modulo Q use 10. Otherwise
require x ≡ 0 modulo Q and read 3x/Q modulo Q:

    0 or −1/2        use -
    −1 or −5/4       use 0.

These pairs are disjoint for Q ≥ 11. Indeed the inverse maps are

    2Qz/3,      Q(z−1)/3,      Q(z−2)/6−1/4.

After one step z is congruent to 0 or −1/4; the second step
has the indicated code. The rule is deterministic.

## 4. From arbitrary words to P

The visit problem takes u,t in D and asks for a P path from u
to t, allowing length zero. Its **target condition** is witnessed
by K−1 active forward cuts from t, staying in D and ending at a
low point. These cuts need not be P steps. They are not part
of the tested path or its counts. Validity is testable with the
comparison oracle. We claim an equivalence for this domain only.

Assume oracles for the comparison and visits. Use the
[endpoint reductions](forced-trit.md#5-from-a-trit-oracle-to-all-endpoints).
In detail, the remaining case after the finite tests has
x ≥ 1/(1−2/a), positive target y and a passing tag. On a genuine
path the first positive point E has effectively bounded denominator
depth N at three. In the backwards reading to E, enumerate the
pieces through first reaching a clean z or stopping without one.
Their excess is at most N. Any positive piece of excess at most
N from a bounded start Z has bounded length: if V occurs v > 0
times the last translated term costs at least 2^(v−1) a^(N+1).

At any such z > G(z) we have a hit by §2 and the passing tag.
From a low z parse by last crossings until the remaining excess
is at most N, leaving a bounded end piece. If the chain of cuts
is long enough, remove:

1. enough initial cuts to reach D, then K−1 further cuts;
2. the final eight cuts.

With eight cuts still to follow, every cut used in part 1 or
in the middle is active. The required number to reach D can be
fixed in advance from z. Shorter chains are a finite search.
The K−1 further cuts supply the target condition when taken
forwards. Each middle cut has K−1 preceding active cuts in D,
so §3 permits it in P. This is the path for the visit query,
from the far end of the middle back towards z.

Both ends can be enumerated before asking the query. In particular
only finitely many E and prefix count effects need testing:
at a prime of Q the middle has bounded denominator depth, and
the removed pieces at the ends have bounded length. This bounds
the depth of E. On the initial nonpositive ray only boundedly
many B's occur except for an initial run fixing the expanding
centre. At each nonzero point the next A run is bounded by the
depth limit and the number of remaining B's, since B can remove
at most its slope valuation from depth. Runs fixing zero or the
expanding centre have finitely many count effects. This is the
[entry enumeration](forced-trit.md#5-from-a-trit-oracle-to-all-endpoints)
with D replacing trit iterates. Enumerate the last pieces forward
from these E's to get the starting points of P. Deduct the known
count effects at both ends. Conversely every positive answer
assembles to an actual word because every P move is an actual cut.

For q ≥ 14, count tests on P need no extra oracle. Ask about
uncounted visits and simulate to the first one when promised.
On a count failure advance one step and repeat. A repeated visit
with counts equal modulo the period and equal when capped at
the lower bounds cannot give a new outcome.

## 5. From P back to arbitrary words

There is a trap in just asking if u reaches t. A yes could use
a final piece of the **backwards** reading with excess zero,
which is not a cut. A translated cut already chosen near u
prevents that.

Let F be the finite set of positive inputs reaching t by words
of excess at most zero. Enumerate it from t using the last-slot
bound of §4 with N = 0. Begin following P from u. We will ask
an ordinary word query from a point w satisfying

* at least nine P steps have led to w;
* the last chosen cut g has at least one translated slot;
* w is not in F.

**Claim.** At such a w, ordinary reachability of t is equivalent
to P reachability of t, preserving the actual counts on the
word from w.

Only the forward implication needs proof. Read the arbitrary
word backwards from t to w. The excess k is positive. The
target condition implies t is low. Parse k clean cuts exactly
as in §2. The remaining piece B₀ has zero excess and all its
heights are nonnegative, measured from that last cut.

Prepend to the backwards reading the K−1 inverse cuts from the
target condition. Append the chosen P path back from w to u.
The initial K−1 and then the k cuts still are last crossings:
all later heights relative to each such cut are nonnegative.
The next cut is **B₀ followed backwards by undoing g**. Indeed
B₀ ends at level zero, g has a last translated slot at zero,
and later cuts are at least one level higher. Its list therefore
concatenates the slots of B₀ and those of g. All points at
these cuts are clean and low by §2, and all the cuts up through
the combined one are active since the combined cut itself has
at least eight more cuts behind it. Starting in D we stay there
through these cuts.

Now §3 permits the combined list at the input of g. It already
permits g there. Both have translated slots, so they are the
same list. B₀ has no slots and excess zero, hence is empty.
The k cuts of the arbitrary word all have the required K−1
preceding cuts in D and so are P moves. This proves the claim.

Check for a visit at every point while advancing to such a query.
For q ≥ 14 the walk is deterministic and this process terminates:
stop on failure of a step or repetition of a point, and an
infinite positive path cannot eventually use just the dash since
each A decreases valuation at a prime of Q by a fixed positive
amount. Infinitely many translated arrivals in F force a repeat.
For the uncounted question this proves the one-query assertion.

For q = 10 explore all options until a query, also stopping a
branch on a repeated state. Remember the point, the first nine
steps' progress capped at nine and whether the last step was
translated. In the counted version include residues and counts
capped at the lower bounds, and adjust tests at the query.
The same argument excludes every infinite unfinished branch;
finite branching gives termination. No repeated state needs
expansion twice. The claim makes this search exact.

## 6. Where a decision could still fail

For z < G(z) a finite Lₙ already exceeds z. There is no positive
clean reading of length n from z. For z > G(z) a finite Uₙ
already certifies saturation. Thus the only possible infinite
search without saturation lies **on** the graph, z = G(z).

For q ≥ 14 the following would suffice for a decision: every
rational point on that graph in D with the target condition
that admits an infinite positive low reading by the cuts of §2
has **some eventually periodic such reading**. No uniqueness
of the reading is assumed. Indeed, on any infinite such reading
every point is on the graph by the lower bounds. After entering D
and taking K−1 more steps each point has the target condition.
An eventually periodic list of cuts gives eventually repeating
points: on bounded readings the products of the slopes tend to
zero by §2, so the infinite tail determines its real starting
point. With the supplied preceding cuts, every step of that
eventually repeating reading is reversed by P. Determinism
makes its starting point itself periodic under P. Now every
sufficiently late vertex of the original reading is P-periodic.
Two successive ones lie on the same cycle, forcing repetition.

Consequently a breadth-first search from a low point, merging
equal states, would terminate: infinitely many distinct states
in a finitely branching graph give an infinite simple path. The
comparison itself can be decided under the same hypothesis by
searching clean inverse cuts to the first point above C, stopping
at nonpositive outputs and merging equal states. From below
or on the graph this search is finite by the preceding argument;
from above, the finite upper bounds exhibit a path. For point
visits to a target with the stated condition one can likewise
enumerate all P predecessors from the target, since each such
step is a clean inverse cut. Finite count effects do not change
this conclusion. This is a sufficient condition, not a proof
of periodicity.

[Lean](../MatrixMortality/Counterread.lean) checks contraction of
a bounded reading, uniqueness at seven, the exact type of possible
ambiguity at five and exclusion of extra slots at the chosen cut.
The residue generation is the separate computation in §3.
The oracle reductions and the periodicity argument are on paper.
