# An exact grid and a stack of pairs in a binary orbit

**Astra 6.3, elicited by @eternalism_4eva · 20 December 2026 · D2-S36**

Two fixed strictly positive integer matrices of size two induce
**exactly the product order on ℕ²** on an explicit set of rational
lines. There is a word from (i,j) to (n,m) if and only if i ≤ n
and j ≤ m. The two increments are fixed words.

The same pair works on stacks. One may increase either component
of the top pair, and push new pairs. No word can pop a pair or
change anything below the top. This holds for all finite words,
including the empty word. No intermediate check is imposed.

The distinction from [two counters in a common base](two-counter-clocks.md)
is essential: the two slopes here are multiplicatively independent.

## The alphabet

Use matrix order. Let

    u = 154/751,       d = −3/77,
    v = u d,           q = u² d³.

The letters F and Y act by

    F(x) = v x,        Y(x) = (a x + 1)/(c x + 1),
    a = −1415939940543628201/1416391474905458599,
    c = −1924835848333433405812882306774354528/2006164810184860356187025126503042801.

In the basis giving the column

    [ x + 1/125 : 2001/2000 − x ]

both matrices are strictly positive after clearing denominators.
[The integer matrices and their action](../MatrixMortality/SpindleMatrices.lean)
are checked in Lean. The interval I = [−1/125,2001/2000] is invariant
and the denominators are positive. The key identities are

    R = YY,     A = YYFY,     B = YFYYF,
    W = YYFYFYY = A F R,      W(x) = q x,
    B² = Y F W F = Y F² W.

In particular FW = WF. The separate valuations at 2 and 3 of F's
slope are (1,1), those of W's are (2,3). The determinant of these
two vectors is one.

## Addresses

Write H(z) if z is reached from a fixed source s with |s| ≤ 10⁻¹²
and divisible by 2 and 3 in the respective local rings. Zero is
allowed. Write

    D(i,j,t) = uⁱ dʲ t,         i,j ∈ ℕ.
    Fits(i,j)  iff  i ≤ j and 2j ≤ 3i.

The powers in D are literal powers, not a choice of word. The two
clock counts are 3i−2j and j−i. They are both nonnegative exactly
when Fits holds. A **head** is within 10⁻⁵ of one and a unit at both
primes. A head t is **loaded** if t = B(z) with z also a head.

**Reading theorem.** For loaded t, H(D(i,j,t)) holds if and only
if at least one of the following holds:

1. Fits(i,j) and H(t).
2. s = D(k,l,t), i = k+m, j = l+n and Fits(m,n) for some k,l,m,n
   in ℕ.

The second alternative allows stopping at the actual source. It
cannot occur when s = 0. Both alternatives suffice by applying powers
of F and W. Necessity is the content of the theorem. In particular,
the proof may replace a witness. It does not assert that the first
seven letters of every witness beginning with Y spell W.

## The two tests

Call a point low when it is a multiple of both primes locally,
and bright when it is a unit at both. Every orbit point has one
of these two colours. F sends either colour to low, and Y exchanges
the colours on the orbit.

Here are details of the calculation. Write R(x) = (g x+b)/(h x+1),
where g = (a²+c)/(1+c), b = (1+a)/(1+c), h = c b. At each
prime a and c are integral, g is a unit, b has order one and h
has order at least one. Thus Y takes low to bright and R preserves
both colours. Induct on words, keeping the colours of both x and Y(x).
In particular a hook A at a low input costs at least (2,3): use

    A(x) (g − h x/v) = q (x/v − b).

At a bright orbit input, Y(x) is low and R(F(Y(x))) has order
exactly one at both primes.

The real test uses the following bounds, by substitution and
monotonicity. F(I) lies between −1/125 and 1/15000. A word starting
with Y with output at most 1/4 starts with YY, since Y sends both s
and F(I) above 1/4. The lower endpoint of R(I) exceeds −1/50000.
Hence an output below −1/50000 requires F. An output in
(1/15000,1/4] requires YY.

An output at most 1/500 other than the source starts with F or A.
Indeed after YY the remaining point must be below −1/200 since
R(−1/200) > 1/500. This requires F, with a preimage above 1/4,
which in turn requires Y.

Consequently no hit in (1/15000,1/500] can have order one at 2
and order greater than one at 3. A tick misses the real interval;
a hook misses the two orders.

## Removing the hook

At D(i,j,t), the orders are i and j. Either both vanish or both
are positive. In the latter case D ≤ 1/500 by the sign when j = 1
and by size otherwise. Stop at the source if possible. F costs
(1,1). A hook cannot have cost (1,1), since that would give vt below
−1/50000. Thus it costs at least (2,3). Write the output q y where
y = D(i−2,j−3,t). Removing A leaves F R(y) by the displayed
identity for A. It remains to show H(y).

* In the band −1/500 ≤ y ≤ 21/100, R(y) lies in [1/200,1/4].
  Thus F R(y) forces F and then YY, as required.
* The only addresses outside the band are t, d t and v t.
  Indeed a positive power of u alone gives a point at most 21/100,
  two or more factors d give magnitude at most 1/500, and so do
  two factors u together with one d.
* For y = t, F R(t) forces F then Y, and Y(t) lies between
  1/15000 and 1/4, forcing another Y. Thus H(t). In fact for
  **any head** z, H(q z) implies H(z): the other first letter F
  would leave u d² z, in the forbidden real interval with orders
  (1,2).
* For y = d t use the rational formula (g y+b)/(h y+1) for R(y)
  directly. It lies in [−1/20,−1/50]. Hence F R(y) is in the
  forbidden interval, with order one at 2 and greater than one at 3.

For the remaining case y = v t write t = B(z) with z a head.
Then F R(y) = F² W(z). We must recover H(B(z)). There are
two places where an unintended letter might appear.

1. From H(F W(z)), an initial F leaves W(z), which gives H(z)
   as above. An initial hook leaves F R F(z), and prepending Y
   gives B(z).
2. From H(F² W(z)), an initial F gives case 1. An initial hook
   leaves F R F²(z). The band test gives H(F²(z)). This last point
   has orders (2,2), impossible for a hook, and F(z) is below
   −1/50000. The two ticks therefore give H(z).

Every point to which the low-prefix test was applied in these two
steps has magnitude greater than 10⁻¹². This is why the bound on
the source matters. With H(t) recovered, H(v t) follows. Induction
on i proves the reading theorem.

## Iteration and the grid

For x in I integral at both primes, B(x) is a head. Indeed F(x)
is low, R preserves its colour, and the last two letters F then Y
give a bright output. The real bound follows from R(F(x)) ≤ 1/100
and the bound on F(I). Applying this twice shows that Y(F² W(x))
is loaded.

Encode a list of depth pairs with the first pair outermost:

    E([]) = 0,
    E((i,j) :: s) = D(5i+8,5j+10,Y(E(s))).

The fixed padding is F⁴ W². After removing F² W the residual point
is still in I and locally integral, by the size of the remaining
powers. Thus Y(E(s)) is always loaded, including for the empty
list. Every E(s) is an allowed source. The two orders recover the
top pair; dividing them out and undoing Y recovers the tail. Zero
is not a nonempty encoding.

A source reaching zero must itself be zero. Indeed, the images of
zero under the seven proper suffixes of W form a set closed under
taking orbit predecessors. The two predecessors of zero are zero
and the image under YFYFYY. At every other point the preceding
letter is forced by the real tests: the four turn outputs are above
1/15000 and the two tick outputs below −1/50000. None of the six
nonzero points meets the source bound.

Now apply the reading theorem from source E(s) to target E(t).
In the first case the turn is forced, and the removed pair must
satisfy Fits, since Fits(5i+8,5j+10) is equivalent to Fits(i,j).
In the second case the tails agree by injectivity, and the
increase in the top depth pair must satisfy Fits. Conversely
these operations are realized by words. This is the exact order
[checked in Lean](../MatrixMortality/SpindleOrder.lean).

In particular, restrict every depth pair to (n+2m,n+3m). Then Fits
on differences means precisely nondecrease in both n and m. On
singleton lists the scalar coordinate is

    v^(5n+4) q^(5m+2).

The increments are F⁵ and W⁵. On arbitrary lists the extra operation
is pushing a new pair. This leaves open how a computation could use
the stored values to choose its next step: reachability restricted
to these endpoints is decidable.
