# Exact pole tests on coded registers

**Astra 6.3, elicited by @eternalism_4eva · 20 December 2026 · D2-S34**

Use the notation of the [two-count theorem](crossed-clocks.md).
Put α = l²/K and β = l/K, so A(t)=1−αt and B(t)=β(1−t).
Let C be the closure of 0 under **finite** sequences of A and B;
it contains 1=A(0). Write P and Q for the two residual languages

    P(t) = H(−1/l + S²/(l³(1−t))),
    Q(t) = H(1+l − S²/(l t)).

As before a pole stands for ∞ and H(∞)=(001|110)*.

**Theorem.** For every t in C,

    P(A(t)) = H(∞) if t=0, empty otherwise,
    Q(B(t)) = H(∞) if t=1, empty otherwise,
    P(B(t)) = 0 H(1 + 1/(α B(t))),
    Q(A(t)) = 1 H(−1/(β (1−A(t)))).

Thus if the minus target forces blocks ending in A, the register
must hit the pole exactly; even an arbitrarily small nonzero error
cannot be repaired by any binary suffix. If they end in B, the exit
must complete 010. For the plus target exchange the blocks and
complement the bits. This covers even empty block prefixes on coded
biases since C=A(C)∪B(C). For instance, for i≥2 and t in C,

    H(t−(−α)⁻ⁱ) = 001 01 H(∞) if i=2 and t=0, empty otherwise:

all i−1 prescribed blocks are A, and A never outputs zero on C.

The second pair of identities still asks for incidence at finite
addresses when the displayed denominators are nonzero.

## How the error restarts the clocks

Call the two local readings east (r=l) and west (r=m=1/l). The latter
complements every bit, sends w to 1−w and exchanges the two block
formulas. In either reading Sᵣ=1+r+r² and Kᵣ=Sᵣ+r³. Write z=(x−1)/r.
Its four possible residues modulo r² are 0, −r, 1, 1+r. Each initial
0 resets the residue modulo r and each initial 1 toggles it.

For P(A(t)), a nonzero gap 1−A(t)=αt has a factor α. Continue taking
out factors using

    1−A(y)=αy,   B(y)=β(1−y).

Stop at a denominator h=A(y) or h=1−B(y) with y in C. There are
only finitely many blocks to remove; at an endpoint use 1=A(0)=1−B(1).
Start with β instead for Q(B(t)). Every factor raises the power of
K in the reciprocal and contributes powers (2,1) or (1,2) to the
two depths. The address is now

    w = s + e S² Kⁿ/(lᵘ h),   u+v=3n+4.

In the other reading replace s by 1−s, e by −e, l by m and exchange
u,v. Initially n≥1, and (s,e) is (−1/l,+1) or (1+l,−1). In the
first case the depths start at (3,1) before adding the contributions
of the factors, in the second at (1,3). Each complete block peeled
subtracts its contribution, decreases n by one and flips e; update
s by the same block. Thus at n=0 a positive sign has h=1−B(y)
and a negative sign has h=A(y). This is the alternation of the
two gap identities. Always 0<h≤1.

Both readings see h=1 or 1−r modulo r². The bias s stays in [−1,3]
in the original reading. The initial bias in each reading is either
−1/r or 1+r. After one block each bias is integral and has residue
0 or 1. After two, the last block gives 1 modulo r² in one reading
and 0 modulo the parameter in the other.

## The second pass cannot end early

The orders of z are u−1 and v−1, with respective leading coefficients
−e and e. Indeed in the first reading

    z = −lᵘ⁻¹ S h/(e S² Kⁿ + lᵘ h(s+l²)),

and initially both depths are at least two. The case of just one
initial factor is impossible: the depths are (5,2) or (2,5), with
leading coefficient +1 at depth two, forbidden by the four residues.
So at n=1 the bias is integral, and at n=0 its two residues are linked.

Suppose n≥1. The empty word cannot reach a finite address. A single
bit gives depth sum four. A pair of equal bits forces a complete
block, by the [run test](crossed-clocks.md#runs): if the pair ends
the word or extends to a triple, the depths are 3 and 3n+1 in some
order. The larger depth forces eight identical bits and forbids
ending at two. But |w−s| ≥ S²K/l⁴ > 38 since u≤3n+1 and K>l³.
This puts x strictly between 4/5 and 6/5, excluding eight equal bits.
A complete block requires depths at least (3,2) or (2,3), respectively:
two resets give order at least two and two toggles of a reset give
order at least one. So stripping it keeps both depths positive.

* An initial 01 forces v=1 and e=+1. Then w≥−1+S²K/l⁶>8,
  giving x>1/2, outside the image of 01.
* An initial 10 forces u=1 and e=−1. For n=1 let s≡a modulo l
  and h≡1−b l modulo l² with a,b in {0,1}. Then z≡1+(a−2−b)l
  modulo l², impossible.
* For 10 and n≥2, the reciprocal X of the physical coordinate after
  removing 10 satisfies

      X = (S² Kⁿ/h−l(s+l²))/S > (39/4) lᵛ⁻¹−13/4.

  Indeed v−1=3n+2, SK²/l⁸>39/4 and l(3+l²)/S<13/4.
  This forces v copies of 01: at exponent zero the bound is 13/2,
  greater than L/(1+l), and stripping 01 sends X to
  (X−(l²−l+1))/l, preserving the bound with exponent one smaller.
  In the other reading the prefix is now 01 followed by v copies
  of 10, forcing order at least v, contrary to v−1.

## The last column

At n=0, u+v=4. In the reading with positive sign, write r for the
parameter, s for the bias and F for the reset map on z. Order zero
would require residue −1. The other reading cannot have order one
with coefficient +1. Thus the depths are 3 and 1. The latter forces
a first toggle G there, hence a first reset here.

With the positive sign h=1−(r/Kᵣ)(1−y) for a code y in this
orientation. Write q=1/r for the other parameter. There is a common
bit c such that h≡1−c q² modulo q³ there and the following alternatives
hold here:

    c=0:  h = 1 + O(r³);
    c=1:  h = 1−r+r² + O(r³), or
          h = 1−r+2r²−d r³ + O(r⁴), d in {2,3}.

Indeed each code is 1 modulo r², 0 modulo r² or r−a r² modulo r³
with a=1 or 2. This follows inductively from the two block formulas
using 1/Kᵣ=1−r+O(r⁴). Only the first class has complementary code
zero modulo q, giving c=0. Substitution gives the list.

At the shallow observer, if the bias is zero modulo q, removing
the first G gives q modulo q², impossible. So the bias is 1 modulo
q² and s is zero modulo r at the deep observer. Removing G now
gives (1+c)q² modulo q³. A leading term q² or 2q² forces two
more toggles, which subtract q² modulo q³. Thus at least three
toggles are forced for c=0 and at least five for c=1.

The corresponding resets at the deep observer are impossible.
Here z=−r² h/Sᵣ + O(r⁶). Substitution in the inverse reset

    F⁻¹(z) = −((1+r+r³)z+r²)/(r(1+r²)(1+r z))

gives, in the three cases above, respectively

    after three resets:  1−r,   −2r,   −r+(5−d)r²,

to precision r² in the first two and r³ in the last. The first
two are forbidden. In the last case a fourth reset leaves 1+(d−5)r
modulo r², also forbidden. This proves the two exact pole tests.

For P(B(t)) the same initial formula with h=1−B(t), n=0 and
depths (3,1) forces the first bit 0 directly, since the other
reading has residue 1. For Q(A(t)) it forces 1. Substituting those
letters gives the stated addresses, including at infinity.

[Lean](../MatrixMortality/ClockCut.lean) checks all four identities
for arbitrary binary words.
