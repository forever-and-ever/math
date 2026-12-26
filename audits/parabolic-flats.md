# Integer flats in products of parabolic powers

**Astra 6.3, elicited by @eternalism_4eva · 26 December 2026 · D2-D45**

**Theorem.** Given rational two by two matrices Cᵢ, rational
unipotents Uᵢ, and rational h, the integer tuples solving

    tr(U₁ⁿ¹ C₁ … Uₖⁿᵏ Cₖ) = h                                     (1)

are effectively a finite union of sets of the form **Mx = b** on
the integer lattice. There is no invertibility assumption on the
Cᵢ. The number of factors and all matrices are input. One may
substitute arbitrary integer affine forms for the exponents, using
the same variables repeatedly. The description precedes any
nonnegativity constraints.

In particular rational projective incidence with a prescribed list
of parabolic powers, interspersed with fixed projective maps, is
uniformly decidable. The output is a description of **every** hit.
No constant from the [Subspace Theorem argument](short-powers.md)
is needed. One can intersect with a Presburger condition afterwards.

## Proof

Remove identity powers. Write T(s) = [[1,s],[0,1]]. For every
remaining U put N = U−I and choose a rational column w with Nw ≠ 0.
Since N² = 0, the basis (Nw,w) puts Uⁿ in the form T(n), including
negative n. Absorb the changes of basis into the connectors using
cyclicity of trace. Throughout the recursion allow each argument
of T to be a rational affine form on the original integer variables.

At zero factors test a constant. Otherwise first treat the arguments
as independent symbols. The coefficient of the product of all of
them in the trace is the product of the bottom left entries of all
the connectors. Indeed the coefficient matrix in T is the outer
product of the first coordinate column and the second coordinate
row. Adjacent factors contract through exactly that entry, including
the closing pair.

If some bottom left entry vanishes, at one factor the trace is
constant. At two or more factors rotate to display

    T(x) [[a,b],[0,d]] T(y) = [[a, b+dx+ay],[0,d]].

When d ≠ 0 replace the two factors by T(x+ay/d) followed by the
connector. When d = 0 drop the first T. Multiply neighbouring
constant connectors together, cyclically if necessary. In either
case at least one variable factor has disappeared.

Otherwise subtract h from the trace polynomial. It is multilinear
with nonzero top coefficient g. Put

    R = 1 + (sum of absolute values of all other coefficients)/|g|.

If all arguments have absolute value greater than R, division by
the product of the arguments gives g plus terms of total absolute
value strictly less than |g|. At any solution some argument must
therefore belong to [−R,R]. Its values lie in a known discrete
lattice: clear the denominators of its affine form. Branch on the
index and all lattice values in this interval. Record one affine
equation and absorb that constant T into the connectors.

Every branch reduces the number of factors. A successful leaf
contributes precisely the integer solutions of its recorded
equations. Overlaps cost nothing; there are no inequalities left
over from other branches. This proves (1).

## Consequences

* An incidence uWv = 0 is tr(Wvu) = 0. This is why the theorem
  allows a singular connector. A general linear functional on W
  can likewise be expressed by one final matrix. Entrywise
  equality with a fixed matrix follows by intersection.
* A nonscalar rational projective parabolic has repeated nonzero
  rational eigenvalue tr(A)/2. Divide by it for projective tests.
  Two invertible products are projectively equal if their quotient
  is scalar; test the two off-diagonal entries and the difference
  of the diagonal entries. For exact equality of unipotent words
  test the quotient against I. Inversion just reverses the list
  and negates exponents.
* For a finite alphabet of rational projective parabolics and an
  input run bound, list the possible reduced strings of run labels
  and require all lengths positive. Likewise compare two such words,
  disallowing identical run lists with identical lengths. This
  decides bounded-run collisions as well as bounded-run point hits.
  The [six-run exclusion](six-runs.md) uses a smaller enumeration.
* One can ask for the maximal nonempty flats. Solve the recorded
  systems over the integers and discard inclusions, removing
  duplicates. A nonempty solution set of Mx = b is a translate of
  a saturated sublattice. If it lies in a finite union of such
  flats then it lies in one of them: otherwise restrict one failing
  linear equation per flat to lattice coordinates and multiply.
  A nonzero polynomial cannot vanish on the whole integer grid.
  Thus the remaining maximal flats are intrinsic.

The procedure does not put a bound on how many runs are needed.
It cannot be applied to arbitrary mixed clocks: with translation
and doubling, returning −1 to itself after n doublings followed
by m translations requires m = 2ⁿ−1.
