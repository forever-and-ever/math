import MatrixMortality.PacketBudget

/-!
# Transport of a line and the transverse error

In time, four internal shears send (H,D₀) through (H,D),
(P A,D), (P A,P B) to (P A₀,P B). Only the middle two
use the free scale P. The same calculation controls a transverse
column at the real place and the denominator prime.
-/

namespace MatrixMortality.PrimeTransport

open PrimeDepth

variable {K : Type*} [Field K] {H D A B P : K}

/-- The two shifts bracketing the crossing need no knowledge of P. -/
theorem bridge (D₀ A₀ : K) (hu : H ≠ 0) (du : D ≠ 0) (au : A ≠ 0)
    (bu : B ≠ 0) (pu : P ≠ 0) :
    upper ((A₀-A)/B) (lower ((P*B-D)/(P*A))
      (upper ((P*A-H)/D) (lower ((D-D₀)/H) (H,D₀)))) = scale P (A₀,B) := by
  have first : lower ((D-D₀)/H) (H,D₀) = (H,D) := by
    refine Prod.ext rfl ?_
    simp [lower, hu]
  have second : upper ((P*A-H)/D) (H,D) = (P*A,D) := by
    refine Prod.ext ?_ rfl
    simp [upper, du]
  have third : lower ((P*B-D)/(P*A)) (P*A,D) = (P*A,P*B) := by
    refine Prod.ext rfl ?_
    simp [lower, pu, au]
  rw [first, second, third]
  refine Prod.ext ?_ rfl
  dsimp [upper, scale]
  field_simp
  ring

/-- Before applying the suffix, split an arbitrary column into
the transported direction and a transverse error of order 1/P. -/
theorem transverse (H f g : K) (du : D ≠ 0) (au : A ≠ 0) (pu : P ≠ 0) (B : K) :
    let δ := D*f-H*g
    let r := P*g/D+δ/(D*A)
    lower ((P*B-D)/(P*A)) (upper ((P*A-H)/D) (f,g)) =
      (A*r,B*r-δ/(P*A)) := by
  unfold lower upper
  refine Prod.ext ?_ ?_
  · dsimp
    field_simp
    ring
  · dsimp
    field_simp
    ring

/-- The second column of the suffix, divided by A. When 1/A
tends to zero at the prime, only the prescribed final shift survives. -/
theorem suffix (A₀ b : K) (au : A ≠ 0) (bu : B ≠ 0) :
    scale (1/A) (lower b (upper ((A₀-A)/B) (0,1))) =
      ((A₀/A-1)/B,((B+b*A₀)/A-b)/B) := by
  unfold upper lower scale
  refine Prod.ext ?_ ?_
  · dsimp
    field_simp
    ring
  · dsimp
    field_simp
    ring

/-- Forward digit control: J clears the reciprocal in the first
shift and leaves C z + w as the bottom test. -/
theorem advance (a b u w J : K) {C d : K} (cu : C ≠ 0) (du : d ≠ 0) (ju : J ≠ 0) :
    let t := (w-d/J)/C
    upper u (lower (C*J/d) (upper t (a,b))) =
      (a+t*b+u*J*((C/d)*a+(w/d)*b), J*((C/d)*a+(w/d)*b)) := by
  rw [show C*J/d = C/d*J by ring]
  exact PrimeDepth.advance a b u _ (w/d) (C/d) J (by
    field_simp)

/-- In reverse the third shift removes the 1/J in the bottom
entry. The remaining denominator C is prime to the working prime. -/
theorem retreat (a b w l : K) {C J d : K} (cu : C ≠ 0) (ju : J ≠ 0)
    (du : d ≠ 0) (pu : P ≠ 0) :
    let v := (w/(d*P)-1/J)/C
    let E := w/d*a-C*P*b
    scale (P/J) (lower (-((l-1/J)/C)) (upper (-(C*J)) (lower (-v) (a,b)))) =
      (E,(P*a/J^2-l*E)/C) := by
  unfold scale lower upper
  refine Prod.ext ?_ ?_
  · dsimp
    field_simp
    ring
  · dsimp
    field_simp
    ring

end MatrixMortality.PrimeTransport
