import MatrixMortality.Corner.Return
import MatrixMortality.EffectiveRational
import MatrixMortality.UnaryOrbit

/-!
# The upper-right entry of a nonempty word

The three coordinates are the test value, the difference of the two
clocks, and the input clock. Both generators are upper triangular and
nonsingular. The initial column is the third coordinate vector.
-/

namespace MatrixMortality.Echo.Beacon
open RationalBlock
open scoped Matrix

/-- Rational controls in coordinates adapted to the incident row and column. -/
def pairForm {R : Type*} [FractionArithmetic R] (r b a d y : R) : Bool → Square (Fin 3) R
  | false => !![1,d*(1+r),1-y*(d*(1+r)); 0,-r,(1+r)*y; 0,0,1]
  | true => !![1,d+d-b,(r-1)*a-y*(d+d-b); 0,-1,(1+r)*y; 0,0,r]

variable (p : Beacon)

/-- The two generators before clearing denominators. -/
def corner := pairForm p.scale.r p.b p.sight p.horizon (p.scale.r^p.periodSize)

private def register (ks : List ℕ) (u : ℕ) : Fin 3 → ℚ :=
  let r := p.scale.r
  let y := r^p.periodSize
  let x := r^ks.length
  let z := gain r ks*(-r)^u
  ![value r (ks++[u])+(x-1)*p.sight+y*(p.b*pulse r ks+(z-1)*p.horizon),
    y*(x-z),x]

private theorem tick_wait (ks : List ℕ) (u : ℕ) :
    p.corner false *ᵥ p.register ks u=p.register ks (u+1) := by
  funext i
  fin_cases i <;> simp [corner,pairForm,register,Matrix.mulVec,dotProduct,
    Fin.sum_univ_succ,value_append,value,pow_succ] <;> ring

private theorem tick_commit (ks : List ℕ) (u : ℕ) :
    p.corner true *ᵥ p.register ks u=p.register (ks++[u]) 0 := by
  funext i
  fin_cases i <;> simp [corner,pairForm,register,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,
    value_append,value,pulse_append,pulse,gain_append,gain_cons,
    show gain p.scale.r []=1 by simp [gain],pow_succ] <;> ring

private theorem read_return (ks : List ℕ) (u : ℕ) :
    p.register ks u 0=0 ↔ p.Return 1 p.spark ks u := by
  have mark : p.marks p.scale.r p.spark=p.weight p.scale.r := by
    rw [spark,← List.singleton_append,marks_append,marks_blank,one_mark]; ring
  have pos : 0<p.scale.r := lt_trans zero_lt_one p.scale.big
  have link : p.scale.r^p.periodSize*(p.horizon-p.bias p.scale.r-p.b)=
      p.weight p.scale.r/p.scale.r^p.b + p.weight p.scale.r := by
    rw [horizon,pow_add]
    field_simp
    ring
  simp only [register,Matrix.cons_val_zero,Return,spark_height,mark,noise,phase,
    Nat.mod_eq_of_lt (by decide : 1<2),Nat.cast_one,pow_one,sight]
  constructor
  · intro hit
    linear_combination hit+link
  · intro hit
    linear_combination hit-link

theorem corner_iff (large : 8≤p.period) (fire : p.fire 0=some 1) :
    (∃ w, w≠[] ∧ wordProduct p.corner w 0 2=0) ↔ p.Extinct 1 p.spark := by
  have entry (A : Square (Fin 3) ℚ) : (A *ᵥ p.register [] 0) 0=A 0 2 := by
    simp [register,gain,pulse,value,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  have orbit := Unary.positive_orbit p.corner p.register p.tick_wait p.tick_commit
    (fun v => v 0=0)
  simp only [entry,read_return] at orbit
  exact orbit.trans (p.return_iff large fire)

end MatrixMortality.Echo.Beacon
