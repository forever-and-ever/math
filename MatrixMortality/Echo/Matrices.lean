import MatrixMortality.Echo.Interpreter
import MatrixMortality.UnaryOrbit

/-!
# Two triangular matrices

A wait ticks the output place and adds one copy of the input place
to the discrepancy. A commit reverses the sign of the output clock,
pays for one pulse and advances the input place.
-/

namespace MatrixMortality.Echo.Beacon

open RationalBlock
open scoped Matrix

variable (p : Beacon)

/-- False waits, true commits. Neither matrix depends on the input tape. -/
def controls : Bool → Square (Fin 3) ℚ
  | false => !![1,1,0; 0,1,0; 0,0,-p.scale.r]
  | true => !![1,0,-(p.b:ℚ); 0,p.scale.r,0; 0,0,-1]

/-- The fixed test for a blank tape at the start of a period. -/
def row : Fin 3 → ℚ := ![1,p.readout p.scale 0,p.bias p.scale.r]

/-- Initial column, with the output clock just past the queue. -/
def start (q : List Bool) : Fin 3 → ℚ :=
  ![-p.readout p.scale 0-p.marks p.scale.r q-p.bias p.scale.r*p.scale.r^(p.b*q.length),
    1,p.scale.r^(p.b*q.length)]

/-- Complete ordinary generator list with its rank-one separator. -/
def deck (q : List Bool) :=
  separatedGenerator (Matrix.vecMulVec (p.start q) p.row) p.controls

variable (q : List Bool)

private def state (ks : List ℕ) (u : ℕ) : Fin 3 → ℚ :=
  ![p.start q 0 + value p.scale.r (ks++[u]) -
      p.b*p.start q 2*pulse p.scale.r ks,
    p.scale.r^ks.length, p.start q 2*gain p.scale.r ks*(-p.scale.r)^u]

private theorem origin : p.state q [] 0=p.start q := by
  funext i
  fin_cases i <;> simp [state,start,value,pulse,gain]

private theorem wait (ks : List ℕ) (u : ℕ) :
    p.controls false *ᵥ p.state q ks u = p.state q ks (u+1) := by
  funext i
  fin_cases i <;>
    simp [state,controls,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,value_append,value,
      pow_succ] <;> ring

private theorem commit (ks : List ℕ) (u : ℕ) :
    p.controls true *ᵥ p.state q ks u = p.state q (ks++[u]) 0 := by
  funext i
  fin_cases i <;>
    simp [state,controls,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,value_append,
      value,pulse_append,pulse,gain_append,gain_cons,show gain p.scale.r []=1 by simp [gain],
      pow_succ] <;> ring

private theorem observe (ks : List ℕ) (u : ℕ) :
    p.row ⬝ᵥ p.state q ks u=0 ↔ p.Match p.scale 0 q ks u := by
  simp [state,start,row,dotProduct,Fin.sum_univ_succ,Match,phase,noise]
  constructor <;> intro h <;> linear_combination h

theorem scalar (w : List ℕ) (valid : ∀ a ∈ w, a<p.period) :
    (∃ l, bridgeScalar (p.start (p.initial w)) p.row (wordProduct p.controls l)=0) ↔
      Ends p.emit 0 w := by
  let input := p.initial w
  unfold bridgeScalar
  rw [← p.origin input,Unary.binary_orbit _ _ (p.wait input) (p.commit input)
    (fun v => p.row ⬝ᵥ v=0)]
  simp only [observe]
  exact p.exact_match w valid

theorem mortal (w : List ℕ) (valid : ∀ a ∈ w, a<p.period) :
    IsMortal (p.deck (p.initial w)) ↔ Ends p.emit 0 w :=
  (mortal_adjoin_outer_iff _ _ _).trans (p.scalar w valid)

end MatrixMortality.Echo.Beacon
