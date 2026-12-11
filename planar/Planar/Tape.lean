import Planar.Address
import Mathlib.Tactic.Ring

namespace Planar.Tape
open Mortality Mortality.Compiler Mortality.PeriodicCode
set_option maxRecDepth 12000

/-- Integer base of the periodic unary code. -/
abbrev P : Int := codingPrime

/-- Charted homogeneous pair (pᶻ, 1 − pⁿ⁺¹), including partially consumed runs of zeros. -/
def point (phase zeros periodPred : Nat) :=
  phasePoint phase (P^zeros) (1-P^(periodPred+1))

/-- The next local digit: one at the marker and zero before it. -/
def digit : Nat → Int | 0 => 1 | _+1 => 0

theorem tagged (q z n : Nat) : InPhaseAt codingPrime q (digit z) (point q z n) := by
  refine ⟨by cases z <;> simp [digit, ReservedDigit], _, _, one_sub_power_not_dvd _ _ codingPrime_isPrime.1 (by omega),
    ?_, SameLine.refl _⟩
  cases z with
  | zero => simp [digit]
  | succ z => simp [digit]

theorem canonical (q n : Nat) :
    SameLine (point q n n) (phaseAffine q (unaryCode codingPrime n)) := by
  have hd : (1:Rat) - (codingPrime:Rat)^(n+1) ≠ 0 := by
    have h : (1:Rat) < (codingPrime:Rat) := by decide
    have := one_lt_pow₀ h (by omega : n+1 ≠ 0)
    linarith
  refine ⟨_, hd, ?_⟩
  rw [point, phasePoint_eq_integerVector, unaryCode_eq]
  simp [integerVector, phaseAffine, Vec2.affine, Vec2.scale, P]
  field_simp

/-- A positively signed physical letter with the specified digit and two mutations. -/
def letter (s t : Nat) (d h k : Int) : PhysicalTemplate := ⟨s,t,d,h,.positive,k⟩

private theorem act_point (s t : Nat) (d h k a b : Int) :
    (letter s t d h k).act codingPrime (phasePoint s a b) =
      phasePoint t (a-d*(b+P*h*a)) (P*(b+P*h*a)+P*k*(a-d*(b+P*h*a))) := by
  simp only [letter, PhysicalTemplate.act, PhysicalTemplate.matrix, physicalLetter, phasePoint,
    chart, chartInverse, mutation, deletion, Sign.value, IntMatrix2.mul, IntMatrix2.cast,
    Matrix2.apply, integerVector, P]
  push_cast
  congr 1 <;> ring

private theorem scale_point (t : Nat) (a b : Int) :
    SameLine (phasePoint t (P*a) (P*b)) (phasePoint t a b) := by
  refine ⟨(P:Rat), by decide, ?_⟩
  simp only [phasePoint_eq_integerVector, integerVector, Vec2.scale]
  push_cast
  congr 1; ring

theorem zero (s t z n : Nat) :
    SameLine ((letter s t 0 0 0).act codingPrime (point s (z+1) n)) (point t z n) := by
  simp only [point, act_point]
  convert scale_point t (P^z) (1-P^(n+1)) using 2 <;> simp [pow_succ]; ring

theorem marker (s t n : Nat) :
    SameLine ((letter s t 1 0 0).act codingPrime (point s 0 n)) (point t n n) := by
  simp only [point, act_point]
  convert scale_point t (P^n) (1-P^(n+1)) using 2 <;> simp [pow_succ]; ring

theorem shrink (s t n : Nat) :
    SameLine ((letter s t 0 1 (-1)).act codingPrime (point s (n+1) (n+1))) (point t n n) := by
  simp only [point, act_point]
  convert scale_point t (P^n) (1-P^(n+1)) using 2 <;> simp [pow_succ] <;> ring

theorem grow (s t n h : Nat) :
    SameLine ((letter s t 0 (1-P^h) 0).act codingPrime (point s (n+1) (n+1)))
      (point t n (n+1+h)) := by
  simp only [point, act_point]
  convert scale_point t (P^n) (1-P^(n+1+h+1)) using 2 <;>
    simp [pow_succ, pow_add] <;> ring; simp

end Planar.Tape
