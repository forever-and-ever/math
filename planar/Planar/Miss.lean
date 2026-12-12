import Planar.Pulse

/-!
# Leading errors

Three false exits have the right leading digit. After payment their
first discrepancy is at position ten, eleven or twelve of a cell;
the program table will rule out those three cases.
-/

namespace Planar.Sieve
open Mortality Compiler Tape Flow

/-- A leading negative or positive term at a forbidden alignment,
measured before the charge. -/
def Stray (k : Nat) (d : Int) :=
  (d= -1 ∧ (k%13=0 ∨ k%13=1)) ∨ (d=1 ∧ k%13=2)

/-- The table rejects misaligned leading terms. -/
def Test.Secure (t : Test) :=
  ∀ {n k : Nat} {d D B : Int}, Stray k d → P ∣ D-d → Fresh B →
    Hit t n [] ((Key.pay t.board .three).act (ray 1 (P^k*D) B)) → False

theorem unit_digit {B D d : Int} (fresh : Fresh B) (lead : P ∣ D-d) :
    P ∣ ink*D-ink*d*B := by
  rw [mul_assoc ink d B,← mul_sub]
  exact dvd_mul_of_dvd_right (fresh.same lead) _

theorem gain_digit {B D d s r : Int} (fresh : Fresh B) (lead : P ∣ D-d)
    (gain : P ∣ s*d-ink*r) : P ∣ s*D-ink*r*B := by
  rw [show s*D-ink*r*B=s*(D-d*B)+(s*d-ink*r)*B by ring]
  exact dvd_add (dvd_mul_of_dvd_right (fresh.same lead) _) (dvd_mul_of_dvd_left gain _)

end Planar.Sieve
