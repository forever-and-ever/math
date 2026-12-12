import Planar.Pulse

/-! # Loading a signal and opening a command at the common delimiter -/

namespace Planar.Sieve
open Mortality Compiler Tape

theorem unit_period (n : Nat) : ¬P ∣ 1-Z^(n+1) := by
  rw [Z_delay]
  exact power_unit _ (by omega)

namespace Ribbon
variable (r : Ribbon)

/-- Skip i blocks and load a ray with denominator adjusted for the full period. -/
def load (i : Nat) := (Pipe.port 1 1 (-(Z^i)) (by decide) (by decide)).chain
  (Pipe.change (tilt*r.base) (r.word i) 0 r.base
    (fun h => r.safe ((codingPrime_isPrime.int_dvd_mul h).resolve_left tilt_unit)) r.safe)

theorem load_act (i : Nat) (x y : Int) :
    SameLine ((r.load i).act (ray 1 (Z*x) y)) (r.frame i false x (y-Z^i*(Z*x))) := by
  refine Pipe.follow (Pipe.port_act _ _ _ _) ?_
  rw [neg_mul,← sub_eq_add_neg,ray,Pipe.change_act,frame,num,show dye false=0 by rfl,Z]
  exact scaled (s := P) (by decide) (by ring) (by ring)

/-- Numerator and denominator after the delimiter pulse. -/
def tail (n : Nat) := r.num 0 true (Z^n) (1-Z^(n+1))
/-- Common denominator of the table and unary streams. -/
def den (n : Nat) := r.base*(1-Z^(n+1))

/-- The ten guard bits followed by the digit −1. -/
def signature := Key.stop.map dye ++ [-ink]
/-- The last digit, where a command can fire or the query can end. -/
def marker (n : Nat) := wrap [-ink] (r.tail n) (r.den n)
/-- The line at the start of the entire delimiter. -/
def gate (n : Nat) := wrap signature (r.tail n) (r.den n)

theorem opened (n : Nat) :
    Spells (r.marker n) [-ink] (r.frame 0 true (Z^n) (1-Z^(n+1))) :=
  wrapped _ _ (r.unit (unit_period n))

theorem align (n : Nat) : Spells (r.gate n) (Key.stop.map dye) (r.marker n) := by
  rw [gate,signature,wrap_append]
  exact wrapped _ _ (r.unit (unit_period n))

theorem gateStep {i : Nat} {b : Bool} (n : Nat) (ok : b → 8 ∣ i)
    (edge : r.cell i=.endMark) : r.frame i b 1 (1-Z^(n+1))=r.gate n := by
  have time := r.reset ((r.delimiter i).mp edge)
  have grid := r.spaced i (by rw [edge]; decide)
  have off : b=false := by cases b <;> first | rfl | have := ok rfl; omega
  subst b
  rw [r.atHeader i ok,gate,signature,wrap_append,tail,den]
  have eq : r.top i 1 (1-Z^(n+1))=
      digits [-ink]*(r.base*(1-Z^(n+1)))+P^([-ink] : List Int).length*r.num 0 true (Z^n) (1-Z^(n+1)) := by
    rw [r.top_eq i (d := 1) (u := Z^n) (by rw [pow_succ']; ring),num,time,edge,
      show Cell.endMark.bit=0 by rfl,show dye true=ink by rfl]
    simp only [digits,List.length_cons,List.length_nil]; ring
  rw [eq,head,edge]
  rfl

/-- Remove the table, including its carry, to recover the geometric series. -/
def strip := Pipe.change r.base (-(r.word 0+ink*r.base)) 0 (tilt*r.base) r.safe
  (fun h => r.safe ((codingPrime_isPrime.int_dvd_mul h).resolve_left tilt_unit))

theorem strip_act (n : Nat) :
    SameLine (r.strip.act (r.frame 0 true (Z^n) (1-Z^(n+1)))) (idle (n+1)) := by
  have u : r.base≠0 := fun h => r.safe (h ▸ dvd_zero _)
  have nz := mul_ne_zero (mul_ne_zero (by decide : tilt≠0) u) u
  rw [strip,frame,Pipe.change_act,idle,ray]
  refine ⟨((tilt*r.base*r.base : Int) : Rat)/P, ?_, ?_⟩
  · exact div_ne_zero (by exact_mod_cast nz) (by decide)
  · simp only [num,show dye true=ink by rfl,Z,integerVector,Vec2.scale]
    push_cast
    have hp : (codingPrime : Rat) ≠ 0 := by decide
    congr 1 <;> field_simp <;> ring

end Ribbon
end Planar.Sieve
