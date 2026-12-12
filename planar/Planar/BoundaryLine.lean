import Planar.Pulse
import Planar.Ribbon

/-! The command line appears only when both streams have completed a turn. -/

namespace Planar.Sieve
open Mortality Compiler Tape

/-- Unary stream after the table has been removed. -/
def idle (n : Nat) := ray 1 (P^n) (1-P^n)

namespace Ribbon
open Flow
variable (r : Ribbon)

/-- The last digit of an aligned command line. -/
def marker (n : Nat) := wrap [-ink] (r.num 0 n n) (r.den n)

/-- The complete synchronization word. -/
def signature := Key.stop.map dye ++ [-ink]

/-- The line just before the thirteen-digit command. -/
def gate (n : Nat) := wrap signature (r.num 0 n n) (r.den n)

theorem sealed (n : Nat) : Spells (r.gate n) signature (r.mix 0 n n) :=
  wrapped _ _ (r.unit n)

theorem opened (n : Nat) : Spells (r.marker n) [-ink] (r.mix 0 n n) :=
  wrapped _ _ (r.unit n)

theorem align (n : Nat) : Spells (r.gate n) (Key.stop.map dye) (r.marker n) := by
  rw [gate,signature,wrap_append]
  exact wrapped _ _ (r.unit n)

/-- Removing the pulse and stripping the table leaves the unary stream. -/
def strip := Pipe.change (-r.base) (r.word 0) 0 (ink*r.base)
  (by exact fun h => r.safe (by simpa using h))
  (by exact fun h => r.safe ((codingPrime_isPrime.int_dvd_mul h).resolve_left (by decide)))

private theorem place (n : Nat) : P^12*cellBase^n=P^(sizeOfData n-1) := by
  rw [cellBase, ← pow_mul, ← pow_add, show 12+13*n=sizeOfData n-1 by unfold sizeOfData; omega]

theorem strip_act (n : Nat) :
    SameLine (r.strip.act (r.mix 0 n n)) (idle (sizeOfData n)) := by
  have nz : ink*r.base*r.base ≠ 0 := by
    have u : r.base≠0 := fun h => r.safe (h ▸ dvd_zero _)
    exact mul_ne_zero (mul_ne_zero (by decide) u) u
  rw [strip, mix, Pipe.change_act, idle, ray, wire]
  refine ⟨((ink*r.base*r.base : Int) : Rat)/P, ?_, ?_⟩
  · exact div_ne_zero (by exact_mod_cast nz) (by decide)
  · have ex : P*(P^12*cellBase^n) = P^sizeOfData n := by
      rw [place, ← pow_succ', Nat.sub_add_cancel (by unfold sizeOfData; omega)]
    simp only [num, den, integerVector, Vec2.scale, ← ex]
    push_cast
    have hp : (codingPrime : Rat) ≠ 0 := by decide
    congr 1 <;> field_simp <;> ring

/-- Adjoin the table to an unshifted pure power. -/
def load := (Pipe.port 1 0 1 (-1) (by decide) (by decide)).chain
  (Pipe.change (-ink*r.base) (r.word 0) 0 r.base
    (by exact fun h => r.safe ((codingPrime_isPrime.int_dvd_mul h).resolve_left (by decide))) r.safe)

theorem load_act (n : Nat) :
    SameLine (r.load.act (ray 1 (P^sizeOfData n) 1)) (r.mix 0 n n) := by
  refine Pipe.follow (Pipe.port_act _ _ _ _) ?_
  rw [wire,Pipe.change_act,mix]
  have ex : P^sizeOfData n = P*(P^12*cellBase^n) := by
    rw [place, ← pow_succ', Nat.sub_add_cancel (by unfold sizeOfData; omega)]
  exact scaled (s := P) (by decide)
    (by unfold num; rw [ex]; ring)
    (by unfold den; ring)


end Ribbon
end Planar.Sieve
