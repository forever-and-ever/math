import Planar.Prologue

/-!
# Buying the three fractions

Put x=Z^k with k congruent to one modulo seven. Starting with
x/(1+x+x³) on R gives x² at payment. Starting instead with
x²/(1+x²+x⁴) gives a choice: take x³ or split one last time and
join the first calculation. The latter realizes the surplus halving.
-/

namespace Planar.Sieve
open Mortality Compiler Tape Chart

variable {n k : Nat} {t : Test}

private theorem square (big : 4<k) (phase : k%7=1) (win : Buys t (2*k)) :
    Fork t (Z^k) (1+(Z^k)^3) := by
  let x := Z^k
  have low : Z ∣ x := dvd_pow_self _ (by omega : k≠0)
  refine Replays.enter k 1 ⟨false,0⟩ (by ring) big (turn (by dsimp; omega)) ?_
  refine Primed.fire .flip rfl (flip_action _ _ _) ?_
  refine Replays.enter k (1+x^2) ⟨true,0⟩ (by unfold x; ring) big (turn (by dsimp; omega)) ?_
  refine Primed.pass 1 true rfl rfl (u := x*(-1+x-x^2)) (by unfold x; ring) ?_
  refine Replays.fork 0 _ (by rw [pow_zero,one_mul]) (dvd_mul_of_dvd_left low _) rfl ?_
  refine Replays.enter k (-1+x-x^2) ⟨false,0⟩ rfl big (turn (by dsimp; omega)) ?_
  refine Primed.fire .pivot rfl (pivot_action _ _ _) ?_
  refine Replays.enter k 1 ⟨false,6⟩ (by unfold x; ring) big (turn (by dsimp; omega)) ?_
  refine Primed.pass 1 true rfl rfl (u := x-x^2) (by ring) ?_
  refine Replays.runTo k (1-x) ⟨false,0⟩ (by unfold x; ring) (by omega)
    (turn (by dsimp [advance]; omega)) ?_
  refine Primed.fire .flip rfl (flip_action _ _ _) ?_
  refine Replays.enterFork k x (by unfold x; ring) low big.le
    (congrArg (mk true) (Fin.ext (by dsimp [advance]; omega))) ?_
  refine Replays.enter k 1 ⟨false,0⟩ (by unfold x; ring) big (turn (by dsimp; omega)) ?_
  refine Primed.fire .flip rfl (flip_action _ _ _) ?_
  refine Replays.enter (2*k) 1 ⟨true,1⟩ ?_ (by omega) (turn (by dsimp; omega)) ?_
  · rw [Nat.mul_comm 2,pow_mul]; unfold x; ring
  exact finish (by rw [Nat.mul_comm 2,pow_mul]; unfold x; ring) win

theorem buy_two (shape : n+t.board.delay=k+2*k) (big : 4<k) (phase : k%7=1)
    (room : t.board.delay≤2*k) (win : Buys t (2*k)) : (t.issue .pick n).succeeds := by
  refine prologue shape (by omega) (by omega) room ?_
  rw [show k+2*k=k*3 by omega,pow_mul]
  exact square big phase win

theorem buy_three (shape : n+t.board.delay=2*k+2*k) (big : 4<k) (phase : k%7=1)
    (room : t.board.delay≤2*k) (win : Buys t (3*k) ∨ Buys t (2*k)) :
    (t.issue .pick n).succeeds := by
  let x := Z^k
  have low : Z ∣ x := dvd_pow_self _ (by omega : k≠0)
  refine prologue shape (by omega) (by omega) room ?_
  rw [show 2*k+2*k=k*4 by omega,Nat.mul_comm 2,pow_mul,pow_mul]
  refine Replays.enter (2*k) 1 ⟨false,1⟩ ?_ (by omega) (turn (by dsimp; omega)) ?_
  · rw [Nat.mul_comm 2,pow_mul, mul_one]
  refine Primed.pass 1 true rfl rfl (u := -x^2-x^4) (by unfold x; ring) ?_
  refine Replays.runTo (2*k) (-1-x^2) ⟨false,3⟩ ?_ (by omega)
    (turn (by dsimp [advance]; omega)) ?_
  · rw [Nat.mul_comm 2,pow_mul]; unfold x; ring
  refine Primed.pass (-1) false rfl rfl (u := x^4) (by unfold x; ring) ?_
  refine Replays.runTo (4*k) 1 ⟨false,0⟩ ?_ (by omega)
    (turn (by dsimp [advance]; omega)) ?_
  · rw [Nat.mul_comm 4,pow_mul,mul_one]
  refine Primed.fire .flip rfl (flip_action _ _ _) ?_
  refine Replays.enterFork k (x*(1+x^2)) (by unfold x; ring)
    (dvd_mul_of_dvd_left low _) big.le
    (congrArg (mk true) (Fin.ext (by dsimp [advance]; omega))) ?_
  refine Replays.enter k (1+x^2) ⟨false,0⟩ rfl big (turn (by dsimp; omega)) ?_
  refine Primed.fire .flip rfl (flip_action _ _ _) ?_
  refine Replays.enter k (1+x^2+x^3) ⟨true,0⟩ (by unfold x; ring) big (turn (by dsimp; omega)) ?_
  refine Primed.pass 1 true rfl rfl (u := x*(-1-x^3)) (by unfold x; ring) ?_
  refine Replays.fork 0 _ (by rw [pow_zero,one_mul]) (dvd_mul_of_dvd_left low _) rfl ?_
  refine Replays.enter k (-1-x^3) ⟨false,0⟩ rfl big (turn (by dsimp; omega)) ?_
  refine Primed.fire .pivot rfl (pivot_action _ _ _) ?_
  refine Replays.enter (2*k) 1 ⟨false,0⟩ ?_ (by omega) (turn (by dsimp; omega)) ?_
  · rw [Nat.mul_comm 2,pow_mul]; unfold x; ring
  refine Primed.fire .flip rfl (flip_action _ _ _) ?_
  refine Replays.enter (3*k) 1 ⟨true,2⟩ ?_ (by omega) (turn (by dsimp; omega)) ?_
  · rw [Nat.mul_comm 3,pow_mul]; unfold x; ring
  refine Primed.pass 1 true rfl rfl (u := -x^3) (by ring) ?_
  refine Replays.runTo (3*k) (-1) ⟨true,5⟩ ?_ (by omega)
    (turn (by dsimp [advance]; omega)) ?_
  · rw [Nat.mul_comm 3,pow_mul]; unfold x; ring
  refine Primed.pass (-1) false rfl rfl (u := x^3) (by ring) ?_
  rcases win with cube|half
  · refine Replays.runTo (3*k) 1 ⟨true,1⟩ ?_ (by omega)
      (turn (by dsimp [advance]; omega)) ?_
    · rw [Nat.mul_comm 3,pow_mul,mul_one]
    exact finish (by rw [Nat.mul_comm 3,pow_mul]; unfold x; ring) cube
  · refine Replays.fork (2*k) x ?_ low ?_ ?_
    · rw [Nat.mul_comm 2,pow_mul]; unfold x; ring
    · exact congrArg (mk true) (Fin.ext (by dsimp [advance]; omega))
    rw [show -(-1-x^3)=1+x^3 by ring]
    exact square big phase half

end Planar.Sieve
