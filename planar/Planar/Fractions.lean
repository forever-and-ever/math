import Planar.Prologue

/-!
# Buying both fractions through one exit

Write x=Z^k. The first split gives R the signal X/(1+X+XY).
The common prologue arms Q with (X+XY−Y)/(1+Y). The choices
(X,Y)=(x,x²) and (x⁵,x³) then take different routes back to R.
Each arrives at R5 with numerator 1 and denominator 1+Y.
-/

namespace Planar.Sieve
open Mortality Compiler Tape Chart

variable {n k : Nat} {t : Test}

theorem buy_two (shape : n+t.board.delay=k+2*k) (big : 4<k) (phase : k%7=5)
    (grid : 7 ∣ n) (room : t.board.delay<2*k)
    (win : Buys t (2*k)) : (t.issue .pick n).succeeds := by
  let x := Z^k
  refine prologue shape big phase grid room ?_
  rw [Nat.mul_comm 2,pow_mul]
  refine Replays.enter k (1-x+x^2) ⟨true,4⟩ (by unfold x; ring) big (turn (by dsimp; omega)) ?_
  refine Primed.fire .veer rfl (veer_action _ _ _) ?_
  refine Replays.enter k (-1) ⟨true,0⟩ (by unfold x; ring) big (turn (by dsimp; omega)) ?_
  refine Primed.pass (-1) false rfl rfl (u := -x+x^2) (by ring) ?_
  refine Replays.runTo k (-1+x) ⟨true,5⟩ (by unfold x; ring) (by omega)
    (turn (by dsimp [advance]; omega)) ?_
  refine Primed.pass (-1) false rfl rfl (u := x^2) (by ring) ?_
  refine Replays.runTo k x ⟨true,3⟩ (by unfold x; ring) (by omega)
    (turn (by dsimp [advance]; omega)) ?_
  refine Primed.fire .split rfl (split_action _ _ _) ?_
  refine Replays.enter k 1 ⟨false,4⟩ (by unfold x; ring) big (turn (by dsimp; omega)) ?_
  exact finish (by rw [Nat.mul_comm 2,pow_mul]; unfold x; ring) win

private theorem bends (big : 4<k) (phase : k%7=1)
    (win : Buys t (3*k)) :
    let x := Z^k
    Replays t ((enterLane ⟨false,0⟩).act
      (ray gain (x+x^2+x^4) (1+x^3+(x+x^2+x^4)))) := by
  intro x
  refine Replays.enter k (1+x+x^3) ⟨false,0⟩ (by unfold x; ring) big (turn (by dsimp; omega)) ?_
  refine Primed.pass 1 true rfl rfl (u := -x^2-x^4) (by ring) ?_
  refine Replays.runTo (2*k) (-1-x^2) ⟨false,2⟩ ?_ (by omega)
    (turn (by dsimp [advance]; omega)) ?_
  · rw [Nat.mul_comm 2,pow_mul]; unfold x; ring
  refine Primed.pass (-1) false rfl rfl (u := x+x^3+x^4) (by ring) ?_
  refine Replays.runTo k (1+x^2+x^3) ⟨false,3⟩ (by unfold x; ring) (by omega)
    (turn (by dsimp [advance]; omega)) ?_
  refine Primed.fire .bend rfl (bend_action _ _ _) ?_
  refine Replays.enter k (1+x^3) ⟨false,3⟩ (by unfold x; ring) big (turn (by dsimp; omega)) ?_
  refine Primed.fire .bend rfl (bend_action _ _ _) ?_
  refine Replays.enter (2*k) 1 ⟨false,4⟩ ?_ (by omega) (turn (by dsimp; omega)) ?_
  · rw [Nat.mul_comm 2,pow_mul]; unfold x; ring
  exact finish (by rw [Nat.mul_comm 3,pow_mul]) win

theorem buy_three (shape : n+t.board.delay=5*k+3*k) (big : 4<k) (phase : k%7=1)
    (grid : 7 ∣ n) (room : t.board.delay<3*k)
    (win : Buys t (3*k)) : (t.issue .pick n).succeeds := by
  let x := Z^k
  refine prologue shape (by omega) (by omega) grid room ?_
  rw [Nat.mul_comm 5,Nat.mul_comm 3,pow_mul,pow_mul]
  refine Replays.enter (3*k) (-1+x^2+x^5) ⟨true,2⟩ ?_ (by omega) (turn (by dsimp; omega)) ?_
  · rw [Nat.mul_comm 3,pow_mul]; unfold x; ring
  refine Primed.pass (-1) false rfl rfl (u := x^2+x^3+x^5) (by unfold x; ring) ?_
  refine Replays.runTo k (x+x^2+x^4) ⟨true,3⟩ (by unfold x; ring) (by omega)
    (turn (by dsimp [advance]; omega)) ?_
  exact Primed.fire .split rfl (split_action _ _ _) (bends big phase win)

end Planar.Sieve
