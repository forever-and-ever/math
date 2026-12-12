import Planar.Replay

/-! # The translation and the common beginning of both contractions -/

namespace Planar.Sieve
open Mortality Compiler Tape Chart

/-- A continuation through the exit with a pure power. -/
abbrev Buys (t : Test) (k : Nat) :=
  Replays t ((Key.pay t.board).act (ray 1 (Z^k) 1))

variable {n a b : Nat} {t : Test}

theorem finish {y : Int} (eq : y=1+Z^b) (win : Buys t b) :
    Primed t ⟨false,4⟩ 1 y := by
  refine Primed.fire .exit rfl (exit_action _ _ _) ?_
  rw [eq,show -(1-(1+Z^b))=Z^b by ring]
  exact win

theorem turn {q : Bool} {i j : Fin 7} {l : Nat}
    (eq : (i.val+(l-1))%7=j.val) : (mk q i).advance (l-1)=mk q j :=
  congrArg (mk q) (Fin.ext eq)

theorem buy_rise (pn : 0<n) (grid : 7 ∣ n) (win : Buys t (n+t.board.rise+t.board.fee)) :
    (t.issue .rise n).succeeds := by
  refine (t.same [] (rise_action _ _)).2 ?_
  refine Replays.runTo n 1 ⟨false,4⟩ (by ring) pn (turn ?_) (finish rfl win)
  dsimp; omega

/-- Split with a blocks remaining. Pass the positive pulse on R5,
then take the arm port on R3. -/
theorem prologue (shape : n+t.board.delay=a+b) (pa : 4<a) (ra : a%7=5)
    (grid : 7 ∣ n) (room : t.board.delay<b)
    (win : Replays t ((enterLane ⟨true,0⟩).act
      (ray gain (Z^a*(1+Z^b)-Z^b) (1+Z^b)))) :
    (t.issue .pick n).succeeds := by
  refine (t.same [] (pick_action _ _)).2 ?_
  rw [shape]
  refine Replays.runTo (n-a) (Z^a) ⟨true,3⟩ ?_ (by omega) (turn (by dsimp; omega)) ?_
  · rw [← pow_add,Nat.sub_add_cancel (by omega)]
  refine Primed.fire .split rfl (split_action _ _ _) ?_
  refine Replays.enter a 1 ⟨false,4⟩ (by ring) pa (turn (by dsimp; omega)) ?_
  refine Primed.pass (u := -(Z^a*(1+Z^b))) 1 true rfl rfl (by rw [pow_add]; ring) ?_
  refine Replays.runTo a (-(1+Z^b)) ⟨false,2⟩ (by ring) (by omega) (turn (by dsimp [advance]; omega)) ?_
  refine Primed.fire .arm rfl (arm_action _ _ _) ?_
  rw [neg_neg,show -(1+Z^b)+(1+Z^(a+b)+Z^a)=Z^a*(1+Z^b)-Z^b by rw [pow_add]; ring]
  exact win

end Planar.Sieve
