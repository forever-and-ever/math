import Planar.Prologue

/-! # A fifth-pulse collision gives division by six -/

namespace Planar.Sieve
open Mortality Compiler Tape Chart

variable {n b : Nat} {t : Test}

/-- The first four pulses hit alternating data bits. After four deletions
the isolated term cancels the fifth pulse. The residue is a square. -/
private theorem train (phase : b%9=2) (big : 5<b)
    (win : Replays t (signal (.q 8) ink (-(Z^b)^2) (1+Z^b))) :
    Replays t ((enterLane (.q 0)).act (ray ink (Z^b-Z^(5*b)*(1+Z^b)) (1+Z^b))) := by
  let y := Z^b
  refine Replays.enter b (1-y^4*(1+y)) (.q 1) ?_ (by omega)
    (congrArg q (Fin.ext (by dsimp; omega))) ?_
  · rw [Nat.mul_comm 5,pow_mul]; unfold y; ring
  refine Primed.pass true (u := -y-y^4*(1+y)) ?_ ?_
  · rw [show dye (q 1).bit=0 by decide,show dye true=ink by rfl]; unfold y; ring
  refine Replays.runTo b (-1-y^3*(1+y)) (.q 3) (by unfold y; ring) (by omega)
    (congrArg q (Fin.ext (by dsimp; omega))) ?_
  refine Primed.pass false (u := y-y^3*(1+y)) ?_ ?_
  · rw [show dye (q 3).bit=ink by decide,show dye false=0 by rfl]; unfold y; ring
  refine Replays.runTo b (1-y^2*(1+y)) (.q 5) (by unfold y; ring) (by omega)
    (congrArg q (Fin.ext (by dsimp; omega))) ?_
  refine Primed.pass true (u := -y-y^2*(1+y)) ?_ ?_
  · rw [show dye (q 5).bit=0 by decide,show dye true=ink by rfl]; unfold y; ring
  refine Replays.runTo b (-1-y*(1+y)) (.q 7) (by unfold y; ring) (by omega)
    (congrArg q (Fin.ext (by dsimp; omega))) ?_
  refine Primed.pass false (u := -y^2) ?_ win
  rw [show dye (q 7).bit=ink by decide,show dye false=0 by rfl]; unfold y; ring

theorem buy_six (shape : n+t.board.delay=5*b+b) (big : 5<b) (phase : b%9=2)
    (grid : 9 ∣ n) (room : t.board.delay<b)
    (win : Buys t false (b-1)) : (t.issue .pick n).succeeds := by
  refine prologue shape (by omega) (by omega) grid room (train phase big ?_)
  let x := Z^(b-1)
  have eq : Z*x=Z^b := by unfold x; rw [← pow_succ',show b-1+1=b by omega]
  refine Replays.runTo 1 (Z^(2*b-1)*(-1)) (.q 8) ?_ (by decide) rfl ?_
  · rw [pow_one,← mul_assoc,← pow_succ',show 2*b-1+1=b*2 by omega,pow_mul]; ring
  refine Primed.fire .split rfl (split_action _ _ _) ?_
  refine Replays.enter (2*b-1) (-1) .r rfl (by omega) rfl ?_
  let d := 1+Z^b+Z^(2*b-1)*(-1)
  have plus : -1+d=Z^b*(1-x) := by
    unfold d x
    rw [show 2*b-1=b+(b-1) by omega,pow_add]; ring
  have test : -1+d=Z*(x*(1-x)) := by rw [plus,← mul_assoc,eq]
  refine Primed.fire .test rfl (test_action t.board (-1) d test) ?_
  refine Replays.arm b (1-x) plus big ?_
  refine Replays.enter ((b-1)*2) (-1) (.q 1) ?_ (by omega)
    (congrArg q (Fin.ext (by dsimp; omega))) ?_
  · rw [pow_mul]; unfold x; ring
  exact finish_pair rfl rfl win

end Planar.Sieve
