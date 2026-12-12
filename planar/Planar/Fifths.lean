import Planar.Prologue

/-! # Both fifths from the same two pulses -/

namespace Planar.Sieve
open Mortality Compiler Tape Chart

variable {n f : Nat} {t : Test}

private def first (f : Nat) := 1-Z^f*Z^(f-1)
private def second (f : Nat) := first f-Z^f*(Z^(f-1))^2
private def rest (f : Nat) := first f-Z^f*second f

private theorem fifths (shape : n+t.board.delay=(2*f-1)+(3*f-1)) (big : 5<f)
    (phase : f%9=1) (grid : 9 ∣ n) (room : t.board.delay<3*f-1)
    (win : Replays t ((enterLane .c).act (ray ink (Z^(2*f)*first f) (rest f)))) :
    (t.issue .pick n).succeeds := by
  refine prologue shape (by omega) (by omega) grid room ?_
  let v := Z^f-1-Z^(3*f-1)
  refine Replays.enter (f-1) (Z^f*v) (.q 8) ?_ (by omega)
    (congrArg q (Fin.ext (by dsimp; omega))) ?_
  · unfold v
    rw [show 2*f-1=f+(f-1) by omega,show 3*f-1=f+f+(f-1) by omega]
    simp only [pow_add]; ring
  refine Primed.fire .split rfl (split_action _ _ _) ?_
  refine Replays.enter f v .r rfl (by omega) rfl ?_
  let d := 1+Z^(3*f-1)+Z^f*v
  have plus : v+d=Z^(2*f)*first f := by
    unfold d v first
    rw [show 3*f-1=f+f+(f-1) by omega,show 2*f=f+f by omega]
    simp only [pow_add]; ring
  have test : v+d=Z*(Z^f*Z^(f-1)*first f) := by
    rw [plus,show 2*f=f+((f-1)+1) by omega,pow_add,pow_succ]
    ring
  refine Primed.fire .test rfl (test_action t.board v d test) ?_
  rw [plus,show d-Z^(2*f)*first f-Z^f*Z^(f-1)*first f=rest f by
    unfold d v rest second first
    rw [show 3*f-1=f+f+(f-1) by omega,show 2*f=f+f by omega]
    simp only [pow_add]; ring]
  exact win

/-- Arm at the first pulse. The next ordinary one exposes a pair marker. -/
theorem buy_two (shape : n+t.board.delay=(2*f-1)+(3*f-1)) (big : 5<f)
    (phase : f%9=1) (grid : 9 ∣ n) (room : t.board.delay<3*f-1)
    (win : Buys t false (2*f-1)) : (t.issue .pick n).succeeds := by
  refine fifths shape big phase grid room ?_
  refine Replays.arm (2*f) (first f) rfl (by omega) ?_
  refine Replays.enter f (second f) (.q 0) (by unfold rest; ring) (by omega)
    (congrArg q (Fin.ext (by dsimp; omega))) ?_
  refine Primed.pass true (u := second f-first f) ?_ ?_
  · rw [show dye (q 0).bit=0 by decide,show dye true=ink by rfl]; ring
  refine Replays.runTo (3*f-2) (-1) (.q 1) ?_ (by omega)
    (congrArg q (Fin.ext (by dsimp; omega))) ?_
  · rw [second,show 3*f-2=f+(f-1)*2 by omega,pow_add,pow_mul]; ring
  refine finish_pair rfl ?_ win
  rw [first,show 2*f-1=f+(f-1) by omega,pow_add]

/-- Delete the first one and arm at the second. A reflection exposes a
triple marker on zeros. -/
theorem buy_three (shape : n+t.board.delay=(2*f-1)+(3*f-1)) (big : 5<f)
    (phase : f%9=1) (grid : 9 ∣ n) (room : t.board.delay<3*f-1)
    (win : Buys t true (3*f-2)) : (t.issue .pick n).succeeds := by
  refine fifths shape big phase grid room ?_
  refine Replays.enter (2*f) (first f) .c rfl (by omega) rfl ?_
  refine Primed.pass true (u := Z^f*second f) ?_ ?_
  · rw [show dye c.bit=0 by decide,show dye true=ink by rfl,rest]; ring
  refine Replays.runTo (f-1) (Z*second f) .c ?_ (by omega) rfl ?_
  · rw [← mul_assoc,← pow_succ,show f-1+1=f by omega]
  refine Primed.arm (arm_action _ _ _) ?_
  refine Replays.enter f (second f-(Z^(f-1))^2) (.q 0) ?_ (by omega)
    (congrArg q (Fin.ext (by dsimp; omega))) ?_
  · unfold rest second; ring
  refine Primed.fire .mirror rfl (mirror_action _ _ _) ?_
  refine Replays.enter ((f-1)*2) 1 .c (by rw [pow_mul]; ring) (by omega) rfl ?_
  refine finish_triple ?_ win
  rw [show 3*f-2=f+(f-1)*2 by omega,pow_add,pow_mul,second,first]
  have eq : Z*Z^(f-1)=Z^f := by rw [← pow_succ',show f-1+1=f by omega]
  linear_combination Z^(f-1)*eq

end Planar.Sieve
