import Planar.Choosing

/-! # Passing one block of lookahead across a split -/

namespace Planar.Sieve
open Mortality Compiler Tape Chart

variable {n a b : Nat} {t : Test} {q : Chart} {u v y : Int}

theorem finish (eq : y=1+Z^b) (win : Buys t b) :
    Primed t ⟨true,1⟩ 1 y := by
  refine Primed.fire .exit rfl (exit_action _ _ _) ?_
  rw [eq,show -(1-(1+Z^b))=Z^b by ring]
  exact win

theorem turn {q : Bool} {i j : Fin 7} {l : Nat}
    (eq : (i.val+(l-1))%7=j.val) : (mk q i).advance (l-1)=mk q j :=
  congrArg (mk q) (Fin.ext eq)

/-- At Q2 the signal jumps to R with the same numerator it had a block earlier. -/
abbrev Fork (t : Test) (u b : Int) :=
  Replays t ((enterLane ⟨false,0⟩).act (ray gain u (b+u)))

theorem Replays.fork (l : Nat) (u : Int) (eq : v=Z^l*u) (low : Z ∣ u)
    (slot : q.advance l=⟨true,1⟩) (next : Fork t u y) : Replays t (signal q v y) := by
  obtain ⟨x,rfl⟩ := low
  refine runTo (l+1) x _ (by rw [eq,pow_succ,mul_assoc]) (by omega) slot ?_
  exact Primed.fire .split rfl (split_action _ _ _) next

theorem Replays.enterFork (l : Nat) (u : Int) (eq : v=Z^l*u) (low : Z ∣ u)
    (gap : 4≤l) (slot : q.advance l=⟨true,1⟩) (next : Fork t u y) :
    Replays t ((enterLane q).act (ray gain v y)) := by
  obtain ⟨x,rfl⟩ := low
  refine enter (l+1) x _ (by rw [eq,pow_succ,mul_assoc]) (by omega) slot ?_
  exact Primed.fire .split rfl (split_action _ _ _) next

/-- Choose the first split with a blocks on the far side. -/
theorem prologue (shape : n+t.board.delay=a+b) (pa : 0<a) (rb : b%7=2)
    (room : t.board.delay≤b) (win : Fork t (Z^a) (1+Z^(a+b))) :
    (t.issue .pick n).succeeds := by
  refine (t.same [] (pick_action _ _)).2 ?_
  rw [shape]
  refine Replays.fork (n-a) (Z^a) ?_ (dvd_pow_self _ pa.ne') ?_ win
  · rw [← pow_add,Nat.sub_add_cancel (by omega)]
  · have := t.board.phase
    exact congrArg (mk true) (Fin.ext (by dsimp [advance]; omega))

theorem buy_level (pn : 0<n) (phase : (n+t.board.delay)%7=3)
    (win : Buys t (n+t.board.delay)) : (t.issue .pick n).succeeds := by
  refine (t.same [] (pick_action _ _)).2 ?_
  have := t.board.phase
  exact Replays.runTo n 1 ⟨true,1⟩ (by ring) pn (turn (by dsimp; omega)) (finish rfl win)

end Planar.Sieve
