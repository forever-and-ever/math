import Planar.Replay

/-! # A common prologue for all three contractions -/

namespace Planar.Sieve
open Mortality Compiler Tape Chart

/-- A continuation after paying the charge, before loading the table. -/
abbrev Buys (t : Test) (third : Bool) (k : Nat) :=
  Replays t ((Key.pay t.board third).act (ray 1 (Z^k) 1))

variable {n a b : Nat} {t : Test}

theorem buy_rise (pn : 0<n) (win : Buys t true (n+t.board.rise+t.board.fee true)) :
    (t.issue .rise n).succeeds := by
  refine (t.same [] (rise_action _ _)).2 ?_
  refine Replays.runTo n 1 .c (by ring) pn rfl ?_
  refine Primed.fire .triple rfl (triple_action _ _ _) ?_
  rw [show 1-(1-Z^(n+t.board.rise+t.board.fee true))=Z^(n+t.board.rise+t.board.fee true) by ring]
  exact win

/-- First split. The mirror leaves two terms on a blank background.
Arming on the first pulse isolates one power against a periodic train. -/
theorem prologue (shape : n+t.board.delay=a+b) (pa : 5<a) (ra : a%9=1)
    (grid : 9 ∣ n) (room : t.board.delay<b)
    (win : Replays t ((enterLane (.q 0)).act (ray ink (Z^b-Z^a*(1+Z^b)) (1+Z^b)))) :
    (t.issue .pick n).succeeds := by
  refine (t.same [] (pick_action _ _)).2 ?_
  rw [shape]
  refine Replays.runTo (n-a) (Z^a*T) (.q 8) ?_ (by omega) ?_ ?_
  · rw [← mul_assoc,← pow_add,Nat.sub_add_cancel (by omega)]
  · exact congrArg q (Fin.ext (by dsimp; omega))
  refine Primed.fire .split rfl (quote_action t.board a b) ?_
  refine Replays.enter a T .r rfl (by omega) rfl ?_
  refine Primed.fire .mirror rfl (start_action _ _) ?_
  refine Replays.arm a (1+Z^b) rfl pa ?_
  rw [pairSum,show 1+Z^b-(1+Z^a*(1+Z^b))=Z^b-Z^a*(1+Z^b) by ring]
  exact win

theorem finish_pair {v d : Int} {k : Nat} (h : v= -1) (eq : d=1-Z^k)
    (win : Buys t false k) : Primed t (.q 1) ink v d := by
  subst v d
  refine Primed.fire .pair rfl (pair_action _ _ _) ?_
  rw [show -(-1+(1-Z^k))=Z^k by ring,show 1-Z^k-(-1+(1-Z^k))=1 by ring]
  exact win

theorem finish_triple {d : Int} {k : Nat} (eq : d=1-Z^k)
    (win : Buys t true k) : Primed t .c H 1 d := by
  subst d
  refine Primed.fire .triple rfl (triple_action _ _ _) ?_
  rw [show 1-(1-Z^k)=Z^k by ring]
  exact win

end Planar.Sieve
