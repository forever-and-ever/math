import Planar.Fifths

/-! Two fifths. The two extra zeros of the guard prevent this branch
from firing in the program table. They shorten the scan, not its result. -/

namespace Planar.Sieve.Test
open Mortality Compiler Tape Flow
variable (t : Test) {f j : Nat}

private theorem lastTwo (pf : 0 < f) :
    t.run (wire Q (27*C) (-27*P^(f+f+f)) (1-9*P^(f+f))) ⤳ t.paid .two (f+f) := by
  have unit : ¬P ∣ 1-9*P^(f+f) := by simp (disch := omega) [mod_zero, zero_pow, one_live]
  have lead := t.pick (s := 27*C) (A := -27*P^(f+f+f)) (by omega : 0 < f+f+f)
    unit (-27) (-243) .pair (by decide) (by decide) (by decide) (U := -243*P^(f+f))
    (dvd_mul_of_dvd_right (power_hit (by omega)) _) (by ring)
  exact lead.thenDo (t.finish (27*C) (-243) 9 (by decide) .two rfl (by ring))

private theorem pairTest (pf : 0 < f) (pj : 0 < j) :
    t.run (wire Q (27*C) (x f-x j-y f j) (1-x f*x j)) ⤳
      check (f=j) (t.paid .two (f+j)) := by
  have unit : ¬P ∣ 1-x f*x j := by simp (disch := omega) [x, mod_zero, zero_pow, one_live]
  refine t.meet pf pj unit 3 (-3) 27 (-27) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (3-3*x f*x j) (-3) (by unfold y x; ring) ?_ ?_ ?_
  · simp (disch := omega) [mod_zero, x, zero_pow]
  · simp (disch := omega) [mod_zero, x, zero_pow]
  · rintro rfl
    rw [show x f-x f-y f f = -27*P^(f+f+f) by unfold y x; simp only [pow_add]; ring,
      show x f*x f = 9*P^(f+f) by unfold x; rw [pow_add]; ring]
    exact t.lastTwo pf

private theorem pairLit (pf : 0 < f) (pj : 0 < j) :
    Lit (wire Q (27*C) (x f-x j-y f j) (1-x f*x j)) := by
  have unit : ¬P ∣ 1-x f*x j := by simp (disch := omega) [x, mod_zero, zero_pow, one_live]
  rcases lt_trichotomy f j with lt | rfl | gt
  · refine Lit.start pf unit 3 (by decide) (D := 3-3*P^(j-f)-3*x f*x j) ?_ ?_
    · unfold y x
      conv => lhs; lhs; rhs; rw [factor lt.le]
      ring
    · simp (disch := omega) [mod_zero, x, zero_pow]
  · refine Lit.start (by omega : 0 < f+f+f) unit (-27) (by decide) (D := -27) ?_ ?_
    · unfold y x; simp only [pow_add]; ring
    · simp (disch := omega) [mod_zero, x, zero_pow]
  · refine Lit.start pj unit (-3) (by decide) (D := 3*P^(f-j)-3-3*x f*x f) ?_ ?_
    · unfold y x
      conv => lhs; lhs; lhs; rw [factor gt.le]
      ring
    · simp (disch := omega) [mod_zero, x, zero_pow]

private theorem enough {n : Nat} {D B : Int} {v : Vec2}
    (p : 0 < f) (unit : ¬P ∣ B) (stamp : P ∣ D-3*B)
    (start : v = ray (2*ink) (P^f*D) B)
    (hit : t.reader.Hit n ((Key.twins.rest t.board).act v)) : 2 < f := by
  subst v
  let u := ray (2*ink) (P^f*D) B
  let tail := Key.twins.action t.board
  have nz := wire_nonzero 0 (2*ink) (P^f*D) unit
  have live : LocalAt codingPrime ((Pipe.read [0,0] tail).act u) :=
    hit.live ((Key.twins.rest t.board).nz nz)
  rw [Pipe.read, Pipe.chain_act, Pipe.read, Pipe.chain_act] at live
  have nz' := (Pipe.cut 0).nz nz
  have second := (Pipe.read [] tail).back ((Pipe.cut 0).nz nz') live
  have first := (Pipe.cut 0).back nz' second
  have see := wire_sees (s := 2*ink) 0 unit (A := P*D) rfl stamp
  have off : ¬P ∣ 0+2*ink*3-0 := by decide
  by_contra! short
  rcases (by omega : f=1 ∨ f=2) with rfl|rfl
  · exact off (see.cut.mp (by simpa [pow_one] using first))
  · have step := cut_zero 0 (2*ink) (P*D) B
    rw [← mul_assoc P P, ← pow_two] at step
    exact off ((see.same step).cut.mp second)

theorem projectTwo (pf : 0 < f) (pj : 7 ≤ j) :
    t.run ((Key.twins.rest t.board).act (ray (2*ink) (pivot f j) (baseThree f j))) ⤳
      check (f=j) (t.paid .two (f+j)) := by
  have pos : 0 < j := by omega
  let W := x f-x j-y f j
  let B := 1-x f*x j
  let D := 3*B+3*W
  have unit : ¬P ∣ baseThree f j := by
    simp (disch := omega) [baseThree, mod_zero, x, y, zero_pow, one_live]
  have clear : ¬P ∣ B := by simp (disch := omega) [B, x, mod_zero, zero_pow, one_live]
  have eq : pivot f j=P^f*D := by unfold pivot D B W y x; ring
  have stamp : P ∣ D-3*baseThree f j := by
    simp (disch := omega) [D, B, W, baseThree, x, y, mod_zero, zero_pow]
  by_cases long : 2 < f
  · have ff : P^2*(P^(f-2)*D)=pivot f j := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le long.le, eq]
    have scan : SameLine ((Pipe.read [0,0] (Key.twins.action t.board)).act
        (ray (2*ink) (pivot f j) (baseThree f j)))
        (wire Q (9*C) (P^(f-2)*D) B) := by
      have same := cut_zero 0 (2*ink) (P*(P^(f-2)*D)) (baseThree f j)
      rw [← mul_assoc P P, ← pow_two, ff] at same
      refine Pipe.follow same (Pipe.follow (cut_zero _ _ _ _) ?_)
      have cost : baseThree f j + P^2*(P^(f-2)*D) = B := by
        rw [ff]; unfold baseThree pivot B; ring
      rw [← cost]
      exact Pipe.port_act (by decide) (by decide) _ _
    have lit := pairLit pf pos
    have turn := t.turn (s := 9*C) (A := P^(f-2)*D) (by omega : 0 < f-2) clear 3 9
      (Or.inr rfl) (by decide) (U := 3*W)
      (by simp (disch := omega) [mod_zero, W, x, y, zero_pow]) rfl
      (by rw [show wire Q (9*C) (3*W) B=wire Q (27*C) W B by unfold wire; congr 1; ring]; exact lit)
    have done : t.run (wire Q (9*C) (3*W) B) ⤳ check (f=j) (t.paid .two (f+j)) := by
      rw [show wire Q (9*C) (3*W) B=wire Q (27*C) W B by unfold wire; congr 1; ring]
      exact t.pairTest pf pos
    exact (t.reader.same scan).thenDo (turn.thenDo done)
  · rw [failed (by omega : f ≠ j)]
    exact ⟨fun _ h => long (t.enough pf unit stamp (by rw [eq]) h), False.elim⟩

end Planar.Sieve.Test
