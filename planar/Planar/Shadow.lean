import Planar.Pair

/-!
# The false half

One failed comparison has the same first residue as a half. Reading
that marker leaves a nonzero next digit in all four cases, while the
half exit requires at least one zero.
-/

namespace Planar.Sieve.Test
open Mortality Compiler Tape Flow
variable (t : Test)

/-- Denominator at the second comparison. -/
def period (b : Nat) := 1+27*P^b

theorem period_unit {b : Nat} (hb : 0 < b) : ¬P ∣ period b := by
  simp (disch := omega) [period, mod_zero, zero_pow, one_live]

/-- Numerator after a split that leaves f positions before the marker. -/
def pulse (m : Int) (f e b : Nat) := -x f * period b + x f*(m*P^e)

private theorem refused {v : Vec2} {z u : Int} (seen : Sees v u)
    (eq : P ∣ 1*u-729*C*(z-0)) (nz : ¬P ∣ z-0) :
    t.run ((Key.half.rest t.board).act v) ⤳ dead := by
  let openHalf := Pipe.port (729*C) 0 1 (-27) (by decide) (by decide)
  have next : Sees (openHalf.act v) z :=
    portDigit (h := -27) (by decide) (by decide) seen eq
  refine ⟨fun k hit => ?_,False.elim⟩
  change t.reader.Hit k ((openHalf.chain
    ((Pipe.drain (t.board.fee .half)).chain t.board.load)).act v) at hit
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero t.board.halfCharge.ne'
  rw [Pipe.chain_act, Pipe.chain_act, hm, Pipe.drain, Pipe.chain_act] at hit
  have safe := (Pipe.cut 0).nz next.live.1
  have hd := (Pipe.drain m).nz safe
  have live := t.board.load.back hd (hit.live (t.board.load.nz hd))
  exact nz (next.cut.mp ((Pipe.drain m).back safe live))

private theorem shadowExit {D V : Int} (unit : ¬P ∣ V)
    (stamp : P ∣ D-0*V ∨ P ∣ D- -3*V ∨ P ∣ D-18*V ∨ P ∣ D-15*V) :
    t.run ((Key.half.rest t.board).act (wire (-Q) (3*C) (P*D) V)) ⤳ dead := by
  rcases stamp with got|got|got|got
  · exact t.refused (z := 19207) (wire_sees _ _ unit rfl got) (by decide) (by decide)
  · exact t.refused (z := 8323) (wire_sees _ _ unit rfl got) (by decide) (by decide)
  · exact t.refused (z := 32652) (wire_sees _ _ unit rfl got) (by decide) (by decide)
  · exact t.refused (z := 21768) (wire_sees _ _ unit rfl got) (by decide) (by decide)

theorem falseHalf {e f j : Nat} (pe : 0 < e) (lt : e<f) (pj : 7 ≤ j) :
    let b := f+j+e
    let L := 3*P^e+pulse 3 f e b
    t.run (ray (3*C) L (period b-3*P^e-L)) ⤳ dead := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pe.ne'
  obtain ⟨g,eq⟩ := Nat.exists_eq_add_of_lt lt
  subst f
  intro b L
  let V := period b-3*P^(i+1)-L
  let D := -3*P^g*period b + 18*P^i - 81*P^(b-1)
    -243*P^(i+1+g+1)*P^(b-1)+27*P^(i+1+g+1)*P^i
  have unit : ¬P ∣ V := by
    simp (disch := omega) [V,L,b,period,pulse,x,mod_zero,zero_pow,one_live]
  have eq : L=P^(i+1)*(3*V+P*D) := by
    have h : P^b=P*P^(b-1) := by rw [← pow_succ',Nat.sub_add_cancel (by unfold b; omega)]
    unfold D V L pulse x period
    rw [h]
    simp only [Nat.succ_eq_add_one,pow_add]
    ring
  have stamp : P ∣ D-0*V ∨ P ∣ D- -3*V ∨ P ∣ D-18*V ∨ P ∣ D-15*V := by
    by_cases first : i=0
    · by_cases next : g=0
      · right; right; right
        simp (disch := omega) [D,V,L,period,pulse,x,mod_zero,first,next,zero_pow]
        ring
      · right; right; left
        simp (disch := omega) [D,V,L,period,pulse,x,mod_zero,first,zero_pow]
    · by_cases next : g=0
      · right; left
        simp (disch := omega) [D,V,L,period,pulse,x,mod_zero,next,zero_pow]
      · left
        simp (disch := omega) [D,mod_zero,zero_pow]
  have read := crossDigit (q := 0) (s := 3*C) (d := 3) (z := Q-18*C) (r := -Q)
    unit (dvd_mul_right P D) (by decide)
  refine (t.leading (Nat.succ_pos i) unit _ eq).thenDo (Routes.thenDo ?_ (t.shadowExit unit stamp))
  have mark : Only (Q-18*C) [.half] := by decide
  cases read with
  | cons seen step tail =>
    cases tail with
    | nil line =>
      refine Reader.single (a := .half) seen mark.1 mark.2.1 ?_
      change SameLine (((Pipe.cut (Q-18*C)).chain (Key.half.rest t.board)).act _) _
      rw [Pipe.chain_act]
      exact Pipe.congruent _ (step.trans line)

end Planar.Sieve.Test
