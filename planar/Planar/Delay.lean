import Planar.Collision

/-! Parse a second arbitrary wait. Stopping too late exposes a nonzero
digit in a private channel; stopping too early fails the collision test. -/

namespace Planar.Sieve
open Mortality Compiler Tape Flow

theorem Flow.either {p q r : Prop} (h : p ↔ q ∨ r) (a : Flow) :
    fork (check q a) (check r a) ⤳ check p a :=
  ⟨fun _ w => w.elim (fun x => ⟨h.mpr (.inl x.1), x.2⟩) (fun x => ⟨h.mpr (.inr x.1), x.2⟩),
    fun w => (h.mp w.1).elim (fun x => .inl ⟨x, w.2⟩) (fun x => .inr ⟨x, w.2⟩)⟩

namespace Test

variable (t : Test)

/-- The remaining lengths u,v, after j guesses. -/
def waiting (u v j : Nat) := wire 8000 1 (2*residual u v j) (period (v+j))

private theorem outOfTime {u v : Nat} (j : Nat) (pu : 0 < u) (pv : 0 < v)
    (endAt : u = 1 ∨ v = 1) : t.run (waiting u v j) ⤳ dead := by
  have reject (d : Int) (pin : Only (8000+1*d) [])
      (D : Int) (eq : 2*residual u v j=P*D) (low : P ∣ D-d*period (v+j)) :
      t.run (waiting u v j) ⤳ dead :=
    Reader.wrong (wire_sees _ _ (period_unit (by omega)) eq low) pin.1 pin.2.1
  rcases lt_trichotomy u v with lt | rfl | gt
  · have one : u=1 := by omega
    refine reject (-4) (by decide) (-4*period (v+j)+8*P^(v-1)) ?_ ?_
    · unfold residual x
      rw [one, pow_one, factor (n := 1) pv, pow_one]
      ring
    · simp (disch := omega) [mod_zero, zero_pow]
  · have one : u=1 := by omega
    refine reject 4 (by decide) (-4*period (u+j)+8) ?_ ?_
    · unfold residual x
      rw [one, pow_one]
      ring
    · norm_num [mod_zero, period, zero_pow (by omega : u+j ≠ 0)]
  · have one : v=1 := by omega
    refine reject 8 (by decide) (-4*P^(u-1)*period (v+j)+8) ?_ ?_
    · unfold residual x
      rw [one, pow_one, factor (n := 1) pu, pow_one]
      ring
    · simp (disch := omega) [mod_zero, period, zero_pow]

private theorem clock {u v : Nat} (hu : 0 < u) (hv : 0 < v) (j : Nat) :
    t.run (waiting (u+1) (v+1) j) ⤳
      fork (t.run (waiting u v (j+1))) (t.run (ray 113 (residual u v (j+1))
        (period (v+(j+1))+residual u v (j+1)))) := by
  have freq : v+1+j = v+(j+1) := by omega
  have step : residual (u+1) (v+1) j=P*residual u v (j+1) := by
    unfold residual x
    rw [freq, pow_succ, pow_succ]
    ring
  unfold waiting
  rw [step, freq, ← mul_assoc, mul_comm 2 P, mul_assoc]
  have more : P ∣ 2*residual u v (j+1) := by
    simp (disch := omega) [residual, x, mod_zero, zero_pow]
  have see := wire_zero 8000 1 (period_unit (by omega : 0 < v+(j+1))) more
  have pin : Only 8000 [.delay,.splice] := by decide
  refine Reader.double (r := t.reader) (a := Key.delay) (b := Key.splice) see pin.1 pin.2.1 ?_ ?_
  · have tail := Pipe.zero (src := 8000) (s := 1) (dst := 8000) (t := 1) (h := 0)
      (A := 2*residual u v (j+1)) (B := period (v+(j+1))) (by decide) (by decide)
    rw [zero_mul, add_zero] at tail
    exact tail
  · have eq := Pipe.marker (src := 8000) (s := 1) (d := 0) (dst := 0) (t := 113) (h := 1)
      (A := P*(2*residual u v (j+1))) (U := residual u v (j+1)) (k := 2)
      (B := period (v+(j+1))) (by decide) (by decide) (by ring)
    simp only [one_mul, add_zero] at eq
    exact eq

theorem waitFor {u v : Nat} (pu : 0 < u) (pv : 0 < v) (j : Nat) :
    t.run (waiting u v j) ⤳
      check (u+j = 2*(v-u) ∧ j < v-u) (t.fifths (u+j) (v+j)) := by
  induction u generalizing v j with
  | zero => omega
  | succ u ih =>
    by_cases endAt : u+1 = 1 ∨ v = 1
    · rw [failed (by omega : ¬(u+1+j=2*(v-(u+1)) ∧ j<v-(u+1)))]
      exact t.outOfTime j pu pv endAt
    obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pv.ne'
    have hu : 0 < u := by omega
    have hv : 0 < v := by omega
    have next := (ih hu hv (j+1)).fork (t.secondGuess hu hv (Nat.succ_pos j))
    refine ((t.clock hu hv j).thenDo next).thenDo ?_
    rw [show u+1+j=u+(j+1) by omega, show v+1+j=v+(j+1) by omega]
    exact Flow.either (by omega) _

end Test
end Planar.Sieve
