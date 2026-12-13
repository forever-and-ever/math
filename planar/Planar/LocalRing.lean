import Planar.Base
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Two tests on one rational number

Use the ordinary order and divisibility by the coding prime simultaneously.
In the subring of rationals with denominator prime to P, the units are
exactly the elements not divisible by P.
-/

namespace Planar.Sieve
open Mortality Tape

private theorem product {m n : Int} (hm : ¬P ∣ m) (hn : ¬P ∣ n) : ¬P ∣ m*n :=
  fun hit => hn ((codingPrime_isPrime.int_dvd_mul hit).resolve_left hm)

private theorem cancel {m n : Int} (hn : ¬P ∣ n) {k : Nat} (h : P^k ∣ n*m) :
    P^k ∣ m := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    have hit := (codingPrime_isPrime.int_dvd_mul
      ((dvd_pow_self _ (Nat.succ_ne_zero k)).trans h)).resolve_left hn
    obtain ⟨m,rfl⟩ := hit
    rw [pow_succ',mul_left_comm n] at h
    rw [pow_succ']
    exact mul_dvd_mul_left P (ih ((mul_dvd_mul_iff_left (by decide : P≠0)).mp h))

/-- Rational numbers integral at P. -/
def localRing : Subring Rat where
  carrier := {x | ∃ m n : Int, ¬P ∣ n ∧ n*x=(m : Rat)}
  zero_mem' := ⟨0,1,by decide,by simp⟩
  one_mem' := ⟨1,1,by decide,by simp⟩
  add_mem' := by
    rintro x y ⟨a,b,u,h⟩ ⟨c,d,v,k⟩
    exact ⟨a*d+b*c,b*d,product u v,by push_cast; linear_combination d*h+b*k⟩
  neg_mem' := by
    rintro x ⟨a,b,u,h⟩
    exact ⟨-a,b,u,by simp [h]⟩
  mul_mem' := by
    rintro x y ⟨a,b,u,h⟩ ⟨c,d,v,k⟩
    exact ⟨a*c,b*d,product u v,by push_cast; rw [mul_mul_mul_comm,h,k]⟩

/-- Common coefficient ring of the streams. -/
abbrev R := ↥localRing

instance : IsStrictOrderedRing R :=
  Function.Injective.isStrictOrderedRing Subtype.val rfl rfl (fun _ _ => rfl)
    (fun _ _ => rfl) .rfl .rfl

/-- The nonunit prime in R. -/
abbrev pole : R := P

theorem integral_dvd {k : Nat} {d : Int} (h : pole^k ∣ (d:R)) : P^k ∣ d := by
  obtain ⟨x,eq⟩ := h
  obtain ⟨a,b,u,line⟩ := x.property
  have e : (b:Rat)*d=(P:Rat)^k*a := by
    have lift := congrArg (fun t : R => (t:Rat)) eq
    simp only [pole,Subring.coe_mul,Subring.coe_intCast,Subring.coe_pow] at lift
    rw [lift,mul_left_comm,line]
  exact cancel u ⟨a,by exact_mod_cast e⟩

theorem pole_one : ¬pole ∣ 1 := by
  intro h
  have u : P^1 ∣ (1:Int) := integral_dvd (by simpa using h)
  exact (by decide : ¬P^1 ∣ 1) u

theorem of_unit {x : R} (h : IsUnit x) : ¬pole ∣ x :=
  fun hit => pole_one (hit.trans h.dvd)

theorem int_unit {d : Int} (h : ¬P ∣ d) : IsUnit (d:R) := by
  have nz : (d:Rat) ≠ 0 := by exact_mod_cast (show d≠0 from fun e => h (e ▸ dvd_zero _))
  let y : R := ⟨(d:Rat)⁻¹,1,d,h,by rw [mul_inv_cancel₀ nz,Int.cast_one]⟩
  have prod : (d:R)*y=1 := Subtype.ext (by simp [y,nz])
  exact ⟨⟨_,y,prod,mul_comm _ _ |>.trans prod⟩,rfl⟩

theorem unit_of {x : R} (h : ¬pole ∣ x) : IsUnit x := by
  obtain ⟨a,b,hb,e⟩ := x.property
  have eq : (b:R)*x=a := Subtype.ext (by simpa using e)
  have ha : ¬P ∣ a := by
    rintro ⟨c,rfl⟩
    have div : pole ∣ (b:R)*x := ⟨(c:R),by rw [eq,Int.cast_mul]⟩
    exact h ((int_unit hb).dvd_mul_left.mp div)
  exact isUnit_of_mul_isUnit_right (eq.symm ▸ int_unit ha : IsUnit ((b:R)*x))

theorem unit_add {x y : R} (h : IsUnit x) (hit : pole ∣ y) : IsUnit (x+y) :=
  unit_of fun bad => of_unit h ((dvd_add_left hit).mp bad)

theorem unit_sub {x y : R} (h : IsUnit x) (hit : pole ∣ y) : IsUnit (x-y) :=
  unit_of fun bad => of_unit h ((dvd_sub_left hit).mp bad)

end Planar.Sieve
