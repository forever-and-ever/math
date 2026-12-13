import Planar.Pipe

/-! # Reading runs of zero and testing homogeneous residues -/

namespace Planar.Sieve
open Mortality Compiler Tape

theorem power_unit (n : Nat) (h : 0 < n) : ¬P ∣ 1-P^n :=
  one_sub_power_not_dvd _ _ codingPrime_isPrime.1 h

theorem mul_unit {a b : Int} (ha : ¬P ∣ a) (hb : ¬P ∣ b) : ¬P ∣ a*b :=
  fun h => hb ((codingPrime_isPrime.int_dvd_mul h).resolve_left ha)

theorem unit_ne {a : Int} (h : ¬P ∣ a) : a ≠ 0 := fun e => h (e ▸ dvd_zero P)

theorem cancel_unit {a b : Int} {k : Nat} (ha : ¬P ∣ a) (div : P^k ∣ a*b) :
    P^k ∣ b := by
  induction k generalizing b with
  | zero => simp
  | succ k ih =>
    have h := (codingPrime_isPrime.int_dvd_mul
      ((dvd_pow_self _ (Nat.succ_ne_zero k)).trans div)).resolve_left ha
    obtain ⟨b,rfl⟩ := h
    rw [pow_succ',mul_left_comm a] at div
    rw [pow_succ']
    exact mul_dvd_mul_left P (ih ((mul_dvd_mul_iff_left (by decide : P ≠ 0)).mp div))

theorem cross {a b c d : Int} (h : SameLine (integerVector a b) (integerVector c d)) :
    a*d=c*b := by
  obtain ⟨s,_,h⟩ := h
  simp only [integerVector,Vec2.scale,Vec2.mk.injEq] at h
  have eq : (a:Rat)*d=c*(b:Rat) := by rw [h.1,h.2]; ring
  exact_mod_cast eq

namespace Pipe

/-- Fixed-length zero deletion. -/
def drain : Nat → Pipe
  | 0 => change 1 0 0 1 (by decide) (by decide)
  | k+1 => (cut 0).chain (drain k)

theorem drain_zero (v : Vec2) : (drain 0).act v = v := by
  simp [drain, act, change, IntMatrix2.cast, Matrix2.apply]

theorem delete (d x y : Int) :
    SameLine ((cut d).act (integerVector (d*y+P*x) y)) (integerVector x y) := by
  rw [cut_act,add_sub_cancel_left]
  exact scaled (s := P) (by decide) rfl rfl

theorem zero_delete (x y : Int) :
    SameLine ((cut 0).act (integerVector (P*x) y)) (integerVector x y) := by
  simpa using delete 0 x y

theorem drain_act (k : Nat) (x y : Int) :
    SameLine ((drain k).act (integerVector (P^k*x) y)) (integerVector x y) := by
  induction k with
  | zero => simp only [pow_zero,one_mul,drain_zero]; exact .refl _
  | succ k ih =>
    rw [pow_succ',mul_assoc,drain]
    exact follow (zero_delete _ _) ih

theorem drain_dvd {x y : Int} {k : Nat} (hy : ¬P ∣ y)
    (live : LocalAt codingPrime ((drain k).act (integerVector x y))) : P^k ∣ x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have nz := (local_integerVector (numerator := x) hy).1
    rw [drain,chain_act] at live
    have start := (drain k).back ((cut _).nz nz) live
    have hit := (deletion_local_iff_dvd codingPrime_isPrime 0 nz hy (.refl _)).mp start
    obtain ⟨z,rfl⟩ := (show P ∣ x by simpa using hit)
    have eq := (drain k).congruent (zero_delete z y)
    have next := LocalAt.of_sameLine live ((drain k).nz (local_integerVector hy).1) eq.symm
    rw [pow_succ']
    exact mul_dvd_mul_left P (ih next)

end Pipe
/-- Base-p evaluation, low end first. -/
def digits : List Int → Int
  | [] => 0
  | g::gs => g+P*digits gs

theorem digits_append (xs ys : List Int) : digits (xs++ys) = digits xs + P^xs.length*digits ys := by
  induction xs with
  | nil => simp [digits]
  | cons g gs ih => rw [List.cons_append, digits, ih, digits, List.length_cons, pow_succ']; ring

end Planar.Sieve
