import Planar.FrameCode

/-!
# Reflected shears with a state guard

Each port drains at least one block. Even on an arbitrary word it must
therefore start at a complete corridor, in the specified state. It is
also allowed to discard a fixed number of whole blank blocks. Its shear
coefficient must be divisible by the logical radix.
-/

namespace Planar.Prism
open Mortality Compiler Tape Sieve
noncomputable section
variable {V : Type}

/-- One additional operation, from a single state to a single state. -/
structure Tap (V : Type) where
  /-- Required state. -/
  src : V
  /-- State installed after the operation. -/
  dst : V
  /-- Blank blocks skipped. -/
  skip : Nat
  pos : 0 < skip
  /-- Shear coefficient divided by the logical radix. -/
  weight : Int

namespace Graph
variable (g : Graph V)

/-- Delete the compulsory zeros, then apply the fixed mask. -/
def guess := (Pipe.drain g.reach).chain (Pipe.change 1 g.ink 0 1 (by decide) (by decide))

/-- Subtract the periodic background and the old mark. -/
def unload (i : V) := Pipe.change g.D (-g.anchor i) 0 g.D g.clear g.clear

/-- Restore the background with the new mark. -/
def load (j : V) := Pipe.change g.D (g.anchor j) 0 g.D g.clear g.clear

/-- Negate the signal and shear the denominator in physical coordinates. -/
def shear (w : Int) := Pipe.change (-g.U) 0 (P^(g.size-(g.focus+1))*w) g.U (by simpa using g.unscaled) g.unscaled

/-- One physical matrix, including both the guard and the change of coordinates. -/
def tap (p : Tap V) :=
  (g.unload p.src).chain ((Pipe.drain (g.size*p.skip)).chain
    ((g.shear p.weight).chain (g.load p.dst)))

theorem guess_act (x y : Int) :
    SameLine (g.guess.act (integerVector (P^g.reach*x) y)) (integerVector (x+g.ink*y) y) := by
  refine Pipe.follow (Pipe.drain_act _ _ _) ?_
  rw [Pipe.change_act]
  simp only [one_mul,mul_zero,zero_mul,zero_add]
  exact .refl _

theorem guess_guard {x y : Int} (hy : ¬P ∣ y)
    (ok : LocalAt codingPrime (g.guess.act (integerVector x y))) : P^g.reach ∣ x := by
  rw [guess,Pipe.chain_act] at ok
  exact Pipe.drain_dvd hy ((Pipe.change ..).back
    ((Pipe.drain _).nz (local_integerVector hy).1) ok)

theorem tap_guard (p : Tap V) {x y : Int} (hy : ¬P ∣ y)
    (ok : LocalAt codingPrime ((g.tap p).act (integerVector x y))) :
    P^(g.size*p.skip) ∣ g.D*x-g.anchor p.src*y := by
  rw [tap,Pipe.chain_act,Pipe.chain_act,unload,Pipe.change_act] at ok
  simp only [mul_zero,zero_mul,zero_add,neg_mul,← sub_eq_add_neg] at ok
  have unit := mul_unit g.clear hy
  exact Pipe.drain_dvd unit (((g.shear _).chain (g.load _)).back
    ((Pipe.drain _).nz (local_integerVector unit).1) ok)

theorem tap_header (p : Tap V) {x y : Int} (hy : ¬P ∣ y)
    (ok : LocalAt codingPrime ((g.tap p).act (integerVector x y))) : g.Header p.src x y :=
  (pow_dvd_pow P (g.bounds.2.2.2.le.trans (Nat.le_mul_of_pos_right _ p.pos))).trans
    (g.tap_guard p hy ok)

theorem tap_div (p : Tap V) (a : Int) {b : Int} (unit : ¬P ∣ b)
    (ok : LocalAt codingPrime ((g.tap p).act (g.point p.src a b))) :
    g.Z^p.skip ∣ g.gain*a := by
  have div := g.tap_guard p (mul_unit g.clear unit) ok
  rw [show g.D*g.num (g.mark (g.u.loc p.src)) a b-g.anchor p.src*(g.D*b)=
      g.D*(g.D*(g.gain*a)) by unfold num anchor; ring] at div
  rw [Z,← pow_mul]
  exact cancel_unit g.clear (cancel_unit g.clear div)

private theorem lift_shear (w : Int) :
    P*(P^(g.size-(g.focus+1))*w)*g.gain=g.U*(g.Z*w) := by
  have id : P*P^(g.size-(g.focus+1))*P^g.focus=g.Z := by
    rw [← pow_succ',← pow_add,show g.size-(g.focus+1)+1+g.focus=g.size by
      have := g.bounds.2.2.2; omega]
    rfl
  unfold gain
  linear_combination g.U*w*id

theorem tap_act (p : Tap V) (a b : Int) :
    SameLine ((g.tap p).act (g.point p.src (g.Z^p.skip*a) b))
      (g.point p.dst (-a) (b+g.Z*p.weight*a)) := by
  have nz := unit_ne g.clear
  have strip : SameLine ((g.unload p.src).act (g.point p.src (g.Z^p.skip*a) b))
      (integerVector (P^(g.size*p.skip)*(g.gain*a)) b) := by
    rw [unload,point,Pipe.change_act,Z,pow_mul]
    exact scaled (mul_ne_zero nz nz) (by unfold num anchor; ring) (by ring)
  refine Pipe.follow strip (Pipe.follow (Pipe.drain_act _ _ _) ?_)
  have change : SameLine ((g.shear p.weight).act (integerVector (g.gain*a) b))
      (integerVector (g.gain*(-a)) (b+g.Z*p.weight*a)) := by
    rw [shear,Pipe.change_act]
    exact scaled (unit_ne g.unscaled) (by ring) (by
      linear_combination a*g.lift_shear p.weight)
  refine Pipe.follow change ?_
  rw [load,Pipe.change_act,point]
  exact scaled (s := (1:Int)) (by decide) (by unfold num anchor; ring) (by ring)

end Graph
end
end Planar.Prism
