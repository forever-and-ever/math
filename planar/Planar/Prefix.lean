import Planar.Wire
import Mathlib.Data.ZMod.Basic

/-!
# Reading a prefix

A matrix may begin with several digit deletions. They are all compulsory:
a local endpoint implies that the whole prefix was locally readable.
-/

namespace Planar.Sieve
open Mortality Compiler Tape

theorem one_live : (1 : ZMod codingPrime) ≠ 0 := by decide

theorem mod_zero (x : Int) : P ∣ x ↔ (x : ZMod codingPrime) = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).symm

theorem factor {n m : Nat} (h : n ≤ m) : P^m = P^n*P^(m-n) := by
  rw [← pow_add, Nat.add_sub_of_le h]

/-- Consecutive digit checks followed by one fixed transformation. -/
def Pipe.read : List Int → Pipe → Pipe
  | [], tail => tail
  | d::ds, tail => (cut d).chain (read ds tail)

/-- Constant translation in the affine chart. -/
def Pipe.shift (q : Int) : Pipe := change 1 q 0 1 (by decide) (by decide)

theorem Pipe.shift_wire (q r s A B : Int) :
    (shift r).act (wire q s A B) = wire (q+r) s A B := by
  rw [wire, shift, change_act, wire]
  congr 1 <;> ring

/-- The observed initial digits of a point, in deletion order. -/
inductive Window : Vec2 → List Int → Prop
  | nil (v : Vec2) : Window v []
  | cons {v w : Vec2} {d : Int} {ds : List Int} (seen : Sees v d)
      (next : SameLine ((Pipe.cut d).act v) w) (tail : Window w ds) : Window v (d::ds)

namespace Window
variable {v u : Vec2} {ds : List Int} {d : Int}

theorem change (h : Window v ds) (eq : SameLine u v) : Window u ds := by
  cases h with
  | nil => exact .nil _
  | cons read step tail =>
    exact .cons (read.same eq) (((Pipe.cut _).congruent eq).trans step) tail

theorem head (h : Window v (d::ds)) : Sees v d := by
  cases h with
  | cons seen => exact seen

theorem tail (h : Window v (d::ds)) : Window ((Pipe.cut d).act v) ds := by
  cases h with
  | cons _ step rest => exact rest.change step

/-- Two prefixes can differ literally at their first incongruent spelling
only if the two representatives have the same digit modulo p. -/
def fits : List Int → List Int → Bool
  | [], _ | _, [] => true
  | a::xs, b::ys => if a=b then fits xs ys else decide (P ∣ a-b)

theorem digit {a b : Int} (sa : Sees v a) (sb : Sees v b) : P ∣ a-b :=
  sa.cut.mp (sb.cut.mpr (by rw [sub_self]; exact dvd_zero _))

theorem compatible {xs ys : List Int} (h : Window v xs) (k : Window v ys) :
    fits xs ys = true := by
  induction xs generalizing v ys with
  | nil => rfl
  | cons a xs ih =>
    cases ys with
    | nil => rfl
    | cons b ys =>
      rw [fits]
      split
      · rename_i eq
        subst b
        exact ih h.tail k.tail
      · exact decide_eq_true (digit h.head k.head)

theorem permits {xs ys : List Int} (h : Window v xs) {f : Pipe}
    (nz : v.Nonzero) (live : LocalAt codingPrime ((Pipe.read ys f).act v)) : fits xs ys = true := by
  induction ys generalizing v xs with
  | nil => cases xs <;> rfl
  | cons b ys ih =>
    rw [Pipe.read, Pipe.chain_act] at live
    cases xs with
    | nil => rfl
    | cons a xs =>
      rw [fits]
      have intact := (Pipe.cut b).nz nz
      split
      · rename_i eq
        subst b
        exact ih h.tail intact live
      · exact decide_eq_true (h.head.cut.mp ((Pipe.read _ _).back intact live))

end Window
end Planar.Sieve
