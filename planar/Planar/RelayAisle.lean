import Planar.RelayDebts

/-!
# Classifying phase expressions

A private destination has a single formal difference between
sites. An activation has degree one in the site symbols; every
output has degree zero. The first signal track has no offset of
its own.
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)

noncomputable section
open Classical

/-- One ordinary difference at a private field, or no difference
when the source is the intended one. -/
inductive Skew (g : Scale) (target : ℕ)
  | plain
  | miss (s z : Site g target) (other : z ≠ s)

/-- An output track. Each private field has its own base. -/
abbrev Axis (g : Scale) (target : ℕ) := Stripe ⊕ Trial.Field g target

/-- An entire family before inserting the column displacements. -/
inductive Aisle (g : Scale) (target : ℕ)
  | button (s : Site g target)
  | track (u : Stripe) (d : Drift g target)
  | test (f : Trial.Field g target) (d : Skew g target)

variable {g : Scale} {target : ℕ}

/-- Formal difference of private source sites. -/
def Skew.code : Skew g target → Site g target → ℤ
  | .plain => 0
  | .miss s z _ => unitAt z - unitAt s

theorem Skew.injective : Function.Injective (code (g := g) (target := target)) := by
  intro a b same
  cases a <;> cases b
  case plain.plain => rfl
  case plain.miss s z other =>
    have eq := unitAt_injective (sub_eq_zero.mp same.symm)
    exact (other eq).elim
  case miss.plain s z other =>
    have eq := unitAt_injective (sub_eq_zero.mp same)
    exact (other eq).elim
  case miss.miss s z other t v ne =>
    have eq : s = t := by
      have h := congrFun same s
      by_contra diff
      simp [code,unitAt,diff,other.symm] at h
      split at h <;> omega
    subst t
    rw [code,code,sub_left_inj] at same
    cases unitAt_injective same
    rfl

theorem Skew.bounded (d : Skew g target) (v : Site g target) :
    -2 ≤ d.code v ∧ d.code v ≤ 2 := by
  cases d with
  | plain => simp [code]
  | miss => simp only [code,Pi.sub_apply,unitAt]; split_ifs <;> omega

theorem unit_weight {ι : Type} [Fintype ι] (a : ι) (w : ι → ℤ) :
    ∑ i, unitAt a i * w i = w a := by
  simp [unitAt,ite_mul]

theorem unit_sum {ι : Type} [Fintype ι] (a : ι) : ∑ i, unitAt a i = 1 := by
  simpa using unit_weight a (fun _ => 1)

theorem Drift.degree (d : Drift g target) : ∑ i, d.code i = 0 := by
  cases d <;> simp [code,Finset.sum_add_distrib,Finset.sum_sub_distrib,unit_sum]

theorem Skew.degree (d : Skew g target) : ∑ i, d.code i = 0 := by
  cases d <;> simp [code,Finset.sum_sub_distrib,unit_sum]

namespace Aisle

/-- Site component. -/
def sites : Aisle g target → Site g target → ℤ
  | .button s => unitAt s
  | .track _ d => d.code
  | .test _ d => d.code

/-- Track component, with signal zero as the origin. -/
def rail : Aisle g target → Axis g target
  | .button _ => .inl (.signal false)
  | .track u _ => .inl u
  | .test f _ => .inr f

theorem bounded (a : Aisle g target) (v : Site g target) :
    -2 ≤ a.sites v ∧ a.sites v ≤ 2 := by
  cases a with
  | button => rw [sites,unitAt]; split <;> omega
  | track _ d => exact d.bounded v
  | test _ d => exact d.bounded v

theorem split {a b : Aisle g target} (diff : a.sites = b.sites) (tag : a.rail = b.rail) :
    a = b := by
  have degree := congrArg (fun w : Site g target → ℤ => ∑ i, w i) diff
  cases a <;> cases b <;>
    simp only [sites,rail,unit_sum,Drift.degree,Skew.degree,reduceCtorEq,one_ne_zero,
      zero_ne_one] at degree tag diff
  case button.button => rw [unitAt_injective diff]
  case track.track =>
    rw [Sum.inl.inj tag,Drift.injective diff]
  case test.test =>
    rw [Sum.inr.inj tag,Skew.injective diff]

end Aisle
end

end Planar.Relay
