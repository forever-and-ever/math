import Planar.RelayRoute

/-!
# Signed responses to an arbitrary grid
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)

noncomputable section
open Classical

variable {g : Scale} {target : ℕ}

/-- All nonprompt deliveries. The prompt responses are accounted
for together with the slow challenges in the ledger. -/
abbrev Hose (g : Scale) (target : ℕ) :=
  (Bool × Slot g target) ⊕ (Tap × Bool) ⊕ Feed g target

theorem lanes {s : Site g target} {i : ℤ} (hit : openAt s i) : -14 ≤ i ∧ i ≤ 33 := by
  cases s with
  | none =>
    rcases Post.range hit with l|m|r <;> omega
  | some s =>
    change 0 ≤ i ∧ i ≤ 6 at hit
    omega

namespace Grid

variable (x : Grid g target)

/-- The response of a single tap at a single output. -/
def dropAt (j : Jet g target) (a : Aisle g target) (i t : ℤ) :=
  ∑ z, if Jet.dest j z = a then
    Jet.sign j * x z (i-Jet.column j) (t-Jet.delay j) else 0

/-- Signed sum excluding prompt challenges. -/
def splash (a : Aisle g target) (i t : ℤ) :=
  ∑ k : Hose g target, x.dropAt (.inr k) a i t

/-- Signed sum of all four fast families. -/
def spray (a : Aisle g target) (i t : ℤ) :=
  ∑ j : Jet g target, x.dropAt j a i t

theorem spray_eq (a : Aisle g target) (i t : ℤ) :
    x.spray a i t = (∑ b, x.dropAt (.inl b) a i t) + x.splash a i t := by
  rw [spray,Fintype.sum_sum_type]
  rfl

theorem splash_eq (a : Aisle g target) (i t : ℤ) :
    x.splash a i t =
      (∑ b, ∑ s, x.dropAt (.inr (.inl (b,s))) a i t) +
      ((∑ v : Tap, ∑ b, x.dropAt (.inr (.inr (.inl (v,b)))) a i t) +
      ∑ f : Trial.Field g target, ∑ k, x.dropAt (.inr (.inr (.inr ⟨f,k⟩))) a i t) := by
  rw [splash,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Fintype.sum_prod_type,Fintype.sum_sigma]

theorem dry (safe : Switched x) (j : Jet g target) (a : Aisle g target) {i : ℤ} (t : ℤ)
    (far : ¬(-78 ≤ i ∧ i ≤ 130)) : x.dropAt j a i t = 0 := by
  refine Finset.sum_eq_zero fun z _ => ?_
  have outside : ¬openAt z (i-Jet.column j) := by
    intro h
    have band := lanes h
    have jet := Jet.margins j
    omega
  simp [safe.off z _ _ outside]

theorem splash_out (safe : Switched x) (a : Aisle g target) {i : ℤ} (t : ℤ)
    (far : ¬(-78 ≤ i ∧ i ≤ 130)) : x.splash a i t = 0 :=
  Finset.sum_eq_zero fun _ _ => x.dry safe _ _ _ far

theorem spray_out (safe : Switched x) (a : Aisle g target) {i : ℤ} (t : ℤ)
    (far : ¬(-78 ≤ i ∧ i ≤ 130)) : x.spray a i t = 0 :=
  Finset.sum_eq_zero fun _ _ => x.dry safe _ _ _ far

theorem drop_button (j : Jet g target) (s : Site g target) (i t : ℤ) :
    x.dropAt j (.button s) i t = 0 := by
  refine Finset.sum_eq_zero fun z _ => ?_
  rcases j with _ | (⟨_,w⟩ | (⟨v,b⟩|f)) <;> simp [Jet.dest]

theorem splash_button (s : Site g target) (i t : ℤ) : x.splash (.button s) i t = 0 :=
  Finset.sum_eq_zero fun _ _ => x.drop_button _ _ _ _

theorem spray_button (s : Site g target) (i t : ℤ) : x.spray (.button s) i t = 0 :=
  Finset.sum_eq_zero fun _ _ => x.drop_button _ _ _ _

theorem spray_test (f : Trial.Field g target) (d : Skew g target) (i t : ℤ) :
    x.spray (.test f d) i t = x.splash (.test f d) i t := by
  rw [spray_eq]
  simp [dropAt,Jet.dest]

theorem spray_signal (b : Bool) (d : Drift g target) (i t : ℤ) :
    x.spray (.track (.signal b) d) i t = x.splash (.track (.signal b) d) i t := by
  rw [spray_eq]
  simp [dropAt,Jet.dest]

theorem spray_challenge (b : Bool) (i t : ℤ) :
    x.spray (.track (.challenge b) .main) i t =
    x none i t + x.splash (.track (.challenge b) .main) i t := by
  rw [spray_eq]
  simp [dropAt,Jet.dest,Jet.sign,Jet.column,Jet.delay,Fintype.sum_option,Jet.loft]

end Grid

end

end Planar.Relay
