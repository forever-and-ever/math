import Planar.RelayCompass

/-!
# Formal differences of ordinary sites

Each track is considered separately. Off-target responses have a
signature on the site offsets, before the small column displacement.
A primary tap uses an early slot. Its mate is late, as is the slot
used by the auxiliary cancellation.
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)

noncomputable section
open Classical

/-- Source of the primary tap x. -/
def barrel {g : Scale} {target : ℕ} (x : Tap) : Slot g target := (.send x false,false)

/-- Source of its compensating tap. The other member of this pair is
not a primary source. -/
def brace {g : Scale} {target : ℕ} (x : Tap) : Slot g target := (.send x true,true)

/-- Main, ordinary high, cross and two off-target programmable responses.
The missing choices in the last three cases are intended coincidences. -/
inductive Drift (g : Scale) (target : ℕ)
  | main
  | high (s : Slot g target)
  | cross (s : Slot g target) (z : Site g target) (other : z ≠ some s)
  | shot (x : Tap) (z : Site g target) (other : z ≠ some (barrel x))
      (free : z ≠ some (mate (barrel x)))
  | recoil (x : Tap) (z : Site g target) (other : z ≠ some (brace x))

variable {g : Scale} {target : ℕ} {x y : Tap} {s w : Slot g target} {z v : Site g target}

/-- One coefficient in a formal site offset. -/
def unitAt {ι : Type} (a i : ι) : ℤ := if i = a then 1 else 0

theorem unitAt_injective {ι : Type} : Function.Injective (unitAt (ι := ι)) := by
  intro a b eq
  have value := congrFun eq a
  by_contra ne
  simp [unitAt,ne] at value

theorem mate_ne (s : Slot g target) : mate s ≠ s := by
  obtain ⟨v,b⟩ := s
  cases b <;> simp [mate]

theorem mate_involutive (s : Slot g target) : mate (mate s) = s := by simp [mate]

theorem mates {x y : Slot g target} (h : mate x = mate y) : x = y := by
  rw [← mate_involutive x,h,mate_involutive]

theorem barrel_injective (g : Scale) (target : ℕ) :
    Function.Injective (barrel (g := g) (target := target)) := by
  intro a b h
  simpa [barrel] using h

theorem brace_injective (g : Scale) (target : ℕ) :
    Function.Injective (brace (g := g) (target := target)) := by
  intro a b h
  simpa [brace] using h

theorem brace_ne (x y : Tap) : brace (g := g) (target := target) x ≠ barrel y := by
  simp [brace,barrel]

theorem brace_far (x y : Tap) : brace (g := g) (target := target) x ≠ mate (barrel y) := by
  simp [brace,barrel,mate]

namespace Drift

/-- The vector of coefficients of the independent site offsets. -/
def code : Drift g target → Site g target → ℤ
  | .main => 0
  | .high s => unitAt (some s) - unitAt none
  | .cross s z _ => unitAt z - unitAt none + unitAt (some (mate s)) - unitAt (some s)
  | .shot x z _ _ => unitAt z - unitAt (some (barrel x))
  | .recoil x z _ => unitAt z - unitAt (some (brace x)) +
      unitAt (some (mate (barrel x))) - unitAt (some (barrel x))

theorem bounded (d : Drift g target) (v : Site g target) : -2 ≤ d.code v ∧ d.code v ≤ 2 := by
  have bounds (u : Site g target) : 0 ≤ unitAt u v ∧ unitAt u v ≤ 1 := by
    rw [unitAt]; split <;> omega
  cases d with
  | main => simp [code]
  | high w =>
    have := bounds (some w)
    have := bounds none
    simp only [code,Pi.sub_apply]
    omega
  | cross s z _ =>
    have := bounds z
    have := bounds none
    have := bounds (some (mate s))
    have := bounds (some s)
    simp only [code,Pi.add_apply,Pi.sub_apply]
    omega
  | shot x z _ _ =>
    have := bounds z
    have := bounds (some (barrel x))
    simp only [code,Pi.sub_apply]
    omega
  | recoil x z _ =>
    have := bounds z
    have := bounds (some (brace x))
    have := bounds (some (mate (barrel x)))
    have := bounds (some (barrel x))
    simp only [code,Pi.add_apply,Pi.sub_apply]
    omega

/-- Which ordinary offsets occur negatively. The auxiliary offset
always survives; the primary can cancel against the source. -/
def debt : Drift g target → Slot g target → Prop
  | .main | .high _ => fun _ => False
  | .cross s _ _ => fun v => v = s
  | .shot x _ _ _ => fun v => v = barrel x
  | .recoil x z _ => fun v => v = brace x ∨ v = barrel x ∧ z ≠ some v

theorem negative (d : Drift g target) (v : Slot g target) :
    d.code (some v) < 0 ↔ d.debt v := by
  cases d with
  | main => simp [code,debt]
  | high => simp [code,debt,unitAt]; split <;> omega
  | cross s z ne =>
    by_cases eq : v = s
    · subst v
      simp [code,debt,unitAt,ne.symm,(mate_ne s).symm]
    · simp [code,debt,unitAt,eq]
      split_ifs <;> omega
  | shot x z ne _ =>
    by_cases eq : v = barrel x
    · subst v
      simp [code,debt,unitAt,ne.symm]
    · simp [code,debt,unitAt,eq]
      split <;> omega
  | recoil x z ne =>
    by_cases eq : v = brace x
    · subst v
      simp [code,debt,unitAt,ne.symm,brace_far,brace_ne]
    · by_cases same : v = barrel x
      · subst v
        simp [code,debt,unitAt,eq,(mate_ne (barrel x : Slot g target)).symm,eq_comm]
        split <;> simp <;> assumption
      · simp [code,debt,unitAt,eq,same]
        split_ifs <;> omega

end Drift
end

end Planar.Relay
