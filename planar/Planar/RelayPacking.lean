import Planar.RelaySalvo

/-!
# Backing bits for private and stray fields
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)

noncomputable section
open Classical

variable {g : Scale} {target : ℕ}

/-- One fixed bit absorbs an optional unit of known sign. -/
theorem absorb {a x : ℤ} (sign : a = 1 ∨ a = -1) (bit : Bit x) :
    Bit (lamp (a = -1) + a*x) := by
  rcases sign with rfl|rfl <;> rcases bit with rfl|rfl <;> simp [lamp,Bit]

namespace Trial

/-- The only private tap aimed at s, if present, determines the
sign at every accidental delivery using that difference. -/
def negative (f : Field g target) (s : Site g target) : Prop :=
  ∃ k, (Feed.input ⟨f,k⟩).site = s ∧ (Feed.input ⟨f,k⟩).sign = -1

/-- A fixed bit at every private destination. -/
def cushion (f : Field g target) (i : ℤ) : Skew g target → ℤ
  | .plain => bed i f.val.2 f.val.1
  | .miss s _ _ => lamp (negative f s)

theorem cushion_bit (f : Field g target) (i : ℤ) (d : Skew g target) :
    Bit (cushion f i d) := by
  cases d with
  | plain => exact backing ..
  | miss s z h => exact lamp.bit _

theorem soaked (x : Grid g target) (safe : Switched x) (f : Field g target)
    (s z : Site g target) (h : z ≠ s) (i t : ℤ) :
    Bit (lamp (negative f s) + x.splash (.test f (.miss s z h)) i t) := by
  rw [Grid.test_miss]
  by_cases source : ∃ k, (Feed.input ⟨f,k⟩).site = s
  · obtain ⟨k,eq⟩ := source
    have replace : negative f s ↔ (Feed.input ⟨f,k⟩).sign = -1 := by
      refine ⟨?_,fun e => ⟨k,eq,e⟩⟩
      rintro ⟨m,e,sign⟩
      have same : m = k := distinct_inputs f (e.trans eq.symm)
      exact same ▸ sign
    rw [Fintype.sum_eq_single k]
    · simp only [replace,eq,if_true]
      exact absorb (Feed.fits ⟨f,k⟩).1 (safe.bit ..)
    · intro j ne
      have miss : (Feed.input ⟨f,j⟩).site ≠ s :=
        fun hit => ne (distinct_inputs f (hit.trans eq.symm))
      exact if_neg miss
  · have dark := not_exists.mp source
    simp only [if_neg (dark _),Finset.sum_const_zero,add_zero]
    exact lamp.bit _

theorem legible (p : Plan g target) (high : 180*beat ≤ target) (f : Field g target)
    (i t : ℤ) (d : Skew g target) : Bit (cushion f i d + p.grid.splash (.test f d) i t) := by
  cases d with
  | plain =>
    rw [cushion,Grid.test_plain]
    change Bit (sample p.grid f i t)
    rw [sample_eq]
    exact bits p high f i t
  | miss s z h => exact soaked _ p.switched f s z h i t

end Trial

namespace Drift

/-- Off-track contributions, all of known sign. -/
def stray : Drift g target → Prop
  | .main | .high _ => False
  | _ => True

/-- Stray shots and their opposite-signed compensators are assigned
different backgrounds; a cross tap has its own sign rule. -/
def catchBit : Drift g target → ℤ
  | .cross s _ _ => lamp (s.2 = false)
  | .shot v _ _ _ => lamp ((Tap.aim g target v).sign = -1)
  | .recoil v _ _ => lamp (-(Tap.aim g target v).sign = -1)
  | _ => 0

theorem backing (d : Drift g target) : Bit d.catchBit := by
  cases d with
  | main | high => exact .inl rfl
  | _ => exact lamp.bit _

theorem caught (p : Plan g target) (u : Stripe) (d : Drift g target) (loose : d.stray)
    (i t : ℤ) : Bit (d.catchBit + p.grid.splash (.track u d) i t) := by
  cases d with
  | main | high => contradiction
  | cross s z h =>
    rw [p.cancel]
    cases u with
    | signal b => rw [Grid.deflect_signal,add_zero]; exact backing _
    | challenge b =>
      rw [Grid.deflect_cross,Grid.kick,catchBit]
      cases s.2 with
      | true => simpa [lamp] using p.switched.bit z i (t-Pace.H)
      | false =>
        simpa [lamp] using absorb (a := -1) (.inr rfl) (p.switched.bit z i t)
  | shot v z h w =>
    rw [Grid.shot,Grid.unit]
    split
    · exact absorb (Tap.ready g target v).1 (p.switched.bit ..)
    · rw [add_zero]; exact backing _
  | recoil v z h =>
    rw [Grid.recoil,Grid.unit]
    split
    · have one := (Tap.ready g target v).1
      rw [← neg_mul]
      exact absorb (by omega) (p.switched.bit ..)
    · rw [neg_zero,add_zero]; exact backing _

end Drift

end

end Planar.Relay
