import Planar.RelayForetell

/-!
# Freezing the main-track slow terms at the cut
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)

noncomputable section
open Classical

variable {g : Scale} {target : ℕ}

namespace Grid

variable {p q : Plan g target} {n : ℕ} {x : Grid g target} {t : ℤ}

theorem tax_known (past : x.Follows p n) (near : t ≤ (n:ℤ)+1) (u : Stripe) (i : ℤ) :
    x.tax u i t = p.grid.tax u i t := by
  rw [tax,tax]
  refine Finset.sum_congr rfl ?_
  rintro ⟨a,s,⟨k,d⟩,b⟩ _
  have pos := (Pace.shift_bounds a).1
  have first := Pace.order.1
  have prev := past (some (barrel (.inl ⟨a,s,⟨k,d⟩,b⟩)))
    (i-((a.correction s).get k).1) (t-Pace.shift a) (by omega)
  simp only [unit,Tap.aim,prev]

/-- The residue at a field after removing all four fast families
from the reference display. -/
def fixed (p : Plan g target) (a : Aisle g target) (i t : ℤ) :=
  p.ink a i t - p.grid.spray a i t

theorem fixed_signal (p : Plan g target) (b : Bool) (i t : ℤ) :
    fixed p (.track (.signal b) .main) i t =
      p.stash .signal i t - p.earn .signal i t - p.debit i t := by
  rw [fixed,Plan.ink,spray_signal,Plan.slow]
  abel

theorem fixed_challenge (p : Plan g target) (b : Bool) (i t : ℤ) :
    fixed p (.track (.challenge b) .main) i t =
      p.stash .before i t + p.stash .after i t -
      (p.earn .before i t + p.earn .after i t) + (p.headwind i t-p.grid none i t) := by
  rw [fixed,Plan.ink,spray_challenge,Plan.slow]
  abel

theorem Retains.main (h : Retains p q n) (high : 180*beat ≤ target)
    (near : t ≤ (n:ℤ)+1) (u : Stripe) (i : ℤ) :
    fixed p (.track u .main) i t = fixed q (.track u .main) i t := by
  have keep := tax_known (h.previous high) near u i
  cases u with
  | signal b =>
    rw [p.tax_signal high,q.tax_signal high] at keep
    rw [fixed_signal,fixed_signal,h.stash high near,keep,h.debit high i near]
  | challenge b =>
    rw [p.tax_challenge high,q.tax_challenge high] at keep
    rw [fixed_challenge,fixed_challenge,h.stash high near,h.stash high near,keep,
      h.pins high near i]

theorem fixed_high (p : Plan g target) (s : Slot g target) (b : Bool) (i t : ℤ) :
    fixed p (.track (.challenge b) (.high s)) i t =
      -p.grid (some s) i (t-Pace.H) := by
  have eq : ∑ r, p.grid.dropAt (.inl r) (.track (.challenge b) (.high s)) i t =
      p.grid (some s) i t := by
    cases b <;> simp [dropAt,Jet.dest,Jet.sign,Jet.column,Jet.delay,Fintype.sum_option,Jet.loft]
  rw [fixed,Plan.ink,spray_eq,eq,Plan.slow,Plan.streak]
  abel

theorem fixed_other (p : Plan g target) (a : Aisle g target)
    (clear : ∀ u, a ≠ .track u .main ∧ ∀ s, a ≠ .track u (.high s)) (i t : ℤ) :
    fixed p a i t = 0 := by
  have out : ∀ b z, Jet.dest (.inl b) z ≠ a := by
    intro b z
    cases z with
    | none => exact (clear (.challenge b)).1.symm
    | some s => exact ((clear (.challenge b)).2 s).symm
  have dark : p.slow a i t = 0 := by
    cases a with
    | test | button => rfl
    | track u d =>
      cases d with
      | main => exact ((clear u).1 rfl).elim
      | high s => exact ((clear u).2 s rfl).elim
      | _ => cases u <;> rfl
  simp [fixed,Plan.ink,dark,spray_eq,dropAt,out]

end Grid

end

end Planar.Relay
