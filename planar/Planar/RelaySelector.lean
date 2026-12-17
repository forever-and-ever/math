import Planar.RelaySearch

/-!
# A computable selector of verified readers
-/

namespace Planar.Relay
open Primrec LeanWang.Kari.SignedPrimrec
open MatrixMortality ReturnHinge
open Sieve Calendar Shuttle Shuttle.Scale

noncomputable section
open Classical

namespace Search

/-- The only varying datum on the pulse machine. -/
def address (i : ℕ) := frame.addr (frame.input i)

theorem address_effective : Primrec address :=
  nat_add.comp (nat_mul.comp (const 41) (nat_add.comp target_effective
    (const frame.shift))) (const 504)

theorem selection :
    ∃ f : ℕ → Offer, Computable f ∧ ∀ i, Valid frame (address i) (instrument (f i)) := by
  have test := (model.comp (snd (α := ℕ))).valid frame (address_effective.comp fst)
  exact Attested.select (P := fun i a => Valid frame (address i) (instrument a))
    test (fun i => supply _ _ (far frame _).le)

/-- Computable selection, the exact all-word equivalence and the two
ranks on every input, before clearing the denominators. -/
theorem rational_effective :
    ∃ f : ℕ → Offer, Computable f ∧ ∀ i, let m := instrument (f i)
      (m.dead ↔ Mortality.SourceMachine.U2Halts i) ∧
      m.dial.device.clock.rank = 3 ∧ (m.dial.device.enter*m.dial.device.exitChart).rank = 2 := by
  obtain ⟨f,effective,ok⟩ := selection
  exact ⟨f,effective,fun i => ⟨(ok i).halting,(instrument (f i)).fit.ranks⟩⟩

end Search

end

end Planar.Relay
