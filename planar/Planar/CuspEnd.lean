import Planar.CuspLanguage
import Planar.RelayEnd

/-! # A single undecidable rational subset of the Collatz group -/

namespace Planar.Cusp
open Mortality

/-- An accepted word takes −N to zero. -/
def Hits (L : Language Key) (N : ℕ) := ∃ w ∈ L, run w (-(N : ℚ)) = 0

/-- An accepted word realizes the entire translation by N. -/
def Contains (L : Language Key) (N : ℕ) := ∃ w ∈ L, ∀ x, run w x = x + (N : ℚ)

private theorem Pad.append {w v} (h : Pad w) (p : Pad v) : Pad (w ++ v) := by
  induction h with
  | nil => exact p
  | step a _ ih => rw [List.append_assoc]; exact .step a ih

private theorem Wash.append {b w v} (h : Wash b w) (p : Pad v) : Wash b (w ++ v) := by
  induction h with
  | done pad => rw [List.append_assoc]; exact .done (pad.append p)
  | turn _ ih => rw [List.append_assoc]; exact .turn ih
  | step b d _ ih => rw [List.append_assoc]; exact .step b d ih

private theorem Trace.append {s w v} (h : Trace s w) (p : Pad v) : Trace s (w ++ v) := by
  induction h with
  | stop wash => rw [List.append_assoc]; exact .stop (wash.append p)
  | fire l j order high ok _ ih =>
    rw [List.append_assoc, List.append_assoc, List.append_assoc]
    exact .fire l j order high ok ih

theorem translations (N : ℕ) : Contains script N ↔ Hits script N := by
  constructor
  · rintro ⟨w,h,rule⟩
    exact ⟨w,h,by rw [rule,neg_add_cancel]⟩
  · rintro ⟨w,h,hit⟩
    obtain ⟨v,p,rule⟩ := normalize _ _ hit
    exact ⟨_,Trace.append h p,fun x => by rw [rule,sub_neg_eq_add]⟩

theorem effective : Primrec query := by
  have power : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact Primrec.nat_add.comp
    (power.comp (Primrec.const 324) (power.comp (Primrec.const 2) Primrec.id)) (Primrec.const 6)

theorem hard : Relay.Halts ≤₀ Hits script ∧ Relay.Halts ≤₀ Contains script := by
  have lift (P : ℕ → Prop) (spec : ∀ n, P (query n) ↔ SourceMachine.U2Halts n) :
      Relay.Halts ≤₀ P :=
    SourceMachine.LeanWangMortality.halting_manyOneReducible_mortalityFamily_unconditional.trans
      ⟨_,effective.to_comp,fun n => (Main.mortalityFamily_iff_u2Halts n).trans (spec n).symm⟩
  exact ⟨lift _ incidence, lift _ (fun n => (translations _).trans (incidence n))⟩

/-- The program is fixed; the input is just a nonnegative translation length. -/
theorem undecidable : ∃ L : Language Key, L.IsRegular ∧
    ¬ ComputablePred (Hits L) ∧ ¬ ComputablePred (Contains L) := by
  have no {P : ℕ → Prop} (h : Relay.Halts ≤₀ P) : ¬ ComputablePred P :=
    fun dec => ComputablePred.halting_problem 0
      (ComputablePred.computable_of_manyOneReducible h dec)
  exact ⟨script,regular,no hard.1,no hard.2⟩

end Planar.Cusp
