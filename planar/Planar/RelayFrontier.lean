import Planar.RelayProducts

/-!
# Recursively enumerable completeness at every undecidable entry
-/

namespace Planar.Relay
open Primrec LeanWang.Kari.SignedPrimrec
open MatrixMortality Undecidability

noncomputable section
open Classical

namespace Search

open Encodable Nat.Partrec

variable {α : Type} [Primcodable α] {P : α → Prop} {d k : ℕ}

theorem Attested.re (h : Attested P) : REPred P := by
  obtain ⟨β,i,R,test,exactly⟩ := h
  let scan (a : α) (n : ℕ) : Option β :=
    (decode n : Option β).bind fun b => if R a b then Option.some b else none
  have effective : Primrec₂ scan :=
    Primrec.option_bind (Primrec.decode.comp snd)
      (Primrec.ite (test.comp (fst.comp fst) snd) (option_some.comp snd) (const none)).to₂
  refine (Partrec.rfindOpt effective.to_comp).dom_re.of_eq fun a => ?_
  rw [Nat.rfindOpt_dom,exactly]
  constructor
  · rintro ⟨n,b,hit⟩
    obtain ⟨y,_,step⟩ := Option.mem_bind_iff.mp hit
    split at step
    · next yes => exact ⟨y,yes⟩
    · contradiction
  · rintro ⟨y,yes⟩
    exact ⟨encode y,y,by simp [scan,yes]⟩

/-- Any semidecision procedure gives a reduction to the zero-input halting set. -/
theorem universal (h : REPred P) : P ≤₀ CodeHalts := by
  unfold REPred Partrec at h
  obtain ⟨c,spec⟩ := Code.exists_code.mp h
  have run := (Partrec.nat_iff.mpr (Code.exists_code.mpr ⟨c,rfl⟩)).comp
    (Primrec.fst.comp unpair).to_comp
  obtain ⟨e,hits⟩ := Code.exists_code.mp (Partrec.nat_iff.mp run)
  refine ⟨fun a => e.curry (encode a),
    (Code.primrec₂_curry.comp (const e) Primrec.encode).to_comp,fun a => ?_⟩
  simp [CodeHalts,Code.eval_curry,hits,spec,Part.dom_iff_mem,Part.mem_assert_iff]

/-- Guess a finite word, test nonemptiness and multiply. No bound on length is assumed. -/
theorem mortality_re : REPred (@MortalityProblem.Mortal d k) :=
  Attested.re ⟨List (Fin k),inferInstance,_,check_word,fun _ => Iff.rfl⟩

/-- Exactly the known undecidable region of the table, with the same
input convention and degree of unsolvability at every point. -/
theorem frontier_complete (covered : (2 ≤ d ∧ 4 ≤ k) ∨ (3 ≤ d ∧ 2 ≤ k)) :
    REPred (@MortalityProblem.Mortal d k) ∧
      ∀ {β : Type} [Primcodable β] {Q : β → Prop}, REPred Q → Q ≤₀ @MortalityProblem.Mortal d k :=
  ⟨mortality_re,fun h => (universal h).trans (frontier_hard covered)⟩

end Search

end

end Planar.Relay
