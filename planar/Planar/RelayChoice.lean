import Planar.RelayBundle

/-!
# Computable selection by terminating certificate search
-/

namespace Planar.Relay
open Primrec LeanWang.Kari.SignedPrimrec

noncomputable section
open Classical

namespace Search

open Encodable

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

/-- Search the pair of an output and its evidence. Only the existence
of some certified output is needed to prove totality. -/
theorem Attested.select {P : α → β → Prop} (h : Attested fun p : α × β => P p.1 p.2)
    (total : ∀ a, ∃ b, P a b) :
    ∃ f : α → β, Computable f ∧ ∀ a, P a (f a) := by
  obtain ⟨δ,i,R,test,exactly⟩ := h
  let scan (a : α) (n : ℕ) : Option β :=
    (Encodable.decode n : Option (β × δ)).bind fun y => if R (a,y.1) y.2 then Option.some y.1 else none
  have effective : Primrec₂ scan :=
    Primrec.option_bind (Primrec.decode.comp snd)
      (Primrec.ite (test.comp ((fst.comp fst).pair (fst.comp snd)) (snd.comp snd))
        (option_some.comp (fst.comp snd)) (const none)).to₂
  have terminate (a : α) : (Nat.rfindOpt (scan a)).Dom := by
    obtain ⟨b,p⟩ := total a
    obtain ⟨z,proof⟩ := (exactly (a,b)).mp p
    refine Nat.rfindOpt_dom.mpr ⟨encode (b,z),b,?_⟩
    simp [scan,proof]
  refine ⟨fun a => (Nat.rfindOpt (scan a)).get (terminate a),
    (Partrec.rfindOpt effective.to_comp).of_eq (fun a => (Part.some_get (terminate a)).symm),?_⟩
  intro a
  obtain ⟨n,hit⟩ := Nat.rfindOpt_spec (Part.get_mem (terminate a))
  unfold scan at hit
  obtain ⟨⟨b,u⟩,_,step⟩ := Option.mem_bind_iff.mp hit
  split at step
  · next yes =>
    exact (congrArg (P a) (Option.mem_some_iff.mp step)).mp ((exactly (a,b)).mpr ⟨u,yes⟩)
  · contradiction

end Search

end

end Planar.Relay
