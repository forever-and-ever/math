import Planar.RelayCalculus

/-!
# Searchable properties via finite, primitive-recursively checked evidence
-/

namespace Planar.Relay
open Primrec LeanWang.Kari.SignedPrimrec

noncomputable section
open Classical

namespace Search

/-- An arbitrary witness type with a primitive-recursive verifier.
There is no recursive upper bound required of the witnesses. -/
def Attested {α : Type} [Primcodable α] (P : α → Prop) :=
  ∃ (β : Type) (_ : Primcodable β) (R : α → β → Prop),
    PrimrecRel R ∧ ∀ x, P x ↔ ∃ y, R x y

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
variable {P Q : α → Prop}

namespace Attested

theorem check (h : PrimrecPred P) : Attested P :=
  ⟨ℕ,inferInstance,fun x _ => P x,h.comp fst,fun _ => ⟨fun p => ⟨0,p⟩,fun p => p.choose_spec⟩⟩

theorem comp {f : β → α} (h : Attested P) (p : Primrec f) :
    Attested fun x => P (f x) := by
  obtain ⟨δ,i,R,test,exactly⟩ := h
  exact ⟨δ,i,fun x => R (f x),test.comp (p.comp fst) snd,fun x => exactly _⟩

theorem iff (h : Attested P) (line : ∀ x, P x ↔ Q x) : Attested Q :=
  funext (fun x => propext (line x)) ▸ h

theorem and (h : Attested P) (k : Attested Q) : Attested fun x => P x ∧ Q x := by
  obtain ⟨δ,i,R,a,ar⟩ := h
  obtain ⟨ε,j,S,b,br⟩ := k
  refine ⟨δ × ε,inferInstance,fun x y => R x y.1 ∧ S x y.2,
    (a.comp fst (fst.comp snd)).and (b.comp fst (snd.comp snd)),?_⟩
  intro x
  simp only [ar,br]
  exact ⟨fun ⟨⟨y,u⟩,⟨z,v⟩⟩ => ⟨(y,z),u,v⟩,fun ⟨y,u,v⟩ => ⟨⟨_,u⟩,⟨_,v⟩⟩⟩

theorem or (h : Attested P) (k : Attested Q) : Attested fun x => P x ∨ Q x := by
  obtain ⟨δ,i,R,a,ar⟩ := h
  obtain ⟨ε,j,S,b,br⟩ := k
  let T := fun x => Sum.elim (R x) (S x)
  have raw : PrimrecRel T := by
    have tag := Primrec.sumCasesOn (snd (α := α) (β := δ ⊕ ε))
      (a.decide.comp (fst.comp fst) snd).to₂ (b.decide.comp (fst.comp fst) snd).to₂
    refine Primrec.primrecPred (tag.of_eq ?_)
    rintro ⟨x,y|z⟩ <;> rfl
  refine ⟨δ ⊕ ε,inferInstance,T,raw,?_⟩
  intro x
  simp only [ar,br]
  constructor
  · rintro (⟨y,u⟩|⟨z,v⟩)
    · exact ⟨.inl y,u⟩
    · exact ⟨.inr z,v⟩
  · rintro ⟨y|z,t⟩
    · exact .inl ⟨y,t⟩
    · exact .inr ⟨z,t⟩

theorem whenTrue (h : PrimrecPred P) (k : Attested Q) :
    Attested fun x => P x → Q x :=
  ((check h.not).or k).iff fun _ => or_iff_not_imp_left.trans (by simp)

theorem some {R : α → β → Prop} (h : Attested (fun p : α × β => R p.1 p.2)) :
    Attested fun x => ∃ y, R x y := by
  obtain ⟨δ,i,T,test,exactly⟩ := h
  refine ⟨β × δ,inferInstance,fun x y => T (x,y.1) y.2,
    test.comp (fst.pair (fst.comp snd)) (snd.comp snd),?_⟩
  intro x
  simp only [Prod.exists]
  exact exists_congr fun y => exactly (x,y)

end Attested

end Search

end

end Planar.Relay
