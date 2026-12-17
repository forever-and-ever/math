import Planar.RelayEvidence

/-!
# Bundling the witnesses of a finite conjunction
-/

namespace Planar.Relay
open Primrec LeanWang.Kari.SignedPrimrec

noncomputable section
open Classical

namespace Search

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

theorem allIn {f : α → List β} {R : α → β → Prop} (l : Primrec f)
    (h : PrimrecPred fun z : α × β => R z.1 z.2) :
    PrimrecPred fun x => ∀ y ∈ f x, R x y :=
  (PrimrecRel.swap (r := R) h).forall_mem_list.comp l Primrec.id

theorem anyIn {f : α → List β} {R : α → β → Prop} (l : Primrec f)
    (h : PrimrecPred fun z : α × β => R z.1 z.2) :
    PrimrecPred fun x => ∃ y ∈ f x, R x y :=
  (PrimrecRel.swap (r := R) h).exists_mem_list.comp l Primrec.id

theorem member {f : α → β} {l : α → List β} (x : Primrec f) (xs : Primrec l) :
    PrimrecPred fun a => f a ∈ l a :=
  ((Primrec.eq (α := β)).exists_mem_list.comp xs x).of_eq (by simp)

omit [Primcodable α] [Primcodable β] in
private theorem bundle {R : α → β → Prop} {l : List α} :
    (∀ x ∈ l, ∃ y, R x y) ↔ ∃ w : List β, ∀ x ∈ l, ∃ y ∈ w, R x y := by
  refine ⟨?_,fun ⟨_,all⟩ x hx => ?_⟩
  · induction l with
    | nil => exact fun _ => ⟨[],by simp⟩
    | cons a l ih =>
      intro all
      obtain ⟨y,hit⟩ := all a List.mem_cons_self
      obtain ⟨w,supply⟩ := ih (fun u h => all u (List.mem_cons_of_mem _ h))
      refine ⟨y::w,?_⟩
      intro u mem
      rcases List.mem_cons.mp mem with rfl|yes
      · exact ⟨y,List.mem_cons_self,hit⟩
      · obtain ⟨b,h,eq⟩ := supply _ yes
        exact ⟨b,List.mem_cons_of_mem _ h,eq⟩
  · obtain ⟨y,_,eq⟩ := all x hx
    exact ⟨y,eq⟩

namespace Attested

variable {f : α → List β} {R : α → β → Prop}

theorem each (l : Primrec f) (h : Attested fun z : α × β => R z.1 z.2) :
    Attested fun x => ∀ y ∈ f x, R x y := by
  obtain ⟨δ,i,T,test,exactly⟩ := h
  refine ⟨List δ,inferInstance,fun a w => ∀ b ∈ f a, ∃ y ∈ w, T (a,b) y,?_,?_⟩
  · exact allIn (l.comp fst) (anyIn (snd.comp fst)
      (test.comp ((fst.comp (fst.comp fst)).pair (snd.comp fst)) snd))
  · intro a
    exact (forall_congr' fun b => forall_congr' fun _ => exactly (a,b)).trans bundle

theorem any (l : Primrec f) (h : Attested fun z : α × β => R z.1 z.2) :
    Attested fun x => ∃ y ∈ f x, R x y :=
  some (R := fun x y => y ∈ f x ∧ R x y) ((check (member snd (l.comp fst))).and h)

end Attested

end Search

end

end Planar.Relay
