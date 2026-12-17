import Planar.RelayInspectors

/-!
# Primitive-recursive evidence for every local panel
-/

namespace Planar.Relay
open Primrec LeanWang.Kari.SignedPrimrec
open MatrixMortality ReturnHinge

noncomputable section
open Classical

namespace Search

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

variable {leave gate : α → Beam → Prop}

theorem Tests.comp {f : β → α} (h : Tests leave) (p : Primrec f) :
    Tests fun u => leave (f u) :=
  h.atPoint (p.comp fst) snd

theorem Tests.prior {l : α → ProofList} {n : α → ℕ}
    (h : Tests leave) (book : Primrec l) (rank : Primrec n) :
    Tests fun a => Prior (leave a) (l a) (n a) := by
  have above := nat_lt.comp (fst.comp (snd (α := α × Beam) (β := ℕ × Beam)))
    (rank.comp (fst.comp fst))
  have eq : PrimrecPred (fun z : (α × Beam) × ℕ × Beam => z.2.2 = z.1.2) :=
    Primrec.eq.comp (snd.comp snd) (snd.comp fst)
  exact (h.atPoint fst snd).or (Attested.check (anyIn (book.comp fst) (above.and eq)))

namespace Model

variable {m : α → Rig} (h : Model m) (lt : Tests leave) (gt : Tests gate)
include h lt gt

theorem closed {l : α → ProofList} (book : Primrec l) :
    Attested fun a => Closed (m a) (leave a) (gate a) (l a) := by
  have next := (lt.comp (fst (β := ℕ × Beam))).prior (book.comp fst) (fst.comp snd)
  exact Attested.each book ((h.comp fst).clue next (gt.comp fst) (snd.comp snd))

theorem panel {x : α → Beam} (p : Primrec x) :
    Attested fun a => Panel (m a) (leave a) (gate a) true (x a) := by
  have proof := (h.comp (fst (β := ProofList))).closed (lt.comp fst) (gt.comp fst) snd
  have eq : PrimrecPred (fun z : (α × ProofList) × ℕ × Beam => z.2.2 = x z.1.1) :=
    Primrec.eq.comp (snd.comp snd) (p.comp (fst.comp fst))
  have root := Attested.check (anyIn (R := fun a (e : ℕ × Beam) => e.2 = x a.1)
    (snd (α := α) (β := ProofList)) eq)
  refine (proof.and root).project.iff ?_
  intro a
  simp only [panel_iff,Derived,Bool.true_eq_false,false_and,false_or]

end Model

end Search

end

end Planar.Relay
