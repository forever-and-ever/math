import Planar.RelayTree

/-!
# Effective checks for the spacer, pair and choice rules
-/

namespace Planar.Relay
open Primrec LeanWang.Kari.SignedPrimrec
open MatrixMortality ReturnHinge Beam

noncomputable section
open Classical

namespace Search

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

/-- A searchable predicate of an extra affine point. -/
def Tests (P : α → Beam → Prop) := Attested fun z : α × Beam => P z.1 z.2

theorem Tests.atPoint {P : α → Beam → Prop} {f : β → α} {x : β → Beam}
    (h : Tests P) (a : Primrec f) (b : Primrec x) :
    Attested fun z => P (f z) (x z) :=
  Attested.comp h (a.pair b)

namespace Model

variable {m : α → Rig} {tail : α → Beam → Prop} {x : α → Beam}
  (h : Model m) (t : Tests tail) (p : Primrec x)
include h t p

theorem gap_rule : Attested fun u =>
    ∃ y k, x u = prepend (m u) (List.replicate (k+1) 1) y ∧
      EdgeBack (m u) y ∧ tail u y := by
  have a : Primrec (fun z : α × Beam × ℕ => z.1) := fst
  have y := fst.comp (snd (α := α) (β := Beam × ℕ))
  have ds := replicate (u := (1:ℤ)) (nat_add.comp (snd.comp (snd (α := α) (β := Beam × ℕ))) (const 1))
  have via := h.comp a
  have eq := Primrec.eq.comp (p.comp a) (via.prepending ds y)
  exact (((Attested.check eq).and ((via.edge_back y).and (t.atPoint a y))).project).iff
    fun _ => by simp only [Prod.exists]

theorem pair_rule : Attested fun u =>
    ∃ y d b, x u = prepend (m u) [0,d,b,1] y ∧ Binary [d,b] ∧
      SafeBack (m u) y ∧ tail u y := by
  have a : Primrec (fun z : α × Beam × ℤ × ℤ => z.1) := fst
  have y : Primrec (fun z : α × Beam × ℤ × ℤ => z.2.1) := fst.comp snd
  have d : Primrec (fun z : α × Beam × ℤ × ℤ => z.2.2.1) := fst.comp (snd.comp snd)
  have b : Primrec (fun z : α × Beam × ℤ × ℤ => z.2.2.2) := snd.comp (snd.comp snd)
  have via := h.comp a
  have ds := list_cons.comp (const 0) (list_cons.comp d (list_cons.comp b (const [1])))
  have eq := Primrec.eq.comp (p.comp a) (via.prepending ds y)
  have fit := (Attested.check (pair_price d b)).and ((via.safe y).and (t.atPoint a y))
  exact ((Attested.check eq).and fit).project.iff fun _ => by simp only [Prod.exists]

theorem choice_rule : Attested fun u =>
    ∃ y, x u = prepend (m u) socket y ∧ SafeBack (m u) y ∧
      tail u y ∧ tail u (y.add (m u).ink) := by
  have via := h.comp (fst (β := Beam))
  have eq := Primrec.eq.comp (p.comp fst) (via.prepending (const socket) snd)
  have toggle := (t.atPoint fst snd).and (t.atPoint fst (adjust.comp snd via.ink))
  exact ((Attested.check eq).and ((via.safe snd).and toggle)).project

end Model

end Search

end

end Planar.Relay
