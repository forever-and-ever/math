import Planar.RelayTripwire

/-!
# Finite evidence behind each protected region
-/

namespace Planar.Relay
open Primrec LeanWang.Kari.SignedPrimrec
open MatrixMortality ReturnHinge

noncomputable section
open Classical

namespace Search

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

theorem Attested.project {P : α × β → Prop} (e : Attested P) :
    Attested fun a => ∃ b, P (a,b) :=
  some (R := fun x y => P (x,y)) e

namespace Model

variable {m : α → Rig} (h : Model m) {x : α → Beam}
include h

theorem safe (v : Primrec x) :
    Attested fun u => Beam.SafeBack (m u) (x u) := by
  let m' := fun p : α × Cushion => m p.1
  have model' : Model m' := h.comp fst
  have charged {d : α × Cushion → ℤ} (p : Primrec d) :
      PrimrecPred fun z => 0 ≤ d z ∧ (d z).natAbs ≤ (m' z).radius :=
    (nonnegative.comp p).and (check_digit model' p)
  have a := charged (fst.comp (fst.comp snd))
  have b := charged (snd.comp (fst.comp snd))
  have c := charged (fst.comp (fst.comp (snd.comp snd)))
  have d := charged (snd.comp (fst.comp (snd.comp snd)))
  have y : Primrec (fun z : α × Cushion => z.2.2.2) := snd.comp (snd.comp snd)
  have endAt := (model'.paid y).and
    (Primrec.eq.comp (v.comp fst) (model'.prepending (digits.comp snd) y))
  have test := a.and (b.and (c.and (d.and endAt)))
  refine (Attested.check test).project.iff ?_
  intro u
  simp only [Prod.exists,Beam.SafeBack,cushion,and_assoc,m']

theorem edge_back (v : Primrec x) :
    Attested fun u => Beam.EdgeBack (m u) (x u) := by
  have model' := h.comp (fst (β := Cushion))
  have a : Primrec (fun z : α × Cushion => z.2.1.1) := fst.comp (fst.comp snd)
  have b : Primrec (fun z : α × Cushion => z.2.1.2) := snd.comp (fst.comp snd)
  have c : Primrec (fun z : α × Cushion => z.2.2.1.1) := fst.comp (fst.comp (snd.comp snd))
  have d : Primrec (fun z : α × Cushion => z.2.2.1.2) := snd.comp (fst.comp (snd.comp snd))
  have y : Primrec (fun z : α × Cushion => z.2.2.2) := snd.comp (snd.comp snd)
  have chain := (safety a b).and ((safety b c).and (safety c d))
  have endAt := (model'.paid y).and
    (Primrec.eq.comp (v.comp fst) (model'.prepending (digits.comp snd) y))
  have test := (nonnegative.comp a).and ((check_digit model' a).and ((check_digit model' b).and
    ((check_digit model' c).and ((check_digit model' d).and (chain.and endAt)))))
  refine (Attested.check test).project.iff ?_
  intro u
  simp only [Prod.exists,Beam.EdgeBack,cushion,Safe,and_true]

end Model

end Search

end

end Planar.Relay
