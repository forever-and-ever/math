import Planar.RelayAffines

/-!
# Checking bounded digits and their adjacency
-/

namespace Planar.Relay
open Primrec LeanWang.Kari.SignedPrimrec
open MatrixMortality ReturnHinge

noncomputable section
open Classical

namespace Search

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

theorem implies {P Q : α → Prop} (a : PrimrecPred P) (b : PrimrecPred Q) :
    PrimrecPred fun x => P x → Q x :=
  (a.not.or b).of_eq fun _ => (imp_iff_not_or).symm

theorem safety {x y : α → ℤ} (a : Primrec x) (b : Primrec y) :
    PrimrecPred fun u => x u < 0 → -1 ≤ y u := by
  have hi := nonnegative.comp (intAdd.comp b (const 1))
  refine (implies (nonnegative.comp a).not hi).of_eq fun u => ?_
  omega

theorem singleton {x : α → β} (v : Primrec x) : Primrec fun u => [x u] :=
  list_cons.comp v (const [])

theorem filled_price {x : α → ℤ} (v : Primrec x) : Primrec fun u => filled (x u) :=
  list_cons.comp v (const _)

theorem hollow_price {x : α → ℤ} (v : Primrec x) : Primrec fun u => hollow (x u) :=
  list_cons.comp v (const _)

theorem bit_price {x : α → ℤ} (v : Primrec x) :
    PrimrecPred fun u => x u = 0 ∨ x u = 1 :=
  (Primrec.eq.comp v (const 0)).or (Primrec.eq.comp v (const 1))

theorem pair_price {x y : α → ℤ} (v : Primrec x) (w : Primrec y) :
    PrimrecPred fun u => Binary [x u,y u] :=
  ((bit_price v).and (bit_price w)).of_eq fun _ => by simp [Binary]

theorem check_digit {m : α → Rig} (h : Model m) {x : α → ℤ} (v : Primrec x) :
    PrimrecPred fun u => (x u).natAbs ≤ (m u).radius :=
  nat_le.comp (magnitude.comp v) h.radius

/-- Four exposed digits and the point immediately beyond. -/
abbrev Cushion := (ℤ × ℤ) × (ℤ × ℤ) × Beam

/-- Coefficients to be prepended to the paid point. -/
def cushion (y : Cushion) := [y.1.1,y.1.2,y.2.1.1,y.2.1.2]

theorem digits : Primrec cushion :=
  list_cons.comp (fst.comp fst) (list_cons.comp (snd.comp fst)
    (list_cons.comp (fst.comp (fst.comp snd)) (singleton (snd.comp (fst.comp snd)))))

end Search

end

end Planar.Relay
