import Planar.RelayTestimony

/-!
# Effective checks for a signed field and the last marker
-/

namespace Planar.Relay
open Primrec LeanWang.Kari.SignedPrimrec
open MatrixMortality ReturnHinge Beam

noncomputable section
open Classical

namespace Search

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

namespace Model

variable {m : α → Rig} {tail gate : α → Beam → Prop} {x : α → Beam} (h : Model m)
include h

theorem single_rule (t : Tests tail) (p : Primrec x)
    {pattern : ℤ → List ℤ} {shift : ℤ → ℤ} {post : α → Beam → Beam}
    (bits : Primrec pattern) (digit : Primrec shift) (charge : Primrec₂ post) :
    Attested fun u => ∃ y d, x u = prepend (m u) (pattern d) y ∧ d.natAbs ≤ (m u).radius ∧
      SafeBack (m u) y ∧ (shift d = 0 ∨ shift d = 1 → tail u (post u y)) := by
  have a : Primrec (fun z : α × Beam × ℤ => z.1) := fst
  have y : Primrec (fun z : α × Beam × ℤ => z.2.1) := fst.comp snd
  have d : Primrec (fun z : α × Beam × ℤ => z.2.2) := snd.comp snd
  have via := h.comp a
  have body := Attested.whenTrue (bit_price (digit.comp d)) (t.atPoint a (charge.comp a y))
  have safe := (Attested.check (check_digit via d)).and ((via.safe y).and body)
  have eq := Primrec.eq.comp (p.comp a) (via.prepending (bits.comp d) y)
  exact ((Attested.check eq).and safe).project.iff fun _ => by simp only [Prod.exists]

theorem end_rule (g : Tests gate) (p : Primrec x) :
    Attested fun u =>
    ∃ y z d, x u = prepend (m u) (1::hollow d) y ∧ d.natAbs ≤ (m u).radius ∧
      SafeBack (m u) y ∧ (prepend (m u) (hollow d) y).add (m u).dial.mask =
        Beam.sink (m u) z ∧ gate u z := by
  have a : Primrec (fun z : α × Beam × Beam × ℤ => z.1) := fst
  have y : Primrec (fun z : α × Beam × Beam × ℤ => z.2.1) := fst.comp snd
  have z : Primrec (fun z : α × Beam × Beam × ℤ => z.2.2.1) := fst.comp (snd.comp snd)
  have d : Primrec (fun z : α × Beam × Beam × ℤ => z.2.2.2) := snd.comp (snd.comp snd)
  have via := h.comp a
  have ds := hollow_price d
  have eq := Primrec.eq.comp (p.comp a) (via.prepending (list_cons.comp (const 1) ds) y)
  have price := adjust.comp (via.prepending ds y) via.mask
  have endAt := (Attested.check (Primrec.eq.comp price (via.sink z))).and (g.atPoint a z)
  have safe := (Attested.check (check_digit via d)).and ((via.safe y).and endAt)
  exact ((Attested.check eq).and safe).project.iff fun _ => by simp only [Prod.exists]

theorem clue (t : Tests tail) (g : Tests gate) (p : Primrec x) :
    Attested fun u => Clue (m u) (tail u) (gate u) (x u) := by
  have field := h.single_rule t p (list_cons.comp (const 0)
    (list_cons.comp Primrec.id (const [1]))) Primrec.id Primrec₂.right
  have head := h.single_rule t p (filled_price Primrec.id) Primrec.id Primrec₂.right
  have start := h.single_rule t p (list_cons.comp (const 0) (hollow_price Primrec.id))
    (intAdd.comp Primrec.id (const 1)) (adjust.comp snd (h.ink.comp fst)).to₂
  exact (h.gap_rule t p).or (field.or ((h.pair_rule t p).or
    ((h.choice_rule t p).or (head.or (start.or (h.end_rule g p))))))

end Model

end Search

end

end Planar.Relay
