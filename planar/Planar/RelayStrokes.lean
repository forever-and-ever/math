import Planar.RelayPatrolTest

/-!
# Checking the exact rational price of a finite word
-/

namespace Planar.Relay
open Primrec LeanWang.Kari.SignedPrimrec
open MatrixMortality ReturnHinge
open Sieve Calendar Shuttle Shuttle.Scale

noncomputable section
open Classical

namespace Search

/-- Finite ordinary words used to pay for a segment. -/
abbrev Strokes := List ReturnHinge.Stroke

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

theorem bit : Primrec ReturnHinge.Stroke.bit := dom_finite _

theorem flag : Primrec ReturnHinge.Stroke.fee := dom_finite _

namespace Model

variable {m : α → Rig} {l : α → Strokes} (h : Model m)
include h

theorem pull {x : α → Beam} (w : Primrec l) (p : Primrec x) :
    Primrec fun a => Fare.pull (m a) (l a) (x a) := by
  have step : Primrec₂ fun a => fun z : ReturnHinge.Stroke × Beam =>
      Beam.mk (z.1.bit + (m a).r*(z.2.bias-z.1.fee*(m a).dial.mask)) ((m a).r*z.2.rate) :=
    point.comp (plus.comp (bit.comp (fst.comp snd))
      (times.comp (h.r.comp fst) (minus.comp (bias.comp (snd.comp snd))
        (times.comp (flag.comp (fst.comp snd)) (h.mask.comp fst)))))
      (times.comp (h.r.comp fst) (rate.comp (snd.comp snd)))
  refine (list_foldr w p step).of_eq fun a => ?_
  induction l a with
  | nil => rfl
  | cons d t ih => rw [List.foldr_cons,ih,Fare.pull]

theorem bits (w : Primrec l) :
    Primrec fun a => ReturnHinge.Stroke.bits (m a).q (l a) := by
  have step : Primrec₂ fun a => fun z : ReturnHinge.Stroke × ℚ =>
      z.1.bit + (m a).r*z.2 :=
    plus.comp (bit.comp (fst.comp snd)) (times.comp (h.r.comp fst) (snd.comp snd))
  refine (list_foldr w (const 1) step).of_eq fun a => ?_
  induction l a with
  | nil => rfl
  | cons d t ih => rw [List.foldr_cons,ih,ReturnHinge.Stroke.bits]

theorem writes (w : Primrec l) :
    Primrec fun a => ReturnHinge.Stroke.writes (m a).q (l a) := by
  have step : Primrec₂ fun a => fun z : ReturnHinge.Stroke × ℚ =>
      (m a).r*(z.1.fee + z.2) :=
    times.comp (h.r.comp fst) (plus.comp (flag.comp (fst.comp snd)) (snd.comp snd))
  refine (list_foldr w h.r step).of_eq fun a => ?_
  induction l a with
  | nil => rfl
  | cons d t ih => rw [List.foldr_cons,ih,ReturnHinge.Stroke.writes]

theorem charge (w : Primrec l) :
    Primrec fun a => ReturnHinge.Stroke.charge (m a).dial (l a)
      (ReturnHinge.input (m a).dial (m a).dial.device.delta) :=
  minus.comp (plus.comp (h.bits w)
    (times.comp (raise.comp h.r (nat_add.comp (list_length.comp w) (const 1))) (h.input h.delta)))
      (times.comp (h.writes w) h.mask)

end Model

end Search

end

end Planar.Relay
