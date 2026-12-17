import Planar.RelayLocalTest

/-!
# Effective observables of an arbitrary family of readers
-/

namespace Planar.Relay
open Primrec LeanWang.Kari.SignedPrimrec
open MatrixMortality ReturnHinge

noncomputable section
open Classical

namespace Search

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

/-- The proof fields of a rig and its auxiliary rings have no
encoding. Only these functions enter the proof checker. -/
structure Model (m : α → Rig) : Prop where
  q : Primrec fun a => (m a).q
  frame : Primrec fun a => (m a).plate.frame
  radius : Primrec fun a => (m a).radius
  mask : Primrec fun a => (m a).dial.mask
  base : Primrec fun a => (m a).dial.base
  gain : Primrec fun a => (m a).dial.gain
  edge : Primrec fun a => (m a).dial.edge
  ring : PrimrecRel fun a x => x ∈ (m a).place.ring

namespace Model

variable {m : α → Rig} (h : Model m)
include h

theorem comp {f : β → α} (e : Primrec f) : Model fun b => m (f b) :=
  ⟨h.q.comp e,h.frame.comp e,h.radius.comp e,h.mask.comp e,h.base.comp e,
    h.gain.comp e,h.edge.comp e,h.ring.comp (e.comp fst) snd⟩

theorem r : Primrec fun a => (m a).r := raise.comp h.q (const 7)

theorem Z : Primrec fun a => (m a).Z :=
  (raise.comp h.r (nat_mul.comp (const 2) h.frame)).of_eq fun a => (m a).tick.period.symm

theorem ink : Primrec fun a => (m a).ink := by
  let l := List.replicate 20 (1:ℤ) ++ [0]
  have price := packing h.q (const l) (const 0)
  refine (divide.comp (minus.comp h.mask price) (raise.comp h.r (const l.length))).of_eq
    fun a => ?_
  obtain ⟨_,_,_,_,_,_,brush,_⟩ := (m a).account
  have eq : (m a).dial.mask = pack (m a).q l (m a).ink := brush.mask
  rw [eq,Tile.extend,add_sub_cancel_left]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ (m a).r_ne)

theorem delta : Primrec fun a => (m a).dial.device.delta :=
  minus.comp h.edge (divide.comp (const 1) h.edge)

theorem meter {x B : α → ℚ} (b : Primrec B) (e : Primrec x) :
    PrimrecPred fun a => Meter (m a).place (B a) (x a) :=
  ((h.ring.comp Primrec.id e).and (order.comp (absolute.comp e) b)).of_eq
    fun _ => ⟨fun z => ⟨z.1,z.2⟩,fun z => ⟨z.mem,z.size⟩⟩

end Model

end Search

end

end Planar.Relay
