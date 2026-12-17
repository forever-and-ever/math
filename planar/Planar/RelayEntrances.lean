import Planar.RelayGateTest

/-!
# Evidence for the opening and the launch
-/

namespace Planar.Relay
open Primrec LeanWang.Kari.SignedPrimrec
open MatrixMortality ReturnHinge
open Sieve Calendar Shuttle Shuttle.Scale

noncomputable section
open Classical

namespace Search

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

theorem Attested.onList {l : α → List β} {R : α × β → Prop} (h : Attested R)
    (p : Primrec l) : Attested fun x => ∀ y ∈ l x, R (x,y) :=
  Attested.each (R := fun x y => R (x,y)) p h

theorem Attested.among {l : α → List β} {R : α × β → Prop} (h : Attested R)
    (p : Primrec l) : Attested fun x => ∃ y ∈ l x, R (x,y) :=
  Attested.any (R := fun x y => R (x,y)) p h

theorem unpack_injective : Function.Injective unpack := by
  rintro ⟨s,n,i,x⟩ ⟨t,k,j,y⟩ eq
  simp only [unpack,Docket.mk.injEq,Subtype.val_inj] at eq
  exact Prod.ext eq.1 (Prod.ext eq.2.1 (Prod.ext eq.2.2.1 eq.2.2.2))

theorem encode_root (m : Rig) : unpack (home,0,0,[Beam.source m]) = root m := rfl

namespace Model

variable {m : α → Rig} (h : Model m)
include h

theorem root_mem {l : α → List Row} (book : Primrec l) :
    Attested fun x => root (m x) ∈ (l x).map unpack := by
  have initial : Primrec (fun x => ((home,0,0,[Beam.source (m x)]) : Row)) :=
    (const home).pair ((const 0).pair ((const 0).pair (singleton h.source)))
  refine (Attested.check (member initial book)).iff ?_
  intro x
  rw [← encode_root]
  exact (List.mem_map_of_injective unpack_injective).symm

theorem input {y : α → ℚ} (p : Primrec y) :
    Primrec fun x => ReturnHinge.input (m x).dial (y x) :=
  minus.comp h.base (times.comp h.gain p)

theorem entry (g : Scale) :
    Attested fun x => Panel (m x) (fun _ => False)
      (fun z => z = Beam.fixed (-(m x).Z^(seed g))) true
      (Beam.fixed (ReturnHinge.input (m x).dial (1+(m x).dial.edge))) := by
  have start := constant.comp (h.input (plus.comp (const 1) h.edge))
  have done := constant.comp (negate.comp (raise.comp h.Z (const (seed g))))
  exact h.panel (leave := fun _ _ => False)
    (gate := fun x z => z = Beam.fixed (-(m x).Z^(seed g)))
    (.check (literal False)) (.check (Primrec.eq.comp snd (done.comp fst))) start

end Model

end Search

end

end Planar.Relay
