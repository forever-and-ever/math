import Planar.Charge

/-! # Realizing the event lanes as projective reachability -/

namespace Planar.Sieve
open Mortality Compiler Tape Calendar

/-- The next block after i positions on either cycle. -/
def cycleAt (q : Bool) (i : Int) : Chart := ⟨q,⟨(i%7).toNat,by omega⟩⟩

/-- Integer signals that a successful matrix word can continue from each band. -/
def Physical (t : Test) (n : Nat) : Band → Int → Int → Prop
  | .row q i fresh => Reserved t n fresh (cycleAt q i)
  | .pay => Paid t n
  | .table phase => fun x y => ∃ (r : Ribbon) (i : Nat) (a : Int),
      (i : Int)%7=phase ∧ x=Z*a ∧ r.Visiting t n i a y

/-- The certificate refers to rational expressions; the actual
representatives have integral numerator and unit denominator. -/
def active (t : Test) (n : Nat) : Live := fun lane x y =>
  ∃ u b : Int, x=u ∧ y=b ∧ Steady b ∧ Physical t n lane u b

variable {v b : Int} {lane : Band} {t : Test} {n : Nat}

theorem active_cast (a : Steady b) (h : Physical t n lane v b) : active t n lane v b :=
  ⟨v,b,rfl,rfl,a,h⟩

theorem active_drop (h : active t n lane v b) : Physical t n lane v b := by
  obtain ⟨u,y,eq₁,eq₂,_,use⟩ := h
  rwa [Int.cast_injective (α := Rat) eq₁,Int.cast_injective (α := Rat) eq₂]

theorem active_empty (e : active t n lane (v : Rat) 1) : Physical t n lane v 1 := by
  exact active_drop (by simpa using e)

end Planar.Sieve
