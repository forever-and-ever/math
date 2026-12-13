import Planar.Route

/-!
# The two intended traces

Here x is one block power Z^b. Each line of a trace gives the
distance to the next pulse (or split), then the new numerator and
denominator. The residual at the paid exit is exactly x² or x³.
-/

namespace Planar.Shuttle.Scale
open Sieve.Calendar
noncomputable section
variable {g : Scale} {z b : Nat}

theorem Route.two (high : 4<b) (phase : b%7=1)
    (endAt : g.Route z .pay (g.radix^(b*2)) 1) :
    g.Route z .split (g.radix^(b*2)) (1+g.radix^(b*3)-g.radix^(b*2)) := by
  let x := g.radix^b
  have one : (b:Int)%7=1 := by omega
  have two : ((b*2:Nat):Int)%7=2 := by omega
  rw [pow_mul] at endAt
  rw [pow_mul,pow_mul]
  refine read (b*2) (j := .either) (u := x^2-x^3) (w := 1-x^2+x^3)
    (by omega) (.inl rfl) (by rw [two]; rfl) (by rw [pow_mul]; unfold x; ring)
    (by rw [if_neg (by decide : Band.either.shear≠true)]; unfold x; ring) ?_
  refine read (b*2) (j := .one) (u := -x+x^2-x^3) (w := 1-x^2+x^3)
    (by omega) (.inl rfl) (by rw [two]; rfl) (by rw [pow_mul]; unfold x; ring) rfl ?_
  refine read b (j := .split) (u := x-2*x^2+x^3) (w := 1-x+x^2)
    high (.inr rfl) (by rw [one]; rfl) (by unfold x; ring)
    (by rw [if_pos (by decide : Band.split.shear=true)]; ring) ?_
  refine read b (j := .split) (u := -x) (w := 1+x^2)
    high (.inl rfl) (by rw [one]; rfl) (by unfold x; ring)
    (by rw [if_pos (by decide : Band.split.shear=true)]; ring) ?_
  exact read b high (.inr rfl) (by rw [one]; rfl) (by unfold x; ring)
    (by rw [if_pos (by decide : Band.pay.shear=true)]; unfold x; ring) endAt

theorem Route.three (high : 4<b) (phase : b%7=3)
    (endAt : g.Route z .pay (g.radix^(b*3)) 1) :
    g.Route z .split (g.radix^(b*3)) (1+g.radix^(b*4)-g.radix^(b*3)) := by
  let x := g.radix^b
  have three : (b:Int)%7=3 := by omega
  have six : ((b*2:Nat):Int)%7=6 := by omega
  have two : ((b*3:Nat):Int)%7=2 := by omega
  rw [pow_mul] at endAt
  rw [pow_mul,pow_mul]
  refine read (b*3) (j := .either) (u := x^3-x^4) (w := 1-x^3+x^4)
    (by omega) (.inl rfl) (by rw [two]; rfl) (by rw [pow_mul]; unfold x; ring)
    (by rw [if_neg (by decide : Band.either.shear≠true)]; unfold x; ring) ?_
  refine defer b high phase (u := x^2-x^3) (w := 1-x^2+x^4) rfl (by unfold x; ring) (by ring) ?_
  refine read (b*2) (j := .three) (u := -x+x^2-x^4) (w := 1-x^2+x^4)
    (by omega) (.inl rfl) (by rw [six]; rfl) (by rw [pow_mul]; unfold x; ring) rfl ?_
  refine read b (j := .split) (u := x-x^2-x^3+x^4) (w := 1-x+x^3)
    high (.inr rfl) (by rw [three]; rfl) (by unfold x; ring)
    (by rw [if_pos (by decide : Band.split.shear=true)]; ring) ?_
  refine read b (j := .later) (u := -(x^2)) (w := 1-x+x^3)
    high (.inl rfl) (by rw [three]; rfl) (by unfold x; ring) rfl ?_
  refine defer b high phase (u := -x) (w := 1+x^3) rfl (by unfold x; ring) (by ring) ?_
  exact read b high (.inr rfl) (by rw [three]; rfl) (by unfold x; ring)
    (by rw [if_pos (by decide : Band.pay.shear=true)]; unfold x; ring) endAt

end
end Planar.Shuttle.Scale
