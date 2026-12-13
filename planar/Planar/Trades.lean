import Planar.Return

/-!
# The two division traces

Write x=Z^b. Every pulse gives the new numerator u. At a reflection
we give the new denominator w as well. The checks are polynomial
identities in x and congruences on the gaps.
-/

namespace Planar.Shuttle.Scale
open Sieve Calendar
noncomputable section
variable {g : Scale} {z b : Nat} {s j : Band} {x y u w : R} {d : Int}

private theorem AfterReflection.take (k : Nat) (high : 4*beat<k) (even : (k:Int)%2=0)
    (rule : burstExit ((k:Int)%41) d=some j) (ok : d=1 ∨ d= -1)
    (head : x=g.radix^k* -(d*w+u)) (den : w=y-x) (tail : g.Path z (.cycle j) u w) :
    g.AfterReflection z x y := by
  subst w
  exact read k high (.inl ⟨even,j,rule,rfl⟩) ok head (by rw [neg_neg]) tail

private theorem Path.take (k : Nat) (high : 4*beat<k) (rule : plain s ((k:Int)%82) d=some j)
    (ok : d=1 ∨ d= -1) (head : x=g.radix^k*(d*y+u)) (tail : g.Path z (.cycle j) u y) :
    g.Path z (.cycle s) x y :=
  read k ⟨high,.inl ⟨j,rule,rfl⟩⟩ ok head tail

theorem AfterReflection.two (high : 4*beat<b) (color : (b:Int)%82=4)
    (endAt : g.Path z (.cycle .pay) (g.radix^(b*2)) (g.echo (b*2))) :
    g.AfterReflection z (g.radix^(b*2)*sign false) (g.echo (b*2+b)) := by
  let x := g.radix^b
  have phase : ((b*2:Nat):Int)%82=8 := by omega
  have one : (b:Int)%41=4 := by omega
  have two : ((b*2:Nat):Int)%41=8 := by omega
  rw [echo,pow_add,pow_mul,show sign false=1 by rfl,Int.cast_one,mul_one]
  rw [echo,pow_mul] at endAt
  refine take (b*2) (j := .twice) (u := -x^2+x^3) (w := 1-x^2+x^3)
    (by omega) (by omega) (by rw [two]; rfl) (.inr rfl) (by rw [pow_mul]; unfold x; ring)
    (by unfold x; ring) ?_
  refine Path.take (b*2) (j := .reflection) (u := x-x^2+x^3)
    (by omega) (by rw [phase]; rfl) (.inr rfl) (by rw [pow_mul]; unfold x; ring) (Path.once ?_)
  refine take b (j := .reflection) (u := -x^2) (w := 1-x)
    high (by omega) (by rw [one]; rfl) (.inr rfl) (by unfold x; ring) (by ring) (Path.once ?_)
  refine take (b*2) (j := .pair) (u := x-x^2) (w := 1-x+x^2)
    (by omega) (by omega) (by rw [two]; rfl) (.inl rfl) (by rw [pow_mul]; unfold x; ring)
    (by ring) ?_
  refine Path.take b (j := .waitFour) (u := -x^2)
    high (by rw [color]; rfl) (.inl rfl) (by unfold x; ring) ?_
  refine Path.delayed b ⟨high,by rw [color]; rfl⟩ (u := -x) (by unfold x; ring) ?_
  refine take b (j := .due) (u := -x^2) (w := 1+x^2)
    high (by omega) (by rw [one]; rfl) (.inl rfl) (by unfold x; ring) (by ring) ?_
  exact Path.take (b*2) (by omega) (by rw [phase]; rfl) (.inr rfl)
    (by rw [pow_mul]; unfold x; ring) endAt

theorem AfterReflection.three (high : 4*beat<b) (color : (b:Int)%82=44)
    (endAt : g.Path z (.cycle .pay) (g.radix^(b*3)) (g.echo (b*3))) :
    g.AfterReflection z (g.radix^(b*3)*sign true) (g.echo (b*3+b)) := by
  let x := g.radix^b
  have double : ((b*2:Nat):Int)%82=6 := by omega
  have triple : ((b*3:Nat):Int)%82=50 := by omega
  have quad : ((b*4:Nat):Int)%82=12 := by omega
  have one : (b:Int)%41=3 := by omega
  have two : ((b*2:Nat):Int)%41=6 := by omega
  have three : ((b*3:Nat):Int)%41=9 := by omega
  rw [echo,pow_add,pow_mul,show sign true= -1 by rfl]
  rw [echo,pow_mul] at endAt
  refine take (b*3) (j := .waitSix) (u := -x^3-x^4) (w := 1+x^3+x^4)
    (by omega) (by omega) (by rw [three]; rfl) (.inl rfl) (by rw [pow_mul]; unfold x; ring)
    (by unfold x; ring) ?_
  refine Path.delayed (b*2) ⟨by omega,by rw [double]; rfl⟩ (u := -x-x^2)
    (by rw [pow_mul]; unfold x; ring) ?_
  refine take b (j := .notch) (u := -x^2-x^3-x^4) (w := 1+x+x^2+x^3+x^4)
    high (by omega) (by rw [one]; rfl) (.inl rfl) (by unfold x; ring) (by ring) ?_
  refine Path.take (b*2) (j := .waitThree) (u := x^3+x^4)
    (by omega) (by rw [double]; rfl) (.inr rfl) (by rw [pow_mul]; unfold x; ring) ?_
  refine Path.delayed b ⟨high,by rw [color]; rfl⟩ (u := x^2+x^3) (by unfold x; ring) ?_
  refine take (b*2) (j := .long) (u := x^4) (w := 1+x+x^4)
    (by omega) (by omega) (by rw [two]; rfl) (.inr rfl) (by rw [pow_mul]; unfold x; ring)
    (by ring) ?_
  refine Path.take (b*4) (j := .short) (u := -x-x^4)
    (by omega) (by rw [quad]; rfl) (.inl rfl) (by rw [pow_mul]; unfold x; ring) ?_
  refine Path.take b (j := .reflection) (u := x-x^3+x^4)
    high (by rw [color]; rfl) (.inr rfl) (by unfold x; ring) (Path.once ?_)
  refine take b (j := .tail) (u := x^2) (w := 1+x^3)
    high (by omega) (by rw [one]; rfl) (.inr rfl) (by unfold x; ring) (by ring) ?_
  refine Path.take (b*2) (j := .last) (u := -x^3)
    (by omega) (by rw [double]; rfl) (.inl rfl) (by rw [pow_mul]; unfold x; ring) ?_
  exact Path.take (b*3) (by omega) (by rw [triple]; rfl) (.inr rfl)
    (by rw [pow_mul]; unfold x; ring) endAt

end
end Planar.Shuttle.Scale
