import Planar.Return

/-!
# The two division traces

Write x=Z^b. Every pulse gives the new numerator u. At a reflection
we give the new denominator w as well. The checks are polynomial
identities in x and congruences on the gaps.
-/

namespace Planar.Shuttle.Scale
open Sieve Calendar

/-- Operations used by both readers. The minimum legal gap and the base
are independent of the two polynomial identities. -/
structure Performance {α : Type} [CommRing α] (q : α) (limit : Nat)
    (dot : α → α → Prop) (lane : Band → α → α → Prop) : Prop where
  once : ∀ {x y}, dot x y → lane .reflection x y
  fire : ∀ {j d x y u w} (k : Nat), limit<k → (k:Int)%2=0 →
    burstExit ((k:Int)%41) d=some j → (d=1 ∨ d= -1) →
    x=q^k* -(d*w+u) → w=y-x → lane j u w → dot x y
  pass : ∀ {s j d x y u} (k : Nat), limit<k → plain s ((k:Int)%82) d=some j →
    (d=1 ∨ d= -1) → x=q^k*(d*y+u) → lane j u y → lane s x y
  delay : ∀ {s x y u} (k : Nat), (limit<k ∧ waitFor s=some ((k:Int)%82)) →
    x=q^k*u → dot u y → lane s x y

section
variable {α : Type} [CommRing α] {q : α} {dot : α → α → Prop}
  {lane : Band → α → α → Prop} {limit b : Nat}

theorem Performance.two (score : Performance q limit dot lane)
    (high : limit<b) (color : (b:Int)%82=4)
    (endAt : lane .pay (q^(b*2)) (1+q^(b*2))) :
    dot (q^(b*2)*sign false) (1+q^(b*2+b)) := by
  let x := q^b
  have phase : ((b*2:Nat):Int)%82=8 := by omega
  have one : (b:Int)%41=4 := by omega
  have two : ((b*2:Nat):Int)%41=8 := by omega
  rw [pow_add,pow_mul,show sign false=1 by rfl,Int.cast_one,mul_one]
  rw [pow_mul] at endAt
  refine score.fire (b*2) (j := .twice) (u := -x^2+x^3) (w := 1-x^2+x^3)
    (by omega) (by omega) (by rw [two]; rfl) (.inr rfl) (by rw [pow_mul]; unfold x; ring)
    (by unfold x; ring) ?_
  refine score.pass (b*2) (j := .reflection) (u := x-x^2+x^3)
    (by omega) (by rw [phase]; rfl) (.inr rfl) (by rw [pow_mul]; unfold x; ring) (score.once ?_)
  refine score.fire b (j := .reflection) (u := -x^2) (w := 1-x)
    high (by omega) (by rw [one]; rfl) (.inr rfl) (by unfold x; ring) (by ring) (score.once ?_)
  refine score.fire (b*2) (j := .pair) (u := x-x^2) (w := 1-x+x^2)
    (by omega) (by omega) (by rw [two]; rfl) (.inl rfl) (by rw [pow_mul]; unfold x; ring)
    (by ring) ?_
  refine score.pass b (j := .waitFour) (u := -x^2)
    high (by rw [color]; rfl) (.inl rfl) (by unfold x; ring) ?_
  refine score.delay b ⟨high,by rw [color]; rfl⟩ (u := -x) (by unfold x; ring) ?_
  refine score.fire b (j := .due) (u := -x^2) (w := 1+x^2)
    high (by omega) (by rw [one]; rfl) (.inl rfl) (by unfold x; ring) (by ring) ?_
  exact score.pass (b*2) (by omega) (by rw [phase]; rfl) (.inr rfl)
    (by rw [pow_mul]; unfold x; ring) endAt

theorem Performance.three (score : Performance q limit dot lane)
    (high : limit<b) (color : (b:Int)%82=44)
    (endAt : lane .pay (q^(b*3)) (1+q^(b*3))) :
    dot (q^(b*3)*sign true) (1+q^(b*3+b)) := by
  let x := q^b
  have double : ((b*2:Nat):Int)%82=6 := by omega
  have triple : ((b*3:Nat):Int)%82=50 := by omega
  have quad : ((b*4:Nat):Int)%82=12 := by omega
  have one : (b:Int)%41=3 := by omega
  have two : ((b*2:Nat):Int)%41=6 := by omega
  have three : ((b*3:Nat):Int)%41=9 := by omega
  rw [pow_add,pow_mul,show sign true= -1 by rfl]
  rw [pow_mul] at endAt
  refine score.fire (b*3) (j := .waitSix) (u := -x^3-x^4) (w := 1+x^3+x^4)
    (by omega) (by omega) (by rw [three]; rfl) (.inl rfl) (by rw [pow_mul]; unfold x; ring)
    (by unfold x; ring) ?_
  refine score.delay (b*2) ⟨by omega,by rw [double]; rfl⟩ (u := -x-x^2)
    (by rw [pow_mul]; unfold x; ring) ?_
  refine score.fire b (j := .notch) (u := -x^2-x^3-x^4) (w := 1+x+x^2+x^3+x^4)
    high (by omega) (by rw [one]; rfl) (.inl rfl) (by unfold x; ring) (by ring) ?_
  refine score.pass (b*2) (j := .waitThree) (u := x^3+x^4)
    (by omega) (by rw [double]; rfl) (.inr rfl) (by rw [pow_mul]; unfold x; ring) ?_
  refine score.delay b ⟨high,by rw [color]; rfl⟩ (u := x^2+x^3) (by unfold x; ring) ?_
  refine score.fire (b*2) (j := .long) (u := x^4) (w := 1+x+x^4)
    (by omega) (by omega) (by rw [two]; rfl) (.inr rfl) (by rw [pow_mul]; unfold x; ring)
    (by ring) ?_
  refine score.pass (b*4) (j := .short) (u := -x-x^4)
    (by omega) (by rw [quad]; rfl) (.inl rfl) (by rw [pow_mul]; unfold x; ring) ?_
  refine score.pass b (j := .reflection) (u := x-x^3+x^4)
    high (by rw [color]; rfl) (.inr rfl) (by unfold x; ring) (score.once ?_)
  refine score.fire b (j := .tail) (u := x^2) (w := 1+x^3)
    high (by omega) (by rw [one]; rfl) (.inr rfl) (by unfold x; ring) (by ring) ?_
  refine score.pass (b*2) (j := .last) (u := -x^3)
    (by omega) (by rw [double]; rfl) (.inl rfl) (by rw [pow_mul]; unfold x; ring) ?_
  exact score.pass (b*3) (by omega) (by rw [triple]; rfl) (.inr rfl)
    (by rw [pow_mul]; unfold x; ring) endAt

end

noncomputable section
variable {g : Scale} {z b : Nat}

private theorem planar (g : Scale) (z : Nat) :
    Performance g.radix (4*beat) (g.AfterReflection z) (fun s => g.Path z (.cycle s)) where
  once := Path.once
  fire := by
    intro j d x y u w k high even rule ok head den tail
    subst w
    exact AfterReflection.read k high (.inl ⟨even,j,rule,rfl⟩) ok head (by rw [neg_neg]) tail
  pass := by
    intro s j d x y u k high rule ok head tail
    exact Path.read k ⟨high,.inl ⟨j,rule,rfl⟩⟩ ok head tail
  delay := fun k wait eq tail => Path.delayed k wait eq tail

theorem AfterReflection.two (high : 4*beat<b) (color : (b:Int)%82=4)
    (endAt : g.Path z (.cycle .pay) (g.radix^(b*2)) (g.echo (b*2))) :
    g.AfterReflection z (g.radix^(b*2)*sign false) (g.echo (b*2+b)) :=
  (planar g z).two high color endAt

theorem AfterReflection.three (high : 4*beat<b) (color : (b:Int)%82=44)
    (endAt : g.Path z (.cycle .pay) (g.radix^(b*3)) (g.echo (b*3))) :
    g.AfterReflection z (g.radix^(b*3)*sign true) (g.echo (b*3+b)) :=
  (planar g z).three high color endAt

end
end Planar.Shuttle.Scale
