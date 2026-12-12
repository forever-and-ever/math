import Planar.Refrain

/-!
# Reading the isolated pulse

If it comes before the next periodic pulse, the only successful
reading is a split exactly halfway to it. In that case the three
successive gaps are equal.
-/

namespace Planar.Sieve.Test
open Mortality Compiler Tape Flow
variable (t : Test) {i : Phase} {a b f : Nat} {D : Int}

private theorem strike (safe : t.Secure) (rf : f%13=1) (rb : b%13=3)
    (lt : f<a) (gap : b-a=f) (step : D+(1+P^b)=P^f) :
    t.leave ink D (1+P^b) f ⤳ check (a=2*f) (t.fifths f) := by
  let j := a-f
  let x := P^f
  let w := P^j
  let V := 1+P^b+x*D
  let U := x^2-x^3*w
  have pf : 0<f := by omega
  have rj : j%13=1 := by unfold j; omega
  have y : P^b=x^2*w := by
    unfold x w; rw [← pow_mul',← pow_add,show 2*f+j=b by unfold j; omega]
  have lead : P ∣ D- -1 := by
    rw [show D- -1=P^f-P^b by linear_combination step]
    exact dvd_sub (power_hit pf) (power_hit (by omega))
  have den : V-2*U=pivotBase x w := by
    unfold V U pivotBase
    rw [y,show D=x-(1+x^2*w) by rw [← y]; unfold x; linear_combination step]
    ring
  have go := t.pivot safe rf rj
  change t.start .fork 0 ink U (pivotBase x w) ⤳ _ at go
  rw [← den,show (f=j)=(a=2*f) by unfold j; exact propext (by omega)] at go
  refine t.test_split (q := .fork) (by decide) pf rf (train_unit rb) lead
    (V := V) rfl ?_ go (fun h => fifths_big h.2)
  unfold V U
  rw [y,show D=x-(1+x^2*w) by rw [← y]; unfold x; linear_combination step]
  ring

private theorem select (safe : t.Secure) (rf : f%13=1) (rb : b%13=3)
    (lt : f<a) (pos : (i.val+a)%13=2) (place : Orbit i) (early : a<b)
    (step : D+(1+P^b)=P^(b-a)*tone i) :
    t.leave ink D (1+P^b) f ⤳
      check (a=2*(b-a) ∧ f=b-a) (t.fifths (b-a)) := by
  have pf : 0<f := by omega
  have pe : 0<b-a := by omega
  by_cases tie : f=b-a
  · have first : i=0 := Fin.ext (by change i.val=0; unfold Orbit at place; omega)
    rw [first,show tone 0=1 by decide,mul_one,← tie] at step
    rw [← tie,show (a=2*f ∧ f=f)=(a=2*f) by exact propext (by omega)]
    exact t.strike safe rf rb lt tie.symm step
  rw [failed (show ¬(a=2*(b-a) ∧ f=b-a) by omega)]
  have cases : (tone i=1 ∧ ((b-a)%13=1 ∨ (b-a)%13=7 ∨ (b-a)%13=0)) ∨ tone i= -1 := by
    unfold Orbit at place; unfold tone; split <;> omega
  rcases cases with ⟨one,loc⟩|other
  · let W := -P^(a-f)
    have gap : 1=1+P^b+P^f*P^(b-a)*W := by
      unfold W
      rw [mul_neg,← pow_add,← pow_add,show f+(b-a)+(a-f)=b by omega]
      ring
    rw [one] at step
    exact t.missed pe loc pf rf (Ne.symm tie) (train_unit rb) (by simp [Fresh])
      (dvd_neg.mpr (power_hit (by omega))) gap step
  · exact t.negative_bid (d := -1) pf rf pe (train_unit rb) step
      (by rw [other]; simp) (.inl rfl)

theorem isolated (safe : t.Secure) (pa : 0<a) (rb : b%13=3) (pos : (i.val+a)%13=2)
    (place : Orbit i) (lt : a<b) :
    t.start .guess i ink (echo i a b) (1+P^b) ⤳
      check (a=2*(b-a)) (t.fifths (b-a)) := by
  let D := -(1+P^b)+P^(b-a)*tone i
  have lead : P ∣ D- -1 := by simp (disch := omega) [D,mod_zero,zero_pow]
  have step : D+(1+P^b)=P^(b-a)*tone i := by unfold D; ring
  refine t.intercept (D := D) (by decide) pa (train_unit rb)
    (by unfold D echo; rw [factor lt.le]; ring)
    (advance_phase (by change (i.val+_)%13=1; omega)) lead step ?_ ⟨?_,?_⟩
  · exact t.unpaired rb (by omega) place (by change (2+_)%13=_; omega)
  · intro f _ short rf n hit
    obtain ⟨eq,win⟩ := (t.select safe rf rb short pos place lt step).1 n hit
    exact ⟨eq.1,win⟩
  · rintro ⟨choice,win⟩
    have high := fifths_big win
    have path := t.select (f := b-a) safe (by omega) rb (by omega) pos place lt step
    exact ⟨b-a,by omega,by omega,by omega,path.2 ⟨⟨choice,rfl⟩,win⟩⟩

end Planar.Sieve.Test
