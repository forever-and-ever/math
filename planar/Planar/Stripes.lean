import Planar.Fifths
import Planar.Spells

/-!
# Alternating blanks

The two-fifths projection runs on 1010… . Only at an even position
can its first marker add one without producing the forbidden digit two.
-/

namespace Planar.Sieve
open Mortality Compiler Tape Flow

variable {s A B D d z q r : Int}

/-- A unit-denominator change of coordinates carries a digit to its
specified residue. The shear does not affect the residue. -/
theorem portDigit {v : Vec2} {u c h : Int} (hc : ¬P ∣ c) (hs : ¬P ∣ s)
    (seen : Sees v u) (eq : P ∣ s*u-c*(z-q)) :
    Sees ((Pipe.port c q s h hc hs).act v) z := by
  obtain ⟨a,b,unit,stamp,line⟩ := seen
  refine Sees.same ?_ ((Pipe.port c q s h hc hs).congruent line)
  rw [Pipe.port,Pipe.change_act]
  refine ⟨_,_,?_,?_,.refl _⟩
  · have zero : P ∣ P*h*a := dvd_mul_of_dvd_left (dvd_mul_right P h) _
    rw [dvd_add_right zero]
    exact fun bad => unit ((codingPrime_isPrime.int_dvd_mul bad).resolve_left hc)
  · have x := dvd_mul_of_dvd_right stamp s
    have y := dvd_mul_of_dvd_right eq b
    have w := dvd_mul_right P (h*a*(q-z))
    rw [show (s+P*h*q)*a+q*c*b-z*(P*h*a+c*b) =
      s*(a-u*b)+b*(s*u-c*(z-q))+P*(h*a*(q-z)) by ring]
    exact dvd_add (dvd_add x y) w

/-- Read a digit while changing the offset. -/
theorem crossDigit (unit : ¬P ∣ B) (low : P ∣ A) (eq : q+s*d=z+P*r) :
    Spells (wire q s (P*(d*B+A)) B) [z] (wire r s A B) := by
  refine .cons ?_ ?_ (.nil (.refl _))
  · obtain ⟨u,v,hv,sub,line⟩ := wire_sees (d := d) q s unit
      (A := P*(d*B+A)) rfl (by simpa using low)
    refine ⟨u,v,hv,?_,line⟩
    rw [eq] at sub
    rw [show u-z*v=u-(z+P*r)*v+P*(r*v) by ring]
    exact dvd_add sub (dvd_mul_right _ _)
  · rw [wire,Pipe.cut_act,wire]
    exact scaled (s := P) (by decide) (by linear_combination P*B*eq) rfl

theorem stripeStep (unit : ¬P ∣ B) (s : Int) (low : P ∣ A) :
    Spells (wire stripe s (P*A) B) [ink] (wire gap s A B) := by
  have carry : stripe=ink+P*gap := by decide
  simpa only [mul_zero,zero_mul,zero_add,add_zero] using
    crossDigit (q := stripe) (s := s) (d := 0) (z := ink) (r := gap) unit low (by simpa using carry)

theorem stripes (unit : ¬P ∣ B) (s : Int) (low : P ∣ A) :
    Spells (wire stripe s (P*(P*A)) B) [ink,0] (wire stripe s A B) := by
  have step : Spells (wire gap s (P*A) B) [0] (wire stripe s A B) := by
    simpa only [zero_mul,zero_add] using
      crossDigit (q := gap) (s := s) (d := 0) (z := 0) (r := stripe) unit low (by simp [gap])
  exact (stripeStep unit s (dvd_mul_right _ _)).append step

namespace Test
variable (t : Test) {n : Nat}

/-- Each pair of blanks can be read by the two ordinary deletions.
The following digit closes the last possible overlap. -/
private theorem beats (unit : ¬P ∣ B) (low : P ∣ A)
    (after : Sees (wire stripe s A B) z) (safe : quiet [z] [ink,0] = true) (k : Nat) :
    Sees (wire stripe s (P^(2*k)*A) B) (if k=0 then z else ink) ∧
      t.run (wire stripe s (P^(2*k)*A) B) ⤳ t.run (wire stripe s A B) := by
  induction k with
  | zero => simpa using And.intro after (Flow.refl (t.run (wire stripe s A B)))
  | succ k ih =>
    have pulse := stripes unit s (dvd_mul_of_dvd_right low (P^(2*k)))
    rw [show 2*(k+1)=2*k+1+1 by omega,pow_succ',pow_succ',mul_assoc,mul_assoc]
    have next : quiet [if k=0 then z else ink] [ink,0] = true := by
      split
      · exact safe
      · rfl
    exact ⟨by simpa using pulse.initial.head,(t.onlySpin _ _ next pulse
      (.cons ih.1 (.refl _) (.nil _))).thenDo ih.2⟩

theorem oddMiss (unit : ¬P ∣ B) (stamp : P ∣ D-d*B) (miss : Only (stripe+s*d) [])
    (guard : quiet [stripe+s*d] [ink,0] = true) (odd : n%2=1) :
    t.run (wire stripe s (P^n*D) B) ⤳ dead := by
  have mark := wire_sees (d := d) stripe s unit (A := P*D) rfl stamp
  rw [show n=2*(n/2)+1 by omega,pow_succ,mul_assoc]
  exact (t.beats unit (dvd_mul_right _ _) mark guard (n/2)).2.thenDo
    (Reader.wrong mark miss.1 miss.2.1)

theorem evenScan {xs : List Int} (unit : ¬P ∣ B)
    (after : Window (wire gap s (P*D) B) xs) (safe : quiet xs [ink] = true)
    (pos : 0 < n) (even : 2 ∣ n) :
    t.run (wire stripe s (P^n*D) B) ⤳ t.run (wire gap s (P*D) B) := by
  have step := stripeStep unit s (dvd_mul_right P D)
  let k := n/2-1
  rw [show n=2*k+2 by unfold k; omega,pow_add,pow_two,mul_assoc,mul_assoc P P]
  exact (t.beats unit (dvd_mul_right _ _) step.initial.head rfl k).2.thenDo
    (t.onlySpin _ _ safe step after)

theorem evenMiss (unit : ¬P ∣ B) (stamp : P ∣ D-d*B) (miss : Only (gap+s*d) [])
    (guard : quiet [gap+s*d] [ink] = true) (pos : 0 < n) (even : 2 ∣ n) :
    t.run (wire stripe s (P^n*D) B) ⤳ dead := by
  have mark := wire_sees (d := d) gap s unit (A := P*D) rfl stamp
  exact (t.evenScan unit (.cons mark (.refl _) (.nil _)) guard pos even).thenDo
    (Reader.wrong mark miss.1 miss.2.1)

end Test
end Planar.Sieve
