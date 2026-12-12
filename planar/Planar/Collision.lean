import Planar.Fifths

/-!
# The collision after a split

A wrong guess need not stop at its first pulse. One negative digit
can turn a background one into an ordinary zero. In that case the
next relative distance is either f−e or e, and both digits are fatal.
-/

namespace Planar.Sieve.Test
open Mortality Compiler Tape Flow
variable (t : Test) {e f b : Nat}

/-- Difference exposed by the split. -/
def clash (x z y : Int) := x-z+x*z-x*y

/-- Denominator after reading the isolated pulse. -/
def chamber (x z y : Int) := 1-y-x+x*y-x*z+2*z

private theorem chamber_fresh (pf : 0<f) (pe : 0<e) (pb : 0<b) :
    Fresh (chamber (P^f) (P^e) (P^b)) := by
  simp (disch := omega) [Fresh,chamber,mod_zero,zero_pow]

private theorem missed (pe : 0<e) (lt : e<f) (high : e<b)
    (re : e%13=1) (rf : f%13=1) :
    t.start .fork 1 ink
      (P^(f-e)*(1-P^b)+P^e*(2-P^f)-P^b*(1-P^f))
      (chamber (P^f) (P^e) (P^b)) ⤳ dead := by
  have good := chamber_fresh (by omega : 0<f) pe (by omega : 0<b)
  let K := 2-P^f-P^(b-e)*(1-P^f)
  have fit : P^(f-e)*(1-P^b)+P^e*(2-P^f)-P^b*(1-P^f)=
      P^(f-e)*(1-P^b)+P^e*K := by unfold K; rw [factor high.le]; ring
  rw [fit]
  rcases lt_or_gt_of_ne (show f-e ≠ e by omega) with before|after
  · let D := 1-P^b+P^(e-(f-e))*K
    have lead : P ∣ D-1 := by simp (disch := omega) [D,mod_zero,zero_pow]
    refine t.mute (q := .fork) (j := 0) (by decide) (by omega : 0<f-e)
      good.unit (D := D) ?_ (advance_phase (by change (1+_)%13=0; omega))
      (unit_digit good lead) (by decide) (by decide) (by decide)
    unfold D; rw [factor before.le]; ring
  · let D := K+P^(f-e-e)*(1-P^b)
    have lead : P ∣ D-2 := by simp (disch := omega) [D,K,mod_zero,zero_pow]
    refine t.mute (q := .fork) (j := 1) (by decide) pe good.unit (D := D) ?_
      (advance_phase (by change (1+_)%13=1; omega))
      (unit_digit good lead) (by decide) (by decide) (by decide)
    unfold D; rw [factor after.le]; ring

/-- The five possible positions of the periodic pulse relative to the
isolated one. Only the first can pass as a zero. -/
def EchoPosition (e : Nat) :=
  e%13=1 ∨ e%13=4 ∨ e%13=7 ∨ e%13=10 ∨ e%13=0

private theorem shadow (pe : 0<e) (lt : e<f) (high : e<b)
    (re : EchoPosition e) (rf : f%13=1) :
    t.start .fork 0 ink (clash (P^f) (P^e) (P^b))
      (chamber (P^f) (P^e) (P^b)) ⤳ dead := by
  let B := chamber (P^f) (P^e) (P^b)
  let D := P^(f-e)-1+P^f-P^(f-e)*P^b
  have fresh := chamber_fresh (by omega : 0<f) pe (by omega : 0<b)
  have arrive : clash (P^f) (P^e) (P^b)=P^e*D := by
    unfold clash D; rw [factor lt.le]; ring
  have lead : P ∣ D- -1 := by simp (disch := omega) [D,mod_zero,zero_pow]
  by_cases first : e%13=1
  · have scan := t.quiet (q := .fork) (by decide) ink pe fresh.unit arrive
      (i := 0) (j := 0) (advance_phase (by change (0+_)%13=0; omega))
    have see := signal_head Chart.fork 0 fresh.unit (unit_digit fresh lead) (by decide) (by decide)
    let U := P^(f-e)*(1-P^b)+P^e*(2-P^f)-P^b*(1-P^f)
    have move := cut_change (q := .fork) (i := 0) (b := false) (d := -ink)
      (s := ink) (D := D) (B := B) (t := ink) (U := U)
      (by decide) (by unfold D B chamber U; ring)
    exact scan.thenDo ((t.erase (b := false) _ see (by decide) (by decide) move).thenDo
      (t.missed pe lt high first rf))
  · let i := ahead 0 (e-1)
    have ok : i.val=3 ∨ i.val=6 ∨ i.val=9 ∨ i.val=12 := by
      change (0+(e-1))%13=3 ∨ (0+(e-1))%13=6 ∨ (0+(e-1))%13=9 ∨ (0+(e-1))%13=12
      unfold EchoPosition at re
      omega
    have blocked : ∀ j : Phase, j.val=3 ∨ j.val=6 ∨ j.val=9 ∨ j.val=12 →
        Chart.fork.Only j (Chart.fork.val j + -1) [] := by decide
    exact t.mute (q := .fork) (by decide) pe fresh.unit arrive rfl
      (unit_digit fresh lead) (by unfold Chart.val; split <;> decide)
      (by unfold Chart.val; split <;> decide) (blocked i ok)

theorem compare (pf : 0<f) (pe : 0<e) (high : e<b)
    (rf : f%13=1) (re : EchoPosition e)
    {out : Flow} (bigCase : f=e → out.succeeds → 8≤f)
    (tie : f=e → t.start .fork 0 ink (clash (P^f) (P^e) (P^b))
        (chamber (P^f) (P^e) (P^b)) ⤳ out) :
    t.leave ink (-1+P^b-P^e) (1-P^b) f ⤳ check (f=e) out := by
  let D := -1+P^b-P^e
  let V := 1-P^b-P^f*D
  have good : Fresh (1-P^b) := by simp (disch := omega) [Fresh,power_hit (by omega : 0<b)]
  have low : P ∣ D- -1 := by simp (disch := omega) [D,mod_zero,zero_pow]
  refine t.test_split pf rf good low (V := V) (U := clash (P^f) (P^e) (P^b)) rfl
    (by unfold V D clash; ring) ?_ (fun h => bigCase h.1 h.2)
  rw [show V-2*clash (P^f) (P^e) (P^b)=chamber (P^f) (P^e) (P^b) by
    unfold clash chamber V D; ring]
  by_cases equal : f=e
  · rw [passed equal]; exact tie equal
  · rw [failed equal]
    rcases lt_or_gt_of_ne equal with left|right
    · have fresh := chamber_fresh pf pe (by omega : 0<b)
      have lead : P ∣ (1+P^e-P^b)-1 := by simp (disch := omega) [mod_zero,zero_pow]
      exact t.race_left pf left fresh lead (E := -1) (by unfold clash; ring) 0
        (advance_phase (by change (0+_)%13=0; omega)) (by decide) (by decide) (by decide)
    · exact t.shadow pe right high re rf

end Planar.Sieve.Test
