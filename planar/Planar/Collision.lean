import Planar.Coincidence

/-!
# Comparing two distances

Write D for the next negative pulse, B for the denominator. A split
f places before that pulse leaves D + B + p^f D. In the interesting case
D + B has leading term p^e. We show that any successful comparison
then has e = f, even when one of the terms looks like an ordinary bit.
-/

namespace Planar.Sieve.Test
open Mortality Compiler Tape Flow
variable (t : Test) {e f h : Nat} {B D C U R V W d : Int}

theorem negative_bid (pf : 0<f) (rf : f%13=1) (pe : 0<e) (b : Fresh B)
    (step : D+B=P^e*U) (lead : P ∣ U-d) (neg : d= -1 ∨ d= -3 ∨ f<e) :
    t.leave ink D B f ⤳ dead := by
  have pulse : P ∣ D- -1 := by
    rw [show D- -1=(D+B)-(B-1) by ring,step]
    exact dvd_sub (dvd_mul_of_dvd_left (power_hit pe) _) b
  let F := B+P^f*D-2*(P^e*U+P^f*D)
  have fresh : Fresh F := by simp (disch := omega) [Fresh,F,mod_zero,b.small,zero_pow]
  refine t.test_split (q := .trap) (by decide) pf rf b pulse rfl
    (show D+(B+P^f*D)=P^e*U+P^f*D by rw [← add_assoc,step]) ?_ False.elim
  rcases lt_trichotomy f e with lt|rfl|lt
  · let X := P^(e-f)*U+D
    have low : P ∣ X- -1 := by
      unfold X
      rw [add_sub_assoc]
      exact dvd_add (dvd_mul_of_dvd_left (power_hit (by omega)) _) pulse
    exact t.negative (by decide) pf fresh (by unfold X; rw [factor lt.le]; ring) low (.inl rfl)
  · have low : P ∣ (U+D)-(d-1) := by
      rw [show U+D-(d-1)=U-d+(D- -1) by ring]; exact dvd_add lead pulse
    exact t.negative (by decide) pf fresh (by ring) low (by omega)
  · let X := U+P^(f-e)*D
    have low : P ∣ X-d := by
      unfold X
      rw [add_sub_right_comm]
      exact dvd_add lead (dvd_mul_of_dvd_left (power_hit (by omega)) _)
    exact t.negative (by decide) pe fresh (by unfold X; rw [factor lt.le]; ring) low (by omega)

private theorem too_long (pe : 0<e) (re : e%13=1 ∨ e%13=7 ∨ e%13=0)
    (rh : (h+e)%13=1) (lt : e<h) (c : Fresh C)
    (r : P ∣ R- -1) (den : V=C+P^h*D) (v : Fresh V)
    (res : U=2*P^e*C+P^h*R) (lo : P ∣ U) :
    t.start .confirm 0 ink U V ⤳ dead ∧
    ∀ i, t.start .trap i ink U (V-U) ⤳ dead := by
  let S := 2*C+P^(h-e)*R
  have eq : U=P^e*S := by rw [res]; unfold S; rw [factor lt.le]; ring
  have two : P ∣ S-2 := by simp (disch := omega) [S,mod_zero,c.small,zero_pow]
  constructor
  · rcases re with e1|e7|e0
    · exact t.block (j := 0) pe v eq
        (advance_phase (by change (0+(e-1))%13=0; omega)) two (by decide)
    · exact t.block (j := 6) pe v eq
        (advance_phase (by change (0+(e-1))%13=6; omega)) two (by decide)
    · exact t.block (j := 12) pe v eq
        (advance_phase (by change (0+(e-1))%13=12; omega)) two (by decide)
  · intro i
    refine t.false_two (by decide) pe (v.sub lo) eq two ?_
    refine Thin.sum (k := h-e) (l := e) (y := R-2*P^e*D) (z := 2*S)
      (by omega) (by omega) (by omega) ?_ ?_ ?_
    · rw [den,eq]
      unfold S; rw [factor lt.le]; ring
    · apply not_dvd_digit (d := -1) _ (by decide)
      rw [sub_right_comm]
      exact dvd_sub r (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (power_hit pe) _) _)
    · exact not_dvd_digit (d := 4) (by rw [show 2*S-4=2*(S-2) by ring]; exact dvd_mul_of_dvd_right two _) (by decide)

private theorem too_short (re : e%13=1 ∨ e%13=7 ∨ e%13=0)
    (rh : (h+e)%13=1) (ph : 0<h) (lt : h<e) (r : P ∣ R- -1) (v : Fresh V)
    (res : U=2*P^e*C+P^h*R) (lo : P ∣ U) :
    t.start .confirm 0 ink U V ⤳ dead ∧
    ∀ i, t.start .trap i ink U (V-U) ⤳ dead := by
  let S := 2*P^(e-h)*C+R
  have eq : U=P^h*S := by rw [res]; unfold S; rw [factor lt.le]; ring
  have neg : P ∣ S- -1 := by
    unfold S
    rw [add_sub_assoc]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (power_hit (by omega)) _) _) r
  refine ⟨?_,fun _ => t.negative (by decide) ph (v.sub lo) eq neg (.inl rfl)⟩
  rcases re with e1|e7|e0
  · exact t.block (j := 12) ph v eq
      (advance_phase (by change (0+(h-1))%13=12; omega)) neg (by decide)
  · exact t.block (j := 6) ph v eq
      (advance_phase (by change (0+(h-1))%13=6; omega)) neg (by decide)
  · exact t.block (j := 0) ph v eq
      (advance_phase (by change (0+(h-1))%13=0; omega)) neg (by decide)

private theorem early (pe : 0<e) (re : e%13=1 ∨ e%13=7 ∨ e%13=0)
    (rh : (h+e)%13=1) (ph : 0<h) (c : Fresh C) (w : P ∣ W)
    (data : D=P^e*C-(C-P^h*P^e*P^e*W)) :
    t.start .trap 0 ink (P^e*(C+P^h*D))
      (C-P^h*P^e*P^e*W+P^h*P^e*D-2*(P^e*(C+P^h*D))) ⤳ dead := by
  let z := P^e
  let x := P^h
  let V := C+x*D
  let R := D*(1+z)+z^2*W
  let U := 2*z*C+x*R
  have r : P ∣ R- -1 := by simp (disch := omega) [R,data,z,mod_zero,zero_pow,c.small]
  have v : Fresh V := c.add (dvd_mul_of_dvd_left (power_hit ph) _)
  have lo : P ∣ U := by simp (disch := omega) [U,z,x,mod_zero,zero_pow]
  have eq : C-x*z*z*W+x*z*D-2*(z*V)=V-U := by unfold U R V x z; ring
  change t.start .trap 0 ink (z*V) (C-x*z*z*W+x*z*D-2*(z*V)) ⤳ dead
  rw [eq]
  by_cases same : h=e
  · subst h
    have id : V=face z C W := by unfold V x z face; rw [data]; ring
    have next : U=z*double z C W := by unfold U R x z double; rw [data]; ring
    rw [id,next]
    exact t.double_dead (by omega) c w
  have paths : t.start .confirm 0 ink U V ⤳ dead ∧
      ∀ i, t.start .trap i ink U (V-U) ⤳ dead := by
    rcases lt_or_gt_of_ne same with lt|lt
    · exact t.too_short re rh ph lt r v rfl lo
    · exact t.too_long pe re rh lt c r rfl v rfl lo
  let j := ahead 0 (e-1)
  have allow : Chart.trap.allows j true := by
    have place : j=0 ∨ j=6 ∨ j=12 := by
      have value : j.val=(0+(e-1))%13 := rfl
      rcases re with one|seven|zero
      · exact .inl (Fin.ext (by change j.val=0; omega))
      · exact .inr (.inl (Fin.ext (by change j.val=6; omega)))
      · exact .inr (.inr (Fin.ext (by change j.val=12; omega)))
    rcases place with h|h|h <;> rw [h] <;> decide
  refine (t.arm (r := .confirm) (q := .trap) (i := 0) (j := j) (A := z*V)
    (by decide) rfl pe (v.sub lo) ?_ lo rfl allow (sub_add_cancel V U) paths.1 False.elim).thenDo
    (Flow.left (paths.2 _) (Flow.refl _))
  rw [sub_add_cancel]

theorem missed (pe : 0<e) (re : e%13=1 ∨ e%13=7 ∨ e%13=0)
    (pf : 0<f) (rf : f%13=1) (ne : e≠f)
    (b : Fresh B) (c : Fresh C) (w : P ∣ W) (gap : C=B+P^f*P^e*W)
    (step : D+B=P^e*C) : t.leave ink D B f ⤳ dead := by
  rcases lt_or_gt_of_ne ne with lt|lt
  · let h := f-e
    have ph : 0<h := by unfold h; omega
    have ef : f=h+e := by unfold h; omega
    have cut : P^f=P^h*P^e := by rw [← pow_add,← ef]
    have B' : B=C-P^h*P^e*P^e*W := by rw [gap,cut]; ring
    have pulse : P ∣ D- -1 := by
      rw [show D- -1=(D+B)-(B-1) by ring,step]
      exact dvd_sub (dvd_mul_of_dvd_left (power_hit pe) _) b
    have data : D=P^e*C-(C-P^h*P^e*P^e*W) := by rw [← B',← step]; ring
    refine t.test_split (q := .trap) (by decide) pf rf b pulse
      (V := C-P^h*P^e*P^e*W+P^h*P^e*D) (by rw [← B',cut])
      (U := P^e*(C+P^h*D)) (by rw [← B']; linear_combination step)
      (t.early pe re (by rwa [← ef]) ph c w data) False.elim
  · exact t.negative_bid (d := 1) pf rf pe b step c (.inr (.inr lt))

end Planar.Sieve.Test
