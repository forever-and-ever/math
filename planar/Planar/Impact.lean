import Planar.Fingerprint

/-!
# How much information survives the mask?

For a candidate length, h clears the denominator of the operation.
The expected column has numerator A−B and the absolute slot U−V,
both modulo a counter stride. The mask tests each separately.
-/

namespace Planar.Street.Gauge
open Locks

/-- The linear equation left by a translation or a contraction. -/
def Impact (g : Gauge) (n h A B U V : Nat) : Prop :=
  h*n + A + g.width*V ≡ h*g.bias+B+g.width*U [MOD g.stride]

variable {g : Gauge} {n h A B U V w c d z : Nat}

private theorem Impact.horizontal (eq : g.Impact n h A B U V)
    (marks : g.Marks n w c) (bound : c≤ramp+goal) (small : h≤5)
    (left : A<limit) (right : B≤10*ramp) : A=h*c+B := by
  obtain ⟨div,shift⟩ := g.horizontal c bound
  have stride : column c ∣ g.stride := dvd_mul_of_dvd_left div _
  have off := (dvd_mul_of_dvd_left div w).modEq_zero_nat
  have tag := marks _ (dvd_mul_of_dvd_right stride 30) (by simpa using shift.add off)
  have lhs := ((dvd_mul_of_dvd_right tag h).modEq_zero_nat.add_right A).add
    (dvd_mul_of_dvd_left div V).modEq_zero_nat
  have rhs := ((shift.mul_left h).add_right B).add
    (dvd_mul_of_dvd_left div U).modEq_zero_nat
  rw [zero_add,add_zero] at lhs
  rw [add_zero] at rhs
  have big : limit<column c := pin_bound _
  have u := Nat.mul_le_mul_right c small
  exact ((lhs.symm.trans (eq.of_dvd stride)).trans rhs).eq_of_lt_of_lt
    (left.trans big) (by
      unfold limit ramp at big
      unfold ramp goal at bound
      unfold ramp at right
      omega)

private theorem Impact.vertical (eq : g.Impact n h A B U V)
    (col : A=h*c+B) (tag : d ∣ n) (part : d ∣ g.slots)
    (unit : Nat.Coprime d g.width) (align : g.bias+g.width*z ≡ c [MOD d]) :
    U ≡ h*z+V [MOD d] := by
  have step := eq.symm.of_dvd (dvd_mul_of_dvd_right part g.width)
  rw [col] at step
  have rhs := ((dvd_mul_of_dvd_right tag h).modEq_zero_nat.add_right (h*c+B)).add_right
    (g.width*V)
  rw [zero_add] at rhs
  have same := (step.trans rhs).trans (((align.symm.mul_left h).add_right B).add_right (g.width*V))
  rw [show h*(g.bias+g.width*z)+B+g.width*V=h*g.bias+B+g.width*(h*z+V) by ring] at same
  exact Nat.ModEq.cancel_left_of_coprime unit.gcd_eq_one
    (Nat.ModEq.add_left_cancel' _ same)

private theorem Impact.at_zero (eq : g.Impact n h A B U V)
    (col : A=h*c+B) {x : Nat} (marks : g.Marks n (g.level x 0) c)
    (part : d ∣ g.slots) (unit : Nat.Coprime d g.width)
    (shift : g.bias ≡ c [MOD d]) : U ≡ V [MOD d] := by
  have stride : d ∣ g.stride := dvd_mul_of_dvd_right part _
  have zero : d ∣ g.level x 0 := by simpa [level] using dvd_mul_of_dvd_left part x
  have tag := marks _ (dvd_mul_of_dvd_right stride 30)
    (by simpa using shift.add (dvd_mul_of_dvd_right zero g.width).modEq_zero_nat)
  simpa using eq.vertical (z := 0) col tag part unit (by simpa using shift)

/-- A legal landing is on the axis, on the calibration path, or
at an authenticated position on the comb. -/
inductive Landing (g : Gauge) (n h A B U V : Nat) : Prop
  | axis (align : A=B)
  | path {i : Nat} (lo : 0 < i) (hi : i≤ramp) (col : A=h*i+B)
      (slot : U ≡ V [MOD pin i]) (anchorSlot : U ≡ V [MOD Nat.gcd anchor (i-1)])
  | comb {y s l c : Nat} (pos : 0<l) (road : g.site y s l c) (col : A=h*(ramp+c)+B)
      (slot : U ≡ h*l+V [MOD pin (index l c)])
      (auth : ∀ x, g.Code n (g.level x l) (ramp+c) → g.site x s l c)

theorem locate (legal : g.Legal n) (eq : g.Impact n h A B U V)
    (small : h≤5) (left : A<limit) (right : B≤10*ramp) :
    g.Landing n h A B U V := by
  obtain ⟨w,c,p,marks⟩ := legal
  have col := eq.horizontal marks p.bound small left right
  cases p with
  | axis => exact .axis (by simpa using col)
  | path x c lo hi =>
    obtain ⟨dv,co,shift⟩ := g.vertical c lo hi
    refine .path lo hi col (eq.at_zero col marks dv co shift) ?_
    let e := Nat.gcd anchor (c-1)
    have part : e ∣ 30*anchor := (Nat.gcd_dvd_left _ _).trans (dvd_mul_left _ _)
    have last : e ∣ c-1 := Nat.gcd_dvd_right _ _
    have offset : g.bias ≡ c [MOD e] := (g.base.of_dvd part).trans
      ((Nat.modEq_iff_dvd' lo).mpr last)
    have unit : Nat.Coprime e g.width := by
      refine Nat.coprime_of_dvd fun p hp pe pw => ?_
      have sum : p ∣ g.width+1 := pe.trans (part.trans g.step)
      exact hp.one_lt.not_ge (Nat.le_of_dvd (by decide : 0<1) ((Nat.dvd_add_right pw).mp sum))
    exact eq.at_zero col marks ((Nat.gcd_dvd_left _ _).trans g.floor) unit offset
  | @comb y s l c pos road =>
    obtain ⟨slot,bound⟩ := bounds road
    have size := index_bound slot bound
    obtain ⟨part,co,_⟩ := g.vertical _ size.1 size.2.le
    have key := g.align _ _ pos slot bound
    have stride : pin (index l c) ∣ g.stride := dvd_mul_of_dvd_right part _
    have zero := (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left part y) g.width).modEq_zero_nat
    have tag := marks _ (dvd_mul_of_dvd_right stride 30) (by
      rw [level,mul_add,← add_assoc]
      simpa using ((zero.add_left g.bias).add_right (g.width*l)).trans
        (by rw [add_zero]; exact key))
    exact .comb pos road col (eq.vertical col tag part co key)
      (fun _ code => confirmed marks code road)

end Planar.Street.Gauge
