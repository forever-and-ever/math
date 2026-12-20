import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Ring.Subring.Basic

/-!
# The alarm on continued-fraction digits

A suffix has to advertise its first digit. An incoming coefficient
gives the precise number of links for which the advertised successor
is the nominal one. The first late link exposes the coefficient.
-/

namespace MatrixMortality.Digit

/-- A reduction defined on a local subring of the rationals. -/
structure Lens (F : Type) [Field F] where
  /-- Integral rationals. -/
  ring : Subring ℚ
  /-- Residue map. -/
  red : ring →+* F
  unit : ∀ r : ring, red r ≠ 0 → (r : ℚ)⁻¹ ∈ ring

variable {F : Type} [Field F] {p : Lens F}
  {a b k : F} {C x y z V : ℚ} {n : ℕ}

/-- A specified residue, including integrality. -/
def Sees (p : Lens F) (x : ℚ) (a : F) : Prop :=
  ∃ r : p.ring, (r : ℚ) = x ∧ p.red r = a

namespace Sees

theorem unique (hx : Sees p x a) (hy : Sees p x b) : a = b := by
  obtain ⟨r,hr,rfl⟩ := hx
  obtain ⟨s,hs,rfl⟩ := hy
  exact congrArg p.red (Subtype.ext (hr.trans hs.symm))

theorem nz (hx : Sees p x a) (ha : a ≠ 0) : x ≠ 0 := by
  rintro rfl
  exact ha (hx.unique ⟨0,rfl,map_zero _⟩)

theorem one : Sees p 1 1 := ⟨1,rfl,map_one _⟩

theorem add (hx : Sees p x a) (hy : Sees p y b) : Sees p (x+y) (a+b) := by
  obtain ⟨r,rfl,rfl⟩ := hx
  obtain ⟨s,rfl,rfl⟩ := hy
  exact ⟨r+s,rfl,map_add _ _ _⟩

theorem sub (hx : Sees p x a) (hy : Sees p y b) : Sees p (x-y) (a-b) := by
  obtain ⟨r,rfl,rfl⟩ := hx
  obtain ⟨s,rfl,rfl⟩ := hy
  exact ⟨r-s,rfl,map_sub _ _ _⟩

theorem mul (hx : Sees p x a) (hy : Sees p y b) : Sees p (x*y) (a*b) := by
  obtain ⟨r,rfl,rfl⟩ := hx
  obtain ⟨s,rfl,rfl⟩ := hy
  exact ⟨r*s,rfl,map_mul _ _ _⟩

theorem pow (hx : Sees p x a) (m : ℕ) : Sees p (x^m) (a^m) := by
  obtain ⟨r,rfl,rfl⟩ := hx
  exact ⟨r^m,rfl,map_pow _ _ _⟩

theorem inv (hx : Sees p x a) (ha : a ≠ 0) : Sees p x⁻¹ a⁻¹ := by
  have nz := hx.nz ha
  obtain ⟨r,rfl,rfl⟩ := hx
  let s : p.ring := ⟨_,p.unit r ha⟩
  have eq : s*r = 1 := Subtype.ext (inv_mul_cancel₀ nz)
  exact ⟨s,rfl,(eq_inv_of_mul_eq_one_left (by rw [← map_mul,eq,map_one]))⟩

theorem div (hx : Sees p x a) (hy : Sees p y b) (hb : b ≠ 0) : Sees p (x/y) (a/b) := by
  simpa only [div_eq_mul_inv] using hx.mul (hy.inv hb)

/-- A continued-fraction digit forces its own residue on any integral tail. -/
theorem advertise (hc : Sees p C⁻¹ 0) (hd : Sees p (y/C) a)
    (ha : a ≠ 0) (hx : Sees p x b) : Sees p (C/(y+x)) a⁻¹ := by
  have sum : Sees p ((y+x)/C) a := by
    rw [add_div,div_eq_mul_inv x]
    simpa only [mul_zero,add_zero] using hd.add (hx.mul hc)
  simpa only [inv_div] using sum.inv ha

end Sees

/-- The current point in the chart based at y. -/
def chart (C y V : ℚ) := y-C/V

/-- The affine update in that chart. -/
def tick (C y V : ℚ) := y-y^2/C*V

/-- Remove one digit. -/
def peel (C d x : ℚ) := C/x-d

theorem chart_read (hc : Sees p C⁻¹ 0) (cn : C ≠ 0) (hy : Sees p y a)
    (hv : Sees p (V/C^(n+1)) k) (hk : k ≠ 0) :
    Sees p (chart C y V) (a-0^n/k) := by
  have vn : V ≠ 0 := (div_ne_zero_iff.mp (hv.nz hk)).1
  have form : C/V = (C⁻¹)^n/(V/C^(n+1)) := by
    rw [pow_succ, inv_pow]
    field_simp
  rw [chart,form]
  exact hy.sub ((hc.pow n).div hv hk)

/-- Scaled leading term, exact link, and residue of the successor. -/
theorem alarm (hc : Sees p C⁻¹ 0) (cn : C ≠ 0) (hy : Sees p y a) (ha : a ≠ 0)
    (hz : Sees p z b) (hv : Sees p (V/C^(n+2)) k) (hk : k ≠ 0) :
    Sees p (chart C y V) a ∧
    Sees p (tick C y V/C^(n+1)) (-(a^2*k)) ∧
    peel C (C/y-z) (chart C y V) = chart C z (tick C y V) ∧
    Sees p (peel C (C/y-z) (chart C y V)) (b+0^n/(a^2*k)) := by
  have start : Sees p (chart C y V) a := by
    simpa only [zero_pow (Nat.succ_ne_zero n),zero_div,sub_zero] using
      chart_read (n := n+1) hc cn hy hv hk
  have next : Sees p (tick C y V/C^(n+1)) (-(a^2*k)) := by
    have form : tick C y V/C^(n+1) = y*(C⁻¹)^(n+1)-y^2*(V/C^(n+2)) := by
      rw [tick, inv_pow, pow_succ C (n+1)]
      field_simp
    rw [form]
    simpa only [zero_pow (Nat.succ_ne_zero n),mul_zero,zero_sub] using
      (hy.mul (hc.pow (n+1))).sub ((hy.pow 2).mul hv)
  have sk : -(a^2*k) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ ha) hk)
  have link : peel C (C/y-z) (chart C y V) = chart C z (tick C y V) := by
    have yn := hy.nz ha
    have vn := (div_ne_zero_iff.mp (hv.nz hk)).1
    have tn := (div_ne_zero_iff.mp (next.nz sk)).1
    have xn := start.nz ha
    unfold peel
    rw [eq_comm,chart,eq_sub_iff_add_eq,eq_comm]
    change C/chart C y V = z-C/tick C y V+(C/y-z)
    field_simp
    unfold tick chart
    field_simp
    ring
  refine ⟨start,next,link,?_⟩
  rw [link]
  simpa only [div_neg,sub_neg_eq_add] using chart_read hc cn hz next sk

/-- If two advertised digits coincide to leading order, the next
coefficient still determines the residue left by taking the wrong one. -/
theorem clash {d : ℚ} {c : F} (hx : Sees p x a) (hy : Sees p y a) (ha : a ≠ 0)
    (hxy : Sees p (C*(y-x)) 0) (hd : Sees p (C/y-d) b) (hz : Sees p z c) :
    Sees p (peel C (d-z) x) (b+c) := by
  have xn := hx.nz ha
  have yn := hy.nz ha
  have form : peel C (d-z) x = (C/y-d)+z+C*(y-x)/(x*y) := by
    unfold peel
    field_simp
    ring
  rw [form]
  simpa only [zero_div,add_zero] using
    (hd.add hz).add (hxy.div (hx.mul hy) (mul_ne_zero ha ha))

/-- The last two positions of a cycle supply the distinguishing coefficient. -/
theorem alias_read (hc : Sees p C⁻¹ 0) (cn : C ≠ 0) (hy : Sees p y a) (ha : a ≠ 0)
    (hv : Sees p V k) : Sees p (C/tick C y V-C/y) k := by
  have den : Sees p (1-y*V*C⁻¹) 1 := by
    simpa only [mul_zero,sub_zero] using Sees.one.sub ((hy.mul hv).mul hc)
  have dn := den.nz one_ne_zero
  have yn := hy.nz ha
  have eq : tick C y V = y*(1-y*V*C⁻¹) := by unfold tick; ring
  have form : C/tick C y V-C/y = V/(1-y*V*C⁻¹) := by
    have tn : tick C y V ≠ 0 := eq.symm ▸ mul_ne_zero yn dn
    rw [eq_div_iff dn]
    field_simp
    unfold tick
    field_simp
    ring
  rw [form]
  simpa only [div_one] using hv.div den one_ne_zero

end MatrixMortality.Digit
