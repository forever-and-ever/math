import MatrixMortality.ClockFace
import MatrixMortality.ClockSignal
import Mathlib.NumberTheory.Padics.PadicNorm

/-!
# The two observers of the crossed clocks

We work in subrings of the rationals, without passing to completions.
The complementary reading is itself a reading of a positive orbit.
-/

namespace MatrixMortality.Crossed

/-- A local chart and its prime. -/
structure Place where
  /-- Prime of the observer. -/
  p : ℕ
  prime : p.Prime
  /-- Choice of parameter vanishing at the prime. -/
  r : ℚ
  pos : 0 < r
  small : padicNorm p r < 1
  large : padicNorm p 12 = 1

namespace Place

instance (f : Place) : Fact f.p.Prime := ⟨f.prime⟩

private theorem ratio {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (h : p ≠ q) :
    padicNorm p (p/q) < 1 := by
  rw [padicNorm.div, padicNorm.padicNorm_of_prime_of_ne h, div_one]
  exact padicNorm.padicNorm_p_lt_one_of_prime

private theorem twelve {p : ℕ} [Fact p.Prime] (h : ¬ p ∣ 12) :
    padicNorm p 12 = 1 := by
  simpa using (padicNorm.nat_eq_one_iff 12).mpr h

section
local instance : Fact (Nat.Prime 31) := ⟨by decide⟩
local instance : Fact (Nat.Prime 19) := ⟨by decide⟩

/-- Direct reading at 31. -/
def east : Place :=
  ⟨31, by decide, rate, by norm_num [rate],
    by simpa [rate] using ratio (p := 31) (q := 19) (by decide), twelve (by decide)⟩

/-- Complementary reading at 19. -/
def west : Place :=
  ⟨19, by decide, rate⁻¹, by norm_num [rate],
    by simpa [rate] using ratio (p := 19) (q := 31) (by decide), twelve (by decide)⟩

end

variable (f : Place)

/-- Rationals integral at the chosen prime. -/
def ring : Subring ℚ where
  carrier := {x | padicNorm f.p x ≤ 1}
  add_mem' ha hb := padicNorm.nonarchimedean.trans (max_le ha hb)
  mul_mem' := by
    intro x y hx hy
    exact (padicNorm.mul x y).le.trans ((mul_le_of_le_one_right (padicNorm.nonneg _) hy).trans hx)
  neg_mem' := by
    intro x hx
    exact (padicNorm.neg x).le.trans hx
  zero_mem' := padicNorm.zero.le.trans zero_le_one
  one_mem' := padicNorm.one.le

/-- The local parameter viewed in the integral subring. -/
def key : f.ring := ⟨f.r, f.small.le⟩

private theorem strict (x : f.ring) : padicNorm f.p (f.r*x) < 1 := by
  rw [padicNorm.mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (padicNorm.nonneg _) x.property) f.small

theorem sharp : Sharp f.key := by
  refine ⟨fun h => f.pos.ne' (congrArg Subtype.val h), ?_⟩
  rintro ⟨x,hx⟩
  have eq : (12 : ℚ) = f.r*x := by
    change (12 : ℚ) = ((f.key*x : f.ring) : ℚ)
    rw [← hx]
    exact (map_ofNat f.ring.subtype 12).symm
  exact (f.strict x).ne (by rw [← eq, f.large])

theorem unit : 1/span f.r ∈ f.ring := by
  have h : padicNorm f.p (1+f.r*↑(1+f.key+f.key^2 : f.ring)) = 1 := by
    have lt := f.strict (1+f.key+f.key^2)
    rw [padicNorm.add_eq_max_of_ne (by rw [padicNorm.one]; exact lt.ne'),
      padicNorm.one, max_eq_left lt.le]
  have hs : span f.r = 1+f.r*↑(1+f.key+f.key^2 : f.ring) := by
    push_cast
    unfold span tri key
    simp only
    ring
  change padicNorm f.p (1/span f.r) ≤ 1
  rw [hs, padicNorm.div, h, padicNorm.one, div_one]

/-- Admissible biases for the chosen reading. -/
def Fits (y : ℚ) : Prop :=
  ∃ t : f.ring, (t : ℚ) = y ∧ (f.key ∣ t ∨ f.key^2 ∣ t-1)

theorem fits_zero : f.Fits 0 := ⟨0,rfl,.inl (dvd_zero _)⟩

theorem fits_one : f.Fits 1 :=
  ⟨1,rfl,.inr (by rw [sub_self]; exact dvd_zero _)⟩

theorem whole_left {f : Place} (x : f.ring) :
    ∃ y : f.ring, (y : ℚ) = 1-f.r^2/span f.r*x ∧ f.key^2 ∣ y-1 := by
  let z : f.ring := ⟨1/span f.r, f.unit⟩
  refine ⟨1-f.key^2*z*x,?_,⟨-z*x,by ring⟩⟩
  push_cast
  unfold key z
  simp only
  ring

theorem whole_right {f : Place} (x : f.ring) :
    ∃ y : f.ring, (y : ℚ) = -(f.r/span f.r)*((x : ℚ)-1) ∧ f.key ∣ y := by
  let z : f.ring := ⟨1/span f.r, f.unit⟩
  refine ⟨f.key*(z*(1-x)),?_,dvd_mul_right _ _⟩
  push_cast
  unfold key z
  simp only
  ring

theorem Fits.left {f : Place} {y : ℚ} (h : f.Fits y) :
    f.Fits (1-f.r^2/span f.r*y) := by
  obtain ⟨t,rfl,_⟩ := h
  obtain ⟨z,hz,d⟩ := whole_left t
  exact ⟨z,hz,.inr d⟩

theorem Fits.right {f : Place} {y : ℚ} (h : f.Fits y) :
    f.Fits (-(f.r/span f.r)*(y-1)) := by
  obtain ⟨t,rfl,_⟩ := h
  obtain ⟨z,hz,d⟩ := whole_right t
  exact ⟨z,hz,.inl d⟩

theorem lift (w : List Bool) :
    orbit f.r w * ↑(Jet.scan f.key w).d =
      ↑(Jet.scan f.key w).d + f.r*↑(Jet.scan f.key w).e := by
  induction w with
  | nil => simp [orbit, Jet.scan]
  | cons i w ih =>
    have px := orbit_pos f.pos w
    have hr := f.pos
    cases i <;> simp only [orbit, Jet.scan, Jet.fall, Jet.twist, lead, turn] <;>
      push_cast <;> generalize orbit f.r w = x at px ih ⊢
    · change (1+f.r)/(1+f.r*(1+f.r^2)*x)*_ = _
      unfold key at ih ⊢
      simp only
      field_simp
      linear_combination -(1+f.r)*f.r*(1+f.r^2)*ih
    · unfold key at ih ⊢
      simp only
      field_simp
      linear_combination -(1+f.r)*ih

private theorem measure {w : List Bool} {b : Bool} {u n : ℕ} (t : f.ring)
    (h : Reads f.r w ((t : ℚ)+polarity b*span f.r^n/f.r^u)) :
    Signal f.key w b n u t := by
  refine Subtype.ext ?_
  have hv : ((polarity b : f.ring) : ℚ) = polarity b := by cases b <;> simp [polarity]
  simp only [summit]
  push_cast
  rw [hv]
  have hx := f.lift w
  have hr := f.pos
  have eq := h
  unfold Reads span tri at eq
  field_simp at eq
  change f.r^u * ((1+f.r+f.r^2)*↑(Jet.scan f.key w).d) =
    -f.r*((polarity b*(1+f.r+f.r^2+f.r^3)^n+f.r^u*((t : ℚ)+f.r^2))*
      ↑(Jet.scan f.key w).e)
  linear_combination ↑(Jet.scan f.key w).d * eq -
    (f.r^u*((t : ℚ)+f.r^2)+polarity b*(1+f.r+f.r^2+f.r^3)^n)*hx

theorem signal {w : List Bool} {b : Bool} {u n : ℕ} {y : ℚ}
    (fit : f.Fits y)
    (h : Reads f.r w (y+polarity b*span f.r^n/f.r^u)) :
    ∃ t : f.ring, (f.key ∣ t ∨ f.key^2 ∣ t-1) ∧ Signal f.key w b n u t := by
  obtain ⟨t,rfl,ht⟩ := fit
  exact ⟨t,ht,f.measure t h⟩

theorem depth {w : List Bool} {e : ℤ} {n : ℕ} {b : Bool} {y : ℚ}
    (fit : f.Fits y)
    (h : Reads f.r w (y+polarity b*span f.r^n*f.r^(-e))) : 0 < e := by
  by_contra! he
  obtain ⟨t,rfl,_⟩ := fit
  let z := t+polarity b*summit f.key^n*f.key^(-e).toNat
  have hz : (z : ℚ) = (t : ℚ)+polarity b*span f.r^n*f.r^(-e) := by
    have hv : ((polarity b : f.ring) : ℚ) = polarity b := by cases b <;> simp [polarity]
    have eq := Int.toNat_of_nonneg (neg_nonneg.mpr he)
    unfold z summit span tri
    push_cast
    rw [hv, ← zpow_natCast _ (-e).toNat, eq]
    rfl
  have h₀ : Reads f.r w (((z-1 : f.ring) : ℚ)+polarity false*span f.r^0/f.r^0) := by
    simpa [hz, polarity] using h
  exact Nat.lt_irrefl 0 ((f.measure _ h₀).pos f.sharp)

theorem blank {w : List Bool} (h : orbit f.r w = 1) : (Jet.scan f.key w).e = 0 := by
  have eq := f.lift w
  rw [h,one_mul] at eq
  have hz : f.r*↑(Jet.scan f.key w).e = 0 := by linarith
  exact Subtype.ext ((mul_eq_zero.mp hz).resolve_left f.pos.ne')

end Place
end MatrixMortality.Crossed
