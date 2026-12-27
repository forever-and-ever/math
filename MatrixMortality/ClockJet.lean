import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Low digits in the two observers

A column (d,e) represents the scalar 1+r e/d. In either observer the
denominator remains 1 modulo the local parameter r. We compute directly
with columns to avoid dividing by a possibly zero error.
-/

namespace MatrixMortality.Crossed

variable {R : Type} [CommRing R] {r x y s t : R} {i j : ℕ}

/-- Local parameters with the small coefficients in the prefix test nonzero. -/
structure Sharp (r : R) : Prop where
  nz : r ≠ 0
  large : ¬ r ∣ 12

/-- The leading coefficient, before discarding a common factor. -/
def Initial (r x : R) (i : ℕ) (s : R) : Prop :=
  ∃ y : R, x = r^i * (s+r*y)

theorem Initial.dvd (h : Initial r x i s) : r^i ∣ x := by
  obtain ⟨y, hy⟩ := h
  exact ⟨s+r*y, hy⟩

theorem initial_iff : Initial r x i s ↔ r^(i+1) ∣ x-r^i*s := by
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y, by ring⟩
  · rintro ⟨y,hy⟩
    exact ⟨y, by linear_combination hy⟩

theorem Initial.zero (h : Initial r x 0 s) : r ∣ x-s := by
  simpa using initial_iff.mp h

theorem Initial.lower [IsDomain R] (f : Sharp r) (hx : Initial r x i s)
    (hy : r^j ∣ x) (hs : ¬ r ∣ s) : j ≤ i := by
  by_contra! h
  obtain ⟨y,hy⟩ := dvd_trans (pow_dvd_pow r h) hy
  obtain ⟨z,hz⟩ := hx
  have eq : s+r*z = r*y := by
    apply mul_left_cancel₀ (pow_ne_zero i f.nz)
    rw [← hz, hy, pow_succ, mul_assoc]
  exact hs ⟨y-z,by linear_combination eq⟩

theorem Initial.same [IsDomain R] (f : Sharp r)
    (h : Initial r x i s) (g : Initial r x i t) : r ∣ s-t := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  have eq := mul_left_cancel₀ (pow_ne_zero i f.nz) (ha.symm.trans hb)
  exact ⟨b-a,by linear_combination eq⟩

theorem Initial.unique [IsDomain R] (f : Sharp r) (hx : Initial r x i s)
    (hy : Initial r x j t) (hs : ¬ r ∣ s) (ht : ¬ r ∣ t) :
    i = j ∧ r ∣ s-t := by
  have e := le_antisymm (hy.lower f hx.dvd ht) (hx.lower f hy.dvd hs)
  subst j
  exact ⟨rfl,hx.same f hy⟩

theorem Sharp.one (h : Sharp r) : ¬ r ∣ 1 := fun d => h.large (d.trans (one_dvd _))

theorem Sharp.negOne (h : Sharp r) : ¬ r ∣ -1 := by simpa using h.one

theorem Sharp.two (h : Sharp r) : ¬ r ∣ 2 :=
  fun d => h.large (d.trans ⟨6,by ring⟩)

theorem Sharp.three (h : Sharp r) : ¬ r ∣ 3 :=
  fun d => h.large (d.trans ⟨4,by ring⟩)

/-- Denominator and error numerator. -/
structure Jet (R : Type) where
  /-- Denominator, always 1 modulo the local parameter along an orbit. -/
  d : R
  /-- Displacement numerator after removing one power of the parameter. -/
  e : R

namespace Jet

/-- First matrix in displacement coordinates. -/
def fall (r : R) (v : Jet R) : Jet R :=
  ⟨v.d + r*(1+r^2)*(v.d+r*v.e), -r*(r*v.d+(1+r^2)*v.e)⟩

/-- Second matrix in displacement coordinates. -/
def twist (r : R) (v : Jet R) : Jet R :=
  ⟨(1+r^2)*(v.d+r*v.e), v.d-v.e⟩

/-- Column at the image of the source, computed in matrix order. -/
def scan (r : R) : List Bool → Jet R
  | [] => ⟨1,0⟩
  | false :: w => fall r (scan r w)
  | true :: w => twist r (scan r w)

theorem den (r : R) (w : List Bool) : ∃ d, (scan r w).d = 1+r*d := by
  induction w with
  | nil => exact ⟨0, by simp [scan]⟩
  | cons i w ih =>
    obtain ⟨z,hz⟩ := ih
    cases i
    · exact ⟨z+(1+r^2)*((scan r w).d+r*(scan r w).e), by
        simp only [scan, fall]
        linear_combination hz⟩
    · exact ⟨z+(scan r w).e+r*((scan r w).d+r*(scan r w).e), by
        simp only [scan, twist]
        linear_combination hz⟩

theorem reset (r : R) (w : List Bool) : r ∣ (scan r (false :: w)).e :=
  ⟨-(r*(scan r w).d+(1+r^2)*(scan r w).e),by simp only [scan, fall]; ring⟩

theorem tip (r : R) (w : List Bool) :
    r ∣ (scan r w).e ∨ r ∣ (scan r w).e-1 := by
  induction w with
  | nil => exact Or.inl (dvd_zero _)
  | cons i w ih =>
    cases i
    · exact Or.inl (reset r w)
    · obtain ⟨d,hd⟩ := den r w
      rcases ih with ⟨z,hz⟩ | ⟨z,hz⟩
      · exact Or.inr ⟨d-z,by simp only [scan, twist]; linear_combination hd - hz⟩
      · exact Or.inl ⟨d-z,by simp only [scan, twist]; linear_combination hd - hz⟩

/-- After polynomial normalization, discharge ideal membership one monomial at a time. -/
scoped macro "stripTerms" : tactic =>
  `(tactic|
    (ring_nf
     repeat' first
       | exact pow_dvd_pow _ (by decide)
       | exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by decide)) _
       | exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by decide)) _
       | exact dvd_refl _
       | exact dvd_pow_self _ (by decide)
       | exact dvd_zero _
       | apply dvd_add
       | apply dvd_sub
       | apply dvd_neg.mpr
       | apply dvd_mul_of_dvd_left))

theorem opposite (r : R) (w : List Bool) :
    Initial r (scan r (true :: false :: w)).e 0 1 := by
  obtain ⟨d,hd⟩ := den r w
  rw [initial_iff]
  simp only [scan, twist, fall, hd]
  stripTerms

theorem triple (r : R) (w : List Bool) :
    Initial r (scan r (false :: false :: false :: w)).e 2 (-1) := by
  obtain ⟨d,hd⟩ := den r w
  rw [initial_iff]
  simp only [scan, fall, hd]
  stripTerms

theorem lone (r : R) : Initial r (scan r [false]).e 2 (-1) := by
  exact ⟨0, by simp [scan, fall]; ring⟩

theorem other (r : R) : Initial r (scan r [true]).e 0 1 :=
  ⟨0, by simp [scan, twist]⟩

theorem pair (r : R) : Initial r (scan r [false, false]).e 2 (-1) := by
  rw [initial_iff]
  simp only [scan, fall]
  stripTerms

variable {w : List Bool}

theorem cold (r : R) (w : List Bool) :
    r^2 ∣ (scan r w).e ∨ r^2 ∣ (scan r w).e+r ∨ r ∣ (scan r w).e-1 := by
  induction w using List.twoStepInduction with
  | nil => exact .inl (dvd_zero _)
  | singleton i =>
    cases i
    · exact .inl (lone r).dvd
    · exact .inr (.inr (other r).zero)
  | cons_cons i j w ih _ =>
    cases i
    · rcases tip r (j :: w) with ⟨z,hz⟩ | ⟨z,hz⟩
      · left
        rw [scan]
        simp only [fall, hz]
        stripTerms
      · right
        left
        have h : (scan r (j :: w)).e = 1+r*z := by linear_combination hz
        rw [scan]
        simp only [fall, h]
        stripTerms
    · cases j
      · exact .inr (.inr (opposite r w).zero)
      · rcases ih with ⟨z,hz⟩ | ⟨z,hz⟩ | ⟨z,hz⟩
        · left
          simp only [scan, twist, hz]
          stripTerms
        · right
          left
          have h : (scan r w).e = -r+r^2*z := by linear_combination hz
          simp only [scan, twist, h]
          stripTerms
        · right
          right
          have h : (scan r w).e = 1+r*z := by linear_combination hz
          simp only [scan, twist, h]
          stripTerms

theorem narrow (r : R) (w : List Bool) :
    r^2 ∣ (scan r (false :: false :: w)).e := by
  simp only [scan, fall]
  stripTerms

theorem rebound (h : r^2 ∣ (scan r w).e) :
    let v := scan r (false :: false :: w)
    r^4 ∣ v.e-(-r^2+2*r^3)*v.d := by
  obtain ⟨z,hz⟩ := h
  simp only [scan, fall, hz]
  stripTerms

theorem kick (r : R) (w : List Bool) :
    let v := scan r (true :: false :: w)
    r^2 ∣ v.e-v.d ∨ r^2 ∣ v.e-(1+r)*v.d := by
  obtain ⟨d,hd⟩ := den r w
  rcases tip r w with ⟨z,hz⟩ | ⟨z,hz⟩
  · left
    simp only [scan, twist, fall, hz]
    stripTerms
  · right
    have he : (scan r w).e = 1+r*z := by linear_combination hz
    simp only [scan, twist, fall, hd, he]
    stripTerms

private theorem reverse_pair (r : R) (v : Jet R) :
    twist r (fall r v) =
      ⟨(1+r+r^2+r^3)*v.d, (1+r+r^2+r^3)*(v.d+r*v.e)⟩ := by
  simp only [twist, fall, Jet.mk.injEq]
  constructor <;> ring

private theorem forward_pair (r : R) (v : Jet R) :
    fall r (twist r v) =
      ⟨(1+r+r^2+r^3)*((1+r^2)*v.d+r*(r^2-r+1)*v.e),
        -(1+r+r^2+r^3)*r*(v.d-(1-r)*v.e)⟩ := by
  simp only [twist, fall, Jet.mk.injEq]
  constructor <;> ring

theorem recoil (r : R) (w : List Bool) :
    let v := scan r (true :: false :: false :: true :: false :: true :: w)
    r^3 ∣ v.e-(1-r^2)*v.d := by
  simp only [scan, reverse_pair, forward_pair]
  stripTerms

/-- Alternating pairs with fixed orientation, followed by an arbitrary suffix. -/
def volley (b : Bool) : ℕ → List Bool → List Bool
  | 0, w => w
  | n+1, w => b :: (!b) :: volley b n w

private theorem approach (r : R) (w : List Bool) (n : ℕ) :
    let v := scan r (volley true n w)
    r^n ∣ v.d-(1-r)*v.e := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨(1+r+r^2+r^3)*z,?_⟩
    simp only [volley, Bool.not_true, scan, reverse_pair, pow_succ]
    linear_combination (1+r+r^2+r^3)*r*hz

theorem plunge (r : R) (w : List Bool) (n : ℕ) :
    r^(n+1) ∣ (scan r (false :: true :: volley true n w)).e := by
  obtain ⟨z,hz⟩ := approach r w n
  simp only [scan, forward_pair, pow_succ]
  refine ⟨-(1+r+r^2+r^3)*z,?_⟩
  linear_combination -(1+r+r^2+r^3)*r*hz

variable [IsDomain R]

private theorem no_reset (f : Sharp r) (hs : ¬ r ∣ s) (ht : ¬ r ∣ s+1)
    (h : Initial r (scan r (false :: w)).e 2 s) : False := by
  obtain ⟨d,hd⟩ := den r w
  rcases cold r w with ⟨z,hz⟩ | ⟨z,hz⟩ | ⟨z,hz⟩
  · have h₁ : Initial r (scan r (false :: w)).e 2 (-1) := by
      rw [initial_iff]
      simp only [scan, fall, hd, hz]
      stripTerms
    exact ht (by simpa using h.same f h₁)
  · have h₀ : Initial r (scan r (false :: w)).e 2 0 := by
      have he : (scan r w).e = -r+r^2*z := by linear_combination hz
      rw [initial_iff]
      simp only [scan, fall, hd, he]
      stripTerms
    exact hs (by simpa using h.same f h₀)
  · have h₂ : Initial r (scan r (false :: w)).e 1 (-1) := by
      have he : (scan r w).e = 1+r*z := by linear_combination hz
      rw [initial_iff]
      simp only [scan, fall, he]
      stripTerms
    exact absurd (h₂.lower f h.dvd f.negOne) (by decide)

omit [IsDomain R] in
theorem follows (f : Sharp r) (h : r ∣ (scan r (true :: w)).e) :
    ∃ v, w = true :: v := by
  match w with
  | [] => exact False.elim (f.one ((dvd_sub_right h).mp (other r).zero))
  | false :: v => exact False.elim (f.one ((dvd_sub_right h).mp (opposite r v).zero))
  | true :: v => exact ⟨v,rfl⟩

omit [IsDomain R] in
theorem fourth (f : Sharp r)
    (h : r ∣ (scan r (true :: true :: true :: w)).e) : ∃ v, w = true :: v := by
  refine follows f ?_
  obtain ⟨z,hz⟩ := h
  simp only [scan, twist] at hz
  refine ⟨z-r*(scan r (true :: w)).d-(1+r^2)*(scan r (true :: w)).e,?_⟩
  simp only [scan, twist]
  linear_combination hz

omit [IsDomain R] in
private theorem retreat (h : Initial r (scan r (true :: true :: w)).e 2 s) :
    Initial r (scan r w).e 2 (s-1) := by
  obtain ⟨d,hd⟩ := den r w
  have cop : IsCoprime r (1+r+r^3) := ⟨-1-r^2,1,by ring⟩
  obtain ⟨z,hz⟩ := h
  have eq : (1+r+r^3)*(scan r w).e = r^2*(s+r*z-(scan r w).d) := by
    simp only [scan, twist] at hz
    linear_combination hz
  obtain ⟨k,hk⟩ : r^2 ∣ (scan r w).e :=
    cop.pow_left.dvd_of_dvd_mul_left ⟨_,eq⟩
  exact ⟨z-d-(1+r^2)*k,by
    rw [hd] at eq
    linear_combination eq - (r+r^3)*hk⟩

theorem twice (f : Sharp r) (hs : ¬ r ∣ s) (ht : ¬ r ∣ s+1)
    (h : Initial r (scan r w).e 2 s) :
    ∃ v, w = true :: true :: v ∧ Initial r (scan r v).e 2 (s-1) := by
  match w with
  | [] => exact False.elim (absurd (h.lower f (dvd_zero (r^3)) hs) (by decide))
  | false :: _ => exact False.elim (no_reset f hs ht h)
  | true :: v =>
    obtain ⟨t,rfl⟩ := follows f (dvd_trans (dvd_pow_self r (by decide : 2 ≠ 0)) h.dvd)
    exact ⟨t,rfl,retreat h⟩

/-- Two double toggles leave a residue that forces two more double toggles. -/
theorem eight (f : Sharp r) (h : r^3 ∣ (scan r (true :: true :: true :: w)).e) :
    ∃ v, w = true :: true :: true :: true :: true :: v := by
  have h₀ : Initial r (scan r (true :: true :: true :: w)).e 2 0 := by
    simpa [initial_iff] using h
  have h₁ := retreat h₀
  obtain ⟨t,rfl⟩ := follows f ((dvd_pow_self r (by decide : 2 ≠ 0)).trans h₁.dvd)
  have h₂ : Initial r (scan r t).e 2 (-2) := by
    convert retreat h₁ using 1
    ring
  obtain ⟨v,rfl,hv⟩ := twice f (by simpa using f.two)
    (by convert f.negOne using 2; ring) h₂
  have h₃ : Initial r (scan r v).e 2 (-3) := by
    convert hv using 1
    ring
  obtain ⟨u,rfl,_⟩ := twice f (by simpa using f.three)
    (by convert (show ¬ r ∣ -2 by simpa using f.two) using 2; ring) h₃
  exact ⟨u,rfl⟩

theorem double_tip (f : Sharp r) : ¬ r^3 ∣ (scan r [true,true]).e := by
  intro h
  have h₁ : Initial r (scan r [true,true]).e 2 1 := by
    rw [initial_iff]
    simp only [scan, twist]
    stripTerms
  exact absurd (h₁.lower f h f.one) (by decide)

end Jet
end MatrixMortality.Crossed
