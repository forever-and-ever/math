import MatrixMortality.Pendulum.Blade
import MatrixMortality.Pendulum.Motion
import MatrixMortality.Pendulum.Coins

/-!
# Translations with both radix parameters inverted

The opposing affine slopes occur on the four-score passage and its
extension. Their commutator is a translation. Conjugation and Bézout
supply division by the product of the two clock parameters.
-/

namespace MatrixMortality.Echo
open scoped Matrix

/-- Translations by both d and −d. -/
def Slide {α : Type*} (f : α → Plane) (d : ℚ) :=
  Motion f 1 d ∧ Motion f 1 (-d)

namespace Slide
variable {α : Type*} {f : α → Plane} {x y : ℚ}

theorem add (a : Slide f x) (b : Slide f y) : Slide f (x+y) :=
  ⟨a.1.add b.1,by rw [neg_add]; exact a.2.add b.2⟩

theorem times (a : Slide f x) (i : ℤ) : Slide f (i*x) := by
  obtain ⟨n,rfl|rfl⟩ := Int.eq_nat_or_neg i
  · exact ⟨by simpa using a.1.multiple n,by simpa using a.2.multiple n⟩
  · exact ⟨by simpa using a.2.multiple n,by simpa using a.1.multiple n⟩

theorem conjugate {a b : ℚ} (move : Motion f a b) (inverse : Motion f a⁻¹ (-a⁻¹*b))
    (nz : a≠0) (s : Slide f x) : Slide f (a*x) :=
  ⟨move.conjugate inverse nz s.1,by simpa using move.conjugate inverse nz s.2⟩

end Slide

namespace Beacon
variable (p : Beacon) {α : Type*} {f : α → Plane}

private theorem divide {g : ℕ} (pos : 0<g) {b : ℚ} (move : Motion f (-p.r^g) b)
    (inverse : Motion f (-p.r^g)⁻¹ (-(-p.r^g)⁻¹*b)) {x : ℚ} (s : Slide f x) :
    Slide f (x/p.mint) := by
  have nz := neg_ne_zero.mpr (pow_ne_zero g p.nonzero)
  have up := Slide.conjugate move inverse nz s
  have undo : Motion f ((-p.r^g)⁻¹)⁻¹ (-((-p.r^g)⁻¹)⁻¹*(-(-p.r^g)⁻¹*b)) := by
    rw [inv_inv,show - -p.r^g*(-(-p.r^g)⁻¹*b)=b by
      rw [← mul_assoc,neg_mul_neg,mul_inv_cancel₀ nz,one_mul]]
    exact move
  have down := Slide.conjugate inverse undo (inv_ne_zero nz) s
  have cp : IsCoprime ((p.scale.p^g)^2) ((p.scale.q^g)^2) :=
    (p.scale.coprime.pow_left.pow_right).pow_left.pow_right
  obtain ⟨u,v,h⟩ := cp
  have integer : ((u:ℚ)*((p.scale.p:ℚ)^g)^2+(v:ℚ)*((p.scale.q:ℚ)^g)^2)=1 := by
    exact_mod_cast h
  have m : (p.mint:ℚ)≠0 := by exact_mod_cast p.mint_pos.ne'
  have gen : Slide f (x/(p.mint:ℚ)^g) := by
    have lp : (p.scale.p:ℚ)≠0 := by
      exact_mod_cast (show p.scale.p≠0 by have := p.scale.pos; unfold Scale.p; omega)
    have lq : (p.scale.q:ℚ)≠0 := by exact_mod_cast p.scale.pos.ne'
    convert (up.times (-u)).add (down.times (-v)) using 1
    rw [r,Scale.r,mint,Int.cast_mul,div_pow,mul_pow]
    push_cast
    field_simp
    linear_combination -x*integer
  convert gen.times (p.mint^(g-1)) using 1
  rw [Int.cast_pow,show g=g-1+1 from (Nat.sub_add_cancel pos).symm]
  rw [Nat.add_sub_cancel,pow_succ]
  field_simp

/-- A negative dilation and a nontrivial translation imply a full
nonzero ideal of translations. -/
theorem coin_shifts {g : ℕ} (pos : 0<g) {b : ℚ} (move : Motion f (-p.r^g) b)
    (inverse : Motion f (-p.r^g)⁻¹ (-(-p.r^g)⁻¹*b))
    {x : ℚ} (nz : x≠0) (s : Slide f x) :
    ∃ d : p.coins, d≠0 ∧ ∀ i : p.coins, Motion f 1 ((d:ℚ)*i) := by
  have atInt : Slide f (x.num:ℚ) := by
    rw [← Rat.mul_den_eq_num,mul_comm]
    simpa using s.times x.den
  have powers (n : ℕ) : Slide f ((x.num:ℚ)/(p.mint:ℚ)^n) := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [pow_succ,← div_div]
      exact p.divide pos move inverse ih
  refine ⟨x.num,Int.cast_ne_zero.mpr (by simpa using nz),fun i => ?_⟩
  obtain ⟨n,a,h⟩ := i.property
  have high := (powers n).times a
  have denom : (p.mint:ℚ)≠0 := by exact_mod_cast p.mint_pos.ne'
  convert high.1 using 1
  simp only [← h]
  push_cast
  field_simp

namespace Seed
variable {p} (v : Seed p)

theorem swing (n : ℕ) :
    Motion v.moves (-(p.r^v.excess/p.r^(p.stride*n))) (1+v.X⁻¹) := by
  obtain ⟨bill,quiet,rate⟩ := p.coast_append v.pivot n
  have nz : v.X≠0 := pow_ne_zero _ p.nonzero
  have cash := v.m_ne
  refine Plays.cancel (r := -v.X*v.m) ?_ (mul_ne_zero (neg_ne_zero.mpr nz) cash)
  have go := v.play (v.pivot_entry.append (p.coast n))
  rw [blade,bill,quiet,rate,v.pivot_toll,v.pivot_charge,v.pivot_ratio] at go
  convert go using 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

theorem shifts :
    ∃ d : p.coins, d≠0 ∧ ∀ i : p.coins, Motion v.moves 1 ((d:ℚ)*i) := by
  let g := v.excess
  have pos : 0<g := v.excess_pos
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_lt
    (show g<p.stride*(g+1) from
      Nat.lt_of_succ_le (le_mul_of_one_le_left (Nat.zero_le _) p.stride_pos))
  have rise : Motion v.moves (-p.r^g) (1+v.X⁻¹) := by simpa [g] using v.swing 0
  have fall : Motion v.moves (-(p.r^(k+1))⁻¹) (1+v.X⁻¹) := by
    have := p.nonzero
    convert v.swing (g+1) using 1
    rw [hk,add_assoc,pow_add p.r g]
    unfold g
    field_simp
  have high : 1<p.r^g := one_lt_pow₀ p.above pos.ne'
  have low : (p.r^(k+1))⁻¹<1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ p.above (by omega))
  have rneg : -p.r^g<0 := neg_neg_of_pos (pow_pos p.positive _)
  have fneg : -(p.r^(k+1))⁻¹<0 := neg_neg_of_pos (inv_pos.mpr (pow_pos p.positive _))
  have loop : (-p.r^g)^(2*(k+1)) * (-(p.r^(k+1))⁻¹)^(2*g)=1 := by
    rw [neg_pow_of_even _ (by omega : 2*(k+1)%2=0),
      neg_pow_of_even _ (by omega : 2*g%2=0),inv_pow,← pow_mul,← pow_mul,
      show g*(2*(k+1))=(k+1)*(2*g) by ring,mul_inv_cancel₀ (pow_ne_zero _ p.nonzero)]
  have up := rise.undo rneg fall (by omega) loop
  have down := fall.undo fneg rise (by omega) (by rw [mul_comm]; exact loop :
      (-(p.r^(k+1))⁻¹)^(2*g)*(-p.r^g)^(2*(k+1))=1)
  have forward := rise.cross fall up down rneg.ne fneg.ne
  have back := fall.cross rise down up fneg.ne rneg.ne
  have intercept : 0<1+v.X⁻¹ := add_pos one_pos (inv_pos.mpr (pow_pos p.positive _))
  refine p.coin_shifts pos rise up (mul_ne_zero (sub_ne_zero.mpr (by linarith))
    intercept.ne') ⟨forward,?_⟩
  rw [← neg_mul,neg_sub]
  exact back

end Seed
end Beacon
end MatrixMortality.Echo
