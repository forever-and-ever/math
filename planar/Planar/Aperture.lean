import Planar.FrameCode

/-! # The common gate window -/

namespace Planar.Prism.Graph
open Mortality Compiler Tape Sieve
noncomputable section

variable {V : Type} (g : Graph V)

/-- Location of a gate with zero data. -/
def gate (i : V) := g.lens.place (g.base i)

/-- Physical scale of the register. -/
def K := g.lens.scale*g.gain

theorem hall_pos : 0<g.hall := by unfold hall; have := g.long; omega

theorem gate_low (i : V) : pole ∣ g.gate i :=
  dvd_add g.lens.origin_low (dvd_mul_of_dvd_left
    ((dvd_pow_self _ (show (8:Nat)≠0 by decide)).trans g.lens.scale_low) _)

theorem gate_near (i : V) : |grid*(g.gate i-g.lens.origin)|≤2100 := by
  let t := ratio (1+grain*g.floor) g.clear
  obtain ⟨h,hh⟩ := Nat.exists_eq_succ_of_ne_zero g.hall_pos.ne'
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show g.origin≠0 by unfold origin; omega)
  have a : |t|≤4 := cap_ratio g.body_small g.D_large (by norm_num)
  have b : |grain^h*t+grain^k*grain^(g.u.loc i)|≤5 :=
    cap_add (cap_mul (cap_pow _) a (show (1:R)*4≤4 by norm_num))
      (cap_mul (cap_pow _) (cap_pow _) (show (1:R)*1≤1 by norm_num)) (by norm_num)
  have eq : g.base i=grain*(grain^h*t+grain^k*grain^(g.u.loc i)) := by
    rw [base,carpet,ground,ratio,mark,hh,hk,pow_succ',pow_succ']
    unfold t ratio
    ring
  have tiny : |grid*g.lens.scale*grain|≤420 :=
    (abs_of_pos (mul_pos (mul_pos (by norm_num [grid]) g.lens.scale_pos) grain_pos)).le.trans
      g.lens.narrow
  rw [gate,Lens.place,add_sub_cancel_left,eq,← mul_assoc,← mul_assoc]
  exact cap_mul tiny b (by norm_num)

theorem Z_dark : |grid*g.Z|≤1 := by
  have n : 2≤g.size := by unfold size; have := g.long; unfold hall; omega
  have h := pow_le_pow_of_le_one grain_pos.le grain_le n
  have e := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:R)≤1000000000) grain_pos.le) grain_small 2
  rw [abs_of_pos (mul_pos (by norm_num [grid]) g.Z_pos)]
  norm_num [grid,Z]
  linarith only [e,h]

theorem tight (i : V) {t : R} (small : |t|≤10000) :
    Cell.Tight g.lens (g.gate i+g.Z*t) := by
  rw [Cell.Tight,add_sub_right_comm,mul_add,← mul_assoc _ g.Z]
  exact cap_add (g.gate_near i) (cap_mul g.Z_dark small (show (1:R)*10000≤10000 by norm_num))
    (by norm_num)

theorem admitted {x : R} (h : Cell.Tight g.lens x) : Inside x := by
  have b := abs_le.mp h
  norm_num [grid] at b
  have loc := g.lens.location
  unfold Inside
  constructor <;> linarith only [b.1,b.2,loc.1,loc.2]

/-- The raw scale costs eight of the fourteen places of a digit. Even
after cancelling it, the whole control field must match. -/
theorem special {i : V} {x t : R} (eq : g.lens.place x=g.gate i+g.Z*t) : g.Header i x := by
  have e : g.lens.scale*(x-g.base i)=g.Z*t := by
    unfold gate Lens.place at eq
    linear_combination eq
  have h := (pow_dvd_pow grain g.bounds.2.2.2).trans (show g.Z ∣ g.lens.scale*(x-g.base i) from
    ⟨t,e⟩)
  rw [pow_succ,Lens.scale,show grain=q^8*q^6 from (pow_add q 8 6),
    mul_left_comm ((q^8*q^6)^g.focus) (q^8),mul_assoc (q^8) g.lens.gain] at h
  have nz : q≠0 := ne_of_lt (by linarith only [q_range.2])
  have hit := (mul_dvd_mul_iff_left (pow_ne_zero 8 nz)).mp h
  rw [← pow_add q 8 6] at hit
  exact cancel_unit g.lens.gain_unit ((dvd_mul_right _ _).trans hit)

end
end Planar.Prism.Graph
