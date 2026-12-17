import Planar.RelayCarpet

/-!
# Price of the periodic background and compulsory writes
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)
open MatrixMortality ReturnHinge

noncomputable section
open Classical

variable {g : Scale} {target : ℕ}

namespace Angles

variable (c : Angles g target)

theorem cloth_starts : ∃ t, c.cloth = 0::1::t := by
  obtain ⟨w,eq⟩ := Nat.exists_eq_succ_of_ne_zero c.width_up.ne'
  rw [cloth,eq,carpet,Gird.succ,Window.display,Gird.cell,c.layout_start,Function.comp_apply,
    c.origin_black]
  exact ⟨_,rfl⟩

theorem on_grid {z : ℤ} (pos : 0 < z) (hi : z ≤ c.width) :
    c.layout z = .frame ↔ z = c.width := by
  constructor
  · intro start
    obtain ⟨_,t,eq⟩ := c.layout_frame.mp start
    have gap := c.width_pos
    have exactly : t = 1 := by
      by_contra bad
      rcases lt_or_gt_of_ne bad with low|high
      · have := mul_le_mul_of_nonneg_right (show t ≤ 0 by omega) gap.le
        rw [zero_mul] at this
        omega
      · have := mul_le_mul_of_nonneg_right (show 2 ≤ t by omega) gap.le
        omega
    rw [eq,exactly,one_mul]
  · exact fun eq => eq.symm ▸ c.at_width

theorem first_duty (R : ℚ) : portion R c.layout.duty 1 c.width.toNat = R^c.width := by
  have support : Weigh R (fun i => lamp (i = c.width)) (R^c.width) := Weigh.lamp_at _ _
  refine (portion.congr _ _ _ _ _ ?_).trans (portion.total _ _ _ support ?_)
  · intro i lo hi
    have iff := c.on_grid (z := i) (by omega) (by have := c.width_cast; omega)
    simp only [Gird.duty,iff]
  · intro i hit
    have same : i = c.width := of_not_not fun bad => hit (lamp.dark bad)
    have w := c.width_cast
    have large := c.width_pos
    omega

theorem duty_step {R : ℚ} (nz : R ≠ 0) (n : ℕ) :
    portion R c.layout.duty (1+c.width) n = R^c.width * portion R c.layout.duty 1 n := by
  rw [portion,portion,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have pos : 0 < 1+(i:ℤ)+c.width := by have := c.width_pos; omega
  have same : c.layout (1+(i:ℤ)+c.width) = c.layout (1+(i:ℤ)) := by
    simpa using c.layout_repeats (z := 1+(i:ℤ)) (t := 1)
      (by omega) (by simpa using pos.ne')
  rw [show 1+c.width+i = 1+(i:ℤ)+c.width by omega,Gird.duty,same,Gird.duty,
    zpow_add₀ nz,mul_comm (R^_),mul_assoc]

end Angles

namespace Mounted

variable {m : Rig} {c : Angles g target} (a : Mounted c m)
include a

theorem cloth_len : c.cloth.length = m.plate.frame := by
  have len := c.layout.length (bare ∘ c.background) 0 (c.baseAt 1)
  rw [c.cut_zero,zero_add,zero_add,a.finish_cut (by decide),mul_one] at len
  simp only [Angles.baseAt,mul_one] at len
  rw [Angles.cloth,List.length_append,Angles.carpet,List.length_singleton]
  omega

theorem bed (equal : m.plate.bed = pack m.q c.cloth 0) (n : ℕ) :
    c.layout.price m (bare ∘ c.background) 0 (c.baseAt n) =
      Ledger.repeatAt m m.plate.bed n := by
  rw [Gird.price,c.cut_zero,zpow_zero,one_mul,← Angles.carpet]
  induction n with
  | zero => simp [Angles.baseAt,Angles.carpet,Gird.nil,Window.display,pack,Ledger.repeatAt]
  | succ n ih =>
    rw [Ledger.repeatAt]
    by_cases pos : 0 < n
    · rw [c.carpet_grow pos,pack_append,Tile.extend,a.cloth_len,ih,← equal]
    · have zero : n = 0 := by omega
      subst n
      rw [Ledger.repeatAt,mul_zero,add_zero,equal,Angles.cloth,pack_append]
      simp [Angles.baseAt,pack]

theorem duties (n : ℕ) :
    portion m.block c.layout.duty 1 (c.baseAt n) = Ledger.duties m n := by
  induction n with
  | zero => simp [Angles.baseAt,portion.zero,Ledger.duties,Ledger.repeatAt]
  | succ n ih =>
    have len : c.baseAt (n+1) = c.width.toNat + c.baseAt n := by
      simp [Angles.baseAt,Nat.mul_succ,add_comm]
    rw [len,portion.append,c.first_duty,c.width_cast,c.duty_step m.block_ne,
      a.vertical,ih,Ledger.duties,Ledger.repeatAt]

end Mounted

end

end Planar.Relay
