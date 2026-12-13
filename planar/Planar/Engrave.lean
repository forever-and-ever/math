import Planar.Corridor

/-! # One complete bit block -/

namespace Planar.Prism.Graph
open Mortality Compiler Tape Sieve
noncomputable section

variable {V : Type} (g : Graph V)

/-- Next block, with a possible memory mark. -/
def residue (x : R) (t : Int) (k : Nat) := g.carpet+t*g.mark k+g.gain*x

/-- Body following an optional write. -/
def payload (i : V) (d : Int) (x : R) (t : Int) (k : Nat) :=
  pack (g.body i d t k) (g.residue x t k) 0

theorem identity (i : V) (d : Int) (x : R) (t : Int) {k : Nat} (small : k≤g.u.span) :
    grain^g.hall*g.payload i d x t k =
      g.state i (d+g.Z*x)+grain^g.reach*t*grain^k*g.ink := by
  have span : grain^g.hall*grain^(g.body i d t k).length=g.Z := by rw [← pow_add,body_length,Z]
  rw [payload,packed,mul_add,← mul_assoc _ (grain^(g.body i d t k).length),span]
  unfold state base residue
  linear_combination g.etch i d t small-g.carpet_eq

theorem start (i : V) (d : Int) (x : R) :
    g.state i (d+g.Z*x)=grain^g.hall*g.payload i d x 0 0 := by
  simpa only [Int.cast_zero,mul_zero,zero_mul,add_zero] using
    (g.identity i d x 0 (Nat.zero_le _)).symm

theorem shift (i : V) (d : Int) (x : R) {k r : Nat} (eq : k+r=g.u.span) :
    grain^r*g.payload i d x 0 0+g.ink=grain^r*g.payload i d x 1 k := by
  have hit := g.identity i d x 1 (k := k) (by omega)
  rw [g.start,Int.cast_one,mul_one,hall,← eq,pow_add,pow_add] at hit
  refine mul_left_cancel₀ (pow_ne_zero (g.reach+k) grain_ne) ?_
  rw [pow_add]
  linear_combination -hit

theorem suffix_small {x : R} (h : |x|≤100000000) {t : Int} (b : Bit t) (k : Nat) :
    |g.residue x t k|≤50 := by
  have carpet : |g.carpet|≤4 :=
    cap_ratio (cap_mul (cap_pow _) g.body_small (show (1:R)*2≤2 by norm_num)) g.D_large (by norm_num)
  have mem : |(t:R)*g.mark k|≤1 := by
    rcases b with rfl|rfl
    · simp
    · rw [Int.cast_one,one_mul]
      exact cap_mul (cap_pow _) (cap_pow _) (by norm_num)
  have data : |g.gain*x|≤1 := by
    rw [gain,mul_assoc]
    exact damp g.focus_pos (cap_mul g.U_le h (show (2:R)*100000000≤200000000 by norm_num)) (by norm_num)
  exact cap_add (cap_add carpet mem (show (4:R)+1≤5 by norm_num)) data (by norm_num)

theorem boundary (i : V) {d : Int} {x : R} {t : Int} (k : Nat)
    (small : -100≤d ∧ d≤100) (h : |x|≤100000000) (b : Bit t) :
    ∃ y, |y|≤500 ∧ g.payload i d x t k=1+grain*y := by
  have v := (g.suffix_small h b k).trans (by norm_num : (50:R)≤500)
  exact ⟨_,pack_bound (c := 0) (g.mild i d t k small b) (by decide) v (by norm_num),
    by rw [payload,body,pack,add_zero,Int.cast_one]⟩

end
end Planar.Prism.Graph
