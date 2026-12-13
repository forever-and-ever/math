import Planar.Shade

/-! # One pattern for all the choices -/

namespace Planar.Prism.Graph
open Mortality Compiler Tape Sieve
noncomputable section

variable {V : Type} (g : Graph V)

private theorem values (f : Int → Int) (b : ∀ r, |f r|≤1) : |g.u.val f|≤2 :=
  digits_bound ((g.u.row_all (fun d => |d|≤1) f).mpr fun r _ _ => b r)

theorem Q_le : |g.Q|≤1 := cap_pow _

theorem U_le : |g.U|≤2 := cap_add cap_one g.Q_le (by norm_num)

theorem ink_small : |g.ink|≤2 := by
  have wall := g.values g.wall (by intro r; unfold wall; split <;> simp)
  have key := g.values g.key (by intro r; unfold key; split <;> simp)
  have note := g.values g.note (by intro r; rw [abs_le]; exact g.note_bound _)
  have paint : |g.paint|≤8 :=
    cap_add wall (cap_mul g.Q_le (cap_sub key
      (cap_mul (cap_mul g.Q_le g.U_le (show (1:R)*2≤2 by norm_num)) note
        (show (2:R)*2≤4 by norm_num)) (show (2:R)+4≤6 by norm_num))
      (show (1:R)*6≤6 by norm_num)) (by norm_num)
  have rest : |g.Z*grain^g.u.span|≤1 := cap_mul (cap_pow _) (cap_pow _) (by norm_num)
  rw [ink,mul_assoc]
  exact cap_mul (cap_pow _) (fade (cap_add paint rest (show (8:R)+1≤9 by norm_num))
    (by norm_num)) (by norm_num)

theorem body_small : |1+grain*g.floor|≤2 := by
  have neg := g.values (fun r => -spot r) (by intro r; unfold spot; split <;> simp)
  have back := g.values g.backing (by intro r; unfold backing; split <;> simp)
  have last : |g.u.val g.backing+grain^g.u.span+g.Q|≤4 :=
    cap_add (cap_add back (cap_pow _) (show (2:R)+1≤3 by norm_num)) g.Q_le (by norm_num)
  have mid : |g.u.val g.backing+g.Q*(g.u.val g.backing+grain^g.u.span+g.Q)|≤6 :=
    cap_add back (cap_mul g.Q_le last (show (1:R)*4≤4 by norm_num)) (by norm_num)
  have h : |g.floor|≤8 :=
    cap_mul g.Q_le (cap_add neg (cap_mul g.Q_le mid (show (1:R)*6≤6 by norm_num))
      (show (2:R)+6≤8 by norm_num)) (by norm_num)
  exact cap_add cap_one (fade h (by norm_num)) (by norm_num)

theorem long : 6≤g.reach := by have := g.width_pos; unfold reach; omega

/-- The alternative zero writes reach−1 ones, then the graph mask. -/
def lens : Lens := ⟨stripe (g.reach-2) g.ink,
  (stripe_bound g.ink_small _).trans (by norm_num)⟩

theorem pen : g.lens.pen=stripe (g.reach-1) g.ink := by
  rw [show g.reach-1=(g.reach-2)+1 by have := g.long; omega,stripe]
  rfl

end
end Planar.Prism.Graph
