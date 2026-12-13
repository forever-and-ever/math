import Planar.Census
import Planar.Splits

/-! # Only the two exact divisions reach the payment state. -/

namespace Planar.Sieve.Calendar

theorem classify {z : R} {h a b d : Int} {x : Live} (hz : (z : Rat)≠0) (law : Follows z h x)
    (pos : 0<h) (clock : h%82=41) (pa : 4*h<a) (big : 4*h<b)
    (kind : (a%82=8 ∧ b%82=4 ∧ d=1) ∨ (a%82=50 ∧ b%82=44 ∧ d= -1))
    (hit : x .reflection ((z : Rat)^a*d) (1+(z : Rat)^(a+b))) : Landings z x a b := by
  have mem : Node.root (a%82) (b%82) d ∈ roots := by
    rcases kind with ⟨l,r,e⟩|⟨l,r,e⟩ <;> simp [roots,l,r,e]
  exact Node.discharge hz law ⟨_,mem,Node.start pos clock pa big hit⟩ replay_tree

end Planar.Sieve.Calendar
