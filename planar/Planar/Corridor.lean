import Planar.Passage

/-! # Locating the unique write in a corridor -/

namespace Planar.Prism.Machine
open Mortality Compiler Tape Sieve
noncomputable section

variable {V : Type} {m : Machine V} {z : Goal V} {n : Nat} {x : R}

private theorem late {k : Nat} (lt : k<m.graph.hall)
    (p : m.Port z n (m.graph.lens.place (grain^k*(1+grain*x)))) : False := by
  have div := (pow_dvd_pow grain lt).trans p.quiet
  rw [pow_succ] at div
  have h := (mul_dvd_mul_iff_left (pow_ne_zero k grain_ne)).mp div
  exact pole_one (grain_dvd.trans ((dvd_add_left (dvd_mul_right _ _)).mp h))

/-- Peel at most span ordinary zeros. A write at any of these offsets
forces the next reach−1 ones; without it the final guard must be read. -/
private theorem advance {j : Nat} (small : |x|≤500) (len : j≤m.graph.u.span)
    (run : m.Read z n (grain^(m.graph.reach+j)*(1+grain*x))) :
    m.Port z n (m.graph.lens.place (grain^(m.graph.reach+j)*(1+grain*x))) ∨
    ∃ k<n, m.Read z k (1+grain*x) ∨
      ∃ r≤j, m.Read z k (grain^r*(1+grain*x)+m.graph.ink) := by
  induction j using Nat.strong_induction_on generalizing n with
  | h j ih =>
    let g := m.graph
    let y := 1+grain*x
    have bound : |y|≤2 := cap_add cap_one (fade small (by norm_num)) (by norm_num)
    have full : |grain^j*y|≤501 := cap_mul (cap_pow _) bound (by norm_num)
    have light := cap_mul (cap_pow (g.reach-1)) full (show (1:R)*501≤2000 by norm_num)
    have eq : grain^(g.reach+j)*y=↑(0:Int)+grain*(grain^(g.reach-1)*(grain^j*y)) := by
      rw [Int.cast_zero,zero_add,pow_add,← mul_assoc grain (grain^(g.reach-1)),← pow_succ',Nat.sub_add_cancel g.bounds.2.1]
      ring
    have starts : m.Read z n (↑(0:Int)+grain*(grain^(g.reach-1)*(grain^j*y))) := eq ▸ run
    rcases starts.inspect (by decide) light with special|⟨_,k,lt,rest⟩|⟨_,k,lt,rest⟩
    · rw [← eq] at special
      exact .inl special
    · cases j with
      | zero =>
        rw [pow_zero,one_mul] at rest
        exact .inr ⟨k,lt,.inl (rest.brief (by change g.reach-1<g.reach; have := g.long; omega) small)⟩
      | succ j =>
        rw [← mul_assoc,← pow_add,show g.reach-1+(j+1)=g.reach+j by have := g.long; omega] at rest
        rcases ih j (by omega) (by omega) rest with p|⟨v,h,ok|⟨r,less,yes⟩⟩
        · exact (late (by unfold Graph.hall; omega) p).elim
        · exact .inr ⟨v,h.trans lt,.inl ok⟩
        · exact .inr ⟨v,h.trans lt,.inr ⟨r,by omega,yes⟩⟩
    · exact .inr ⟨k,lt,.inr ⟨j,le_rfl,rest.paint full⟩⟩

theorem Read.corridor (small : |x|≤500)
    (run : m.Read z n (grain^m.graph.hall*(1+grain*x))) :
    m.Port z n (m.graph.lens.place (grain^m.graph.hall*(1+grain*x))) ∨
    ∃ k<n, m.Read z k (1+grain*x) ∨ ∃ r≤m.graph.u.span,
      m.Read z k (grain^r*(1+grain*x)+m.graph.ink) :=
  advance small le_rfl run

end
end Planar.Prism.Machine
