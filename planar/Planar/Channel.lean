import Planar.Engrave

/-! # Each ordinary edge consumes exactly one block -/

namespace Planar.Prism.Machine
open Mortality Compiler Tape Sieve
noncomputable section

variable {V : Type} {m : Machine V} {z : Goal V} {i j : V} {n : Nat} {d : Int} {x : R}

private theorem through {t : Int} {k : Nat} (small : -100≤d ∧ d≤100)
    (h : |x|≤100000000) (bit : Bit t) (run : m.Read z n (m.graph.payload i d x t k)) :
    ∃ j, m.graph.edge i j ∧ d=m.graph.label j ∧ m.Read z n (m.graph.state j x) := by
  let g := m.graph
  have split : ∃ l, g.body i d t k=l++[1] :=
    ⟨1 :: (g.links i t k ++ g.lock t k ++ g.test d t k ++ g.test (d+1) t k),
      by simp [Graph.body,Graph.fields,List.append_assoc]⟩
  obtain ⟨l,eq⟩ := split
  have short : (l++[1]).length≤g.reach := by
    rw [← eq,Graph.body,List.length_cons,Graph.length]
    unfold Graph.reach
    omega
  have bound : Every Mild (l++[1]) := by
    rw [← eq]
    exact List.forall_mem_cons.mpr ⟨by unfold Mild; omega,g.mild i d t k small bit⟩
  rw [Graph.payload,show m.graph.body i d t k=l++[1] from eq] at run
  have tiny := g.suffix_small h bit k
  obtain ⟨_,bits,_,next⟩ := run.pass short bound (by decide) (tiny.trans (by norm_num))
  rw [← eq] at bits
  obtain ⟨rfl,j,rfl,edge,label⟩ := g.force bit (List.forall_mem_cons.mp bits).2
  rw [Graph.residue,Int.cast_one,one_mul] at next
  exact ⟨j,edge,label,next⟩

theorem route (small : -100≤d ∧ d≤100) (h : |x|≤100000000)
    (run : m.Read z n (m.graph.state i (d+m.graph.Z*x))) :
    m.Port z n (m.graph.point i (d+m.graph.Z*x)) ∨
    ∃ j, m.graph.edge i j ∧ d=m.graph.label j ∧ ∃ k<n, m.Read z k (m.graph.state j x) := by
  obtain ⟨y,cap,eq⟩ := m.graph.boundary i 0 small h (.inl rfl)
  rw [m.graph.start,eq] at run
  rcases run.corridor cap with gate|⟨k,lt,plain|⟨r,l,paint⟩⟩
  · rw [← eq,← m.graph.start] at gate
    exact .inl gate
  · rw [← eq] at plain
    obtain ⟨j,ok,label,next⟩ := through small h (.inl rfl) plain
    exact .inr ⟨j,ok,label,k,lt,next⟩
  · obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le l
    rw [← eq,m.graph.shift i d x (k := s) (by omega : s+r=m.graph.u.span)] at paint
    obtain ⟨u,tiny,front⟩ := m.graph.boundary i s small h (.inr rfl)
    rw [front] at paint
    have next := paint.brief (l.trans_lt m.graph.bounds.1) tiny
    rw [← front] at next
    obtain ⟨j,ok,label,out⟩ := through small h (.inr rfl) next
    exact .inr ⟨j,ok,label,k,lt,out⟩

theorem write (edge : m.graph.edge i j) (label : d=m.graph.label j)
    (win : m.Win z (m.graph.state j x)) : m.Win z (m.graph.state i (d+m.graph.Z*x)) := by
  let k := m.graph.u.loc j
  let r := m.graph.u.span-k
  have eq : k+r=m.graph.u.span := Nat.add_sub_of_le (m.graph.u.short _)
  have fits : Every Bit (m.graph.body i d 1 k) :=
    List.forall_mem_cons.mpr ⟨.inr rfl,by rw [label]; exact m.graph.fits edge⟩
  have out : m.Win z (m.graph.payload i d x 1 k) := by
    rw [Graph.payload,Graph.residue,Int.cast_one,one_mul]
    exact Win.write fits win
  have first := out.zeros r
  rw [← m.graph.shift i d x eq] at first
  have paint := (Win.paint first).zeros k
  rw [← mul_assoc,← pow_add,← mul_assoc,← pow_add,
    show k+m.graph.reach+r=m.graph.hall by unfold Graph.hall; omega] at paint
  rw [m.graph.start]
  exact paint

end
end Planar.Prism.Machine
