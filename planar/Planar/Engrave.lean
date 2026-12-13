import Planar.Corridor

/-!
# Reading a complete block

Write a = d b + Z r. In the periodic coordinate system a valid
guess turns the body into bit deletions and restores exactly r/b
at the following corridor.
-/

namespace Planar.Prism.Graph
open Mortality Compiler Tape Sieve
noncomputable section
variable {V : Type} (g : Graph V)

/-- The integer in the top coordinate just after the corridor. -/
def payload (i : V) (d r b t : Int) (k : Nat) :=
  pack (g.body i d t k) (g.num (t*g.mark k) r b) (g.D*b)

theorem identity (i : V) (d r b t : Int) {k : Nat} (small : k≤g.u.span) :
    P^g.hall*g.payload i d r b t k =
      g.num (g.mark (g.u.loc i)) (d*b+g.Z*r) b+P^g.reach*t*P^k*g.ink*(g.D*b) := by
  have span : P^g.hall*P^(g.body i d t k).length=g.Z := by rw [← pow_add,body_length,Z]
  rw [payload,pack,mul_add,← mul_assoc,← mul_assoc (P^g.hall) (P^(g.body i d t k).length),span]
  rw [show P^g.hall*digits (g.body i d t k) =
      g.ground+g.mark (g.u.loc i)+g.gain*d+P^g.reach*t*P^k*g.ink-g.Z*(t*g.mark k) from
    eq_sub_of_add_eq (g.etch i d t small)]
  unfold num D
  ring

theorem start (i : V) (d r b : Int) :
    g.num (g.mark (g.u.loc i)) (d*b+g.Z*r) b=P^g.hall*g.payload i d r b 0 0 := by
  simpa only [mul_zero,zero_mul,add_zero] using
    (g.identity i d r b 0 (Nat.zero_le _)).symm

theorem stroke_eq (i : V) (d r b t : Int) {k : Nat} (small : k≤g.u.span) :
    g.stroke (g.payload i d r b 0 0) (g.D*b) t k = g.payload i d r b t k := by
  refine mul_left_cancel₀ (pow_ne_zero g.hall (by decide : P≠0)) ?_
  rw [identity _ _ _ _ _ _ small,start,stroke,mul_add]
  unfold hall ink
  rw [pow_add]
  ring

theorem initial (i : V) (d r : Int) {b : Int} (unit : ¬P ∣ b) :
    ¬P ∣ g.payload i d r b 0 0 := by
  rw [payload,body,packed,one_mul]
  exact fun h => mul_unit g.clear unit ((dvd_add_left (dvd_mul_right _ _)).mp h)

theorem read {m : Machine V} {z : Goal V} {n : Nat} {i : V} {d r b t : Int} {k : Nat}
    (small : -100≤d ∧ d≤100) (unit : ¬P ∣ b) (bit : Bit t)
    (run : m.Hit z n (integerVector (m.graph.payload i d r b t k) (m.graph.D*b))) :
    ∃ j, m.graph.edge i j ∧ d=m.graph.label j ∧ m.Hit z n (m.graph.point j r b) := by
  let a := m.graph
  have suffix : ∃ l, a.body i d t k=l++[1] :=
    ⟨1 :: (a.links i t k ++ a.lock t k ++ a.test d t k ++ a.test (d+1) t k),
      by simp [body,fields,List.append_assoc]⟩
  obtain ⟨l,eq⟩ := suffix
  have short : (l++[1]).length≤m.graph.reach := by
    rw [← eq,body,List.length_cons,length]
    change 4*a.u.width+1+1≤a.reach
    unfold reach; omega
  have bound : Every Mild (l++[1]) := by
    rw [← eq]
    exact List.forall_mem_cons.mpr ⟨by unfold Mild; omega,a.mild i d t k small bit⟩
  rw [payload,show m.graph.body i d t k=l++[1] from eq] at run
  obtain ⟨bits,next⟩ := run.pass short bound (mul_unit m.graph.clear unit)
  rw [← eq] at bits
  obtain ⟨rfl,j,rfl,edge,label⟩ := a.force bit (List.forall_mem_cons.mp bits).2
  rw [one_mul] at next
  exact ⟨j,edge,label,next⟩

theorem write {i j : V} (ok : g.edge i j) :
    Every Bit (g.body i (g.label j) 1 (g.u.loc j)) :=
  List.forall_mem_cons.mpr ⟨.inr rfl,g.fits ok⟩

end
end Planar.Prism.Graph
