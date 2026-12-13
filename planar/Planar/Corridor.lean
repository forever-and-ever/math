import Planar.Straight

/-! # The position of the only guess -/

namespace Planar.Prism
open Mortality Compiler Tape Sieve
noncomputable section
variable {V : Type} {g : Graph V} {m : Machine V} {z : Goal V} {n : Nat} {x y : Int}

namespace Graph

/-- Body after firing t times at position k, with t zero or one. -/
def stroke (g : Graph V) (x y t : Int) (k : Nat) :=
  x+P^k*t*(P*(g.paint+g.Z*P^g.u.span))*y

theorem brushed (g : Graph V) (x y : Int) {k q : Nat} (eq : k+q=g.hall)
    (room : g.reach≤q) :
    SameLine (g.guess.act (integerVector (P^q*x) y))
      (integerVector (P^(q-g.reach)*g.stroke x y 1 k) y) := by
  have dist : q-g.reach+k=g.u.span := by unfold hall at eq; omega
  rw [show P^q*x=P^g.reach*(P^(q-g.reach)*x) by
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le room]]
  have eq' : P^(q-g.reach)*g.stroke x y 1 k=P^(q-g.reach)*x+g.ink*y := by
    unfold stroke ink
    rw [← dist,pow_add]
    ring
  rw [eq']
  exact g.guess_act _ _

theorem leading (unit : ¬P ∣ x) (y t : Int) (k : Nat) : ¬P ∣ g.stroke x y t k := by
  have hit : P ∣ P^k*t*(P*(g.paint+g.Z*P^g.u.span))*y :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _
  exact fun bad => unit ((dvd_add_left hit).mp bad)

end Graph

namespace Machine

/-- A legal halt or a use of an extra matrix, including the header test. -/
def Special (m : Machine V) (z : Goal V) (n : Nat) (x y : Int) :=
  (m.graph.Header z.state x y ∧ SameLine (integerVector x y)
    (m.graph.point z.state z.a z.b)) ∨
  ∃ p ∈ m.ports, m.graph.Header p.src x y ∧ ∃ k<n,
    m.Hit z k ((m.graph.tap p).act (integerVector x y))

private theorem short {q l : Nat} (hx : ¬P ∣ x) (lt : q<l) : ¬P^l ∣ P^q*x := by
  intro hit
  have div := (pow_dvd_pow P lt).trans hit
  rw [pow_succ] at div
  exact hx ((mul_dvd_mul_iff_left (pow_ne_zero _ (by decide : P≠0))).mp div)

private theorem through {k q : Nat} (hx : ¬P ∣ x) (hy : ¬P ∣ y)
    (len : k+q=m.graph.hall) (run : m.Hit z n (integerVector (P^q*x) y)) :
    m.Special z n (P^q*x) y ∨
    ∃ t j, Bit t ∧ j≤m.graph.u.span ∧ ∃ r≤n, (0 < q → r<n) ∧
      m.Hit z r (integerVector (m.graph.stroke x y t j) y) := by
  induction q generalizing k n with
  | zero =>
    refine .inr ⟨0,0,.inl rfl,Nat.zero_le _,n,le_rfl,by omega,?_⟩
    simpa [Graph.stroke] using run
  | succ q ih =>
    rcases run.inspect hy with ended|port|⟨div,r,lt,tail⟩|⟨d,b,div,r,lt,tail⟩
    · exact .inl (.inl ended)
    · exact .inl (.inr port)
    · have space : m.graph.reach≤q+1 := le_of_not_gt fun bad => short hx bad div
      have small : q+1-m.graph.reach≤m.graph.u.span ∧ k≤m.graph.u.span := by
        unfold Graph.hall at len
        omega
      have later := tail.transfer (m.graph.brushed x y len space)
      exact .inr ⟨1,k,.inr rfl,small.2,r,lt.le,fun _ => lt,
        later.zeros (small.1.trans_lt m.graph.bounds.1) (Graph.leading hx _ _ _) hy⟩
    · have eq : d=0 := by
        rcases b with rfl|rfl
        · rfl
        · rw [one_mul] at div
          exact (hy ((dvd_sub_right (dvd_mul_of_dvd_left
            (dvd_pow_self _ (Nat.succ_ne_zero _)) _)).mp div)).elim
      subst d
      rw [pow_succ',mul_assoc] at tail
      rcases ih (k := k+1) (by omega) (tail.transfer (Pipe.zero_delete _ _)) with
        (⟨tag,_⟩|⟨_,_,tag,_⟩)|⟨t,j,h,small,l,le,_,rest⟩
      · exact (short hx (by omega) tag.quiet).elim
      · exact (short hx (by omega) tag.quiet).elim
      · exact .inr ⟨t,j,h,small,l,le.trans lt.le,fun _ => le.trans_lt lt,rest⟩

theorem Hit.corridor (hx : ¬P ∣ x) (hy : ¬P ∣ y)
    (run : m.Hit z n (integerVector (P^m.graph.hall*x) y)) :
    m.Special z n (P^m.graph.hall*x) y ∨
    ∃ t j, Bit t ∧ j≤m.graph.u.span ∧ ∃ r<n,
      m.Hit z r (integerVector (m.graph.stroke x y t j) y) := by
  rcases through hx hy (Nat.zero_add _) run with special|⟨t,j,b,h,r,_,lt,tail⟩
  · exact .inl special
  · have pos := m.graph.bounds.2.1
    exact .inr ⟨t,j,b,h,r,lt (by unfold Graph.hall; omega),tail⟩

theorem Win.corridor {k : Nat} (small : k≤m.graph.u.span)
    (win : m.Win z (integerVector (m.graph.stroke x y 1 k) y)) :
    m.Win z (integerVector (P^m.graph.hall*x) y) := by
  have room : m.graph.reach ≤ m.graph.hall-k := by unfold Graph.hall; omega
  have eq : k+(m.graph.hall-k)=m.graph.hall := by unfold Graph.hall; omega
  rw [show P^m.graph.hall*x=P^k*(P^(m.graph.hall-k)*x) by rw [← mul_assoc,← pow_add,eq]]
  exact zeros k (step guess (win.zeros _) (m.graph.brushed x y eq room))

end Machine
end
end Planar.Prism
