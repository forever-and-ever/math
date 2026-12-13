import Planar.Straight

/-! # Forcing a whole run of ones -/

namespace Planar.Prism.Machine
open Mortality Compiler Tape Sieve
noncomputable section

variable {V : Type} {m : Machine V} {z : Goal V} {n k : Nat} {x : R}

theorem Read.stripe (h : |x|≤1000) (run : m.Read z n (Sieve.stripe k x)) : m.Read z n x := by
  have small (j : Nat) : |Sieve.stripe j x|≤1000 := by
    induction j with
    | zero => exact h
    | succ j ih => exact cap_add cap_one (fade ih (by norm_num)) (by norm_num)
  induction k with
  | zero => exact run
  | succ k ih =>
    have eq : Sieve.stripe (k+1) x=((1:Int):R)+grain*Sieve.stripe k x := by
      rw [Sieve.stripe,Int.cast_one]
    rw [eq] at run
    rcases run.inspect (by decide) ((small k).trans (by norm_num)) with
      gate|⟨_,_,lt,rest⟩|⟨bad,_⟩
    · have hit := (dvd_pow_self _ m.graph.hall_pos.ne').trans gate.quiet
      rw [Int.cast_one] at hit
      exact (pole_one (grain_dvd.trans ((dvd_add_left (dvd_mul_right _ _)).mp hit))).elim
    · exact ih (rest.weaken lt.le)
    · contradiction

theorem Win.stripe (k : Nat) (win : m.Win z x) : m.Win z (Sieve.stripe k x) := by
  induction k with
  | zero => exact win
  | succ k ih =>
    simpa only [Sieve.stripe,Int.cast_one] using bit (.inr (rfl : (1:Int)=1)) ih

private theorem lift (g : Graph V) (x : R) (j : Nat) :
    grain^j*x+Sieve.stripe j g.ink=Sieve.stripe j (x+g.ink) := by
  induction j with
  | zero => simp [Sieve.stripe]
  | succ j ih => rw [Sieve.stripe,Sieve.stripe,← ih,pow_succ']; ring

theorem Win.paint (win : m.Win z (x+m.graph.ink)) :
    m.Win z (grain^m.graph.reach*x) := by
  have pos := m.graph.long
  have hit := win.stripe (m.graph.reach-1)
  rw [← lift m.graph,← m.graph.pen] at hit
  have painted := mark hit
  rwa [← mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega)] at painted

theorem Read.paint (small : |x|≤501)
    (run : m.Read z n (grain^(m.graph.reach-1)*x+m.graph.lens.pen)) :
    m.Read z n (x+m.graph.ink) := by
  rw [m.graph.pen,lift m.graph] at run
  exact run.stripe (cap_add small m.graph.ink_small (by norm_num))

theorem Read.brief (len : k<m.graph.reach) (small : |x|≤500)
    (run : m.Read z n (grain^k*(1+grain*x))) : m.Read z n (1+grain*x) := by
  have powers (l : Nat) : pack (List.replicate l 0++[1]) x 0=grain^l*(1+grain*x) := by
    induction l with
    | zero => simp [pack]
    | succ l ih =>
      rw [List.replicate_succ,List.cons_append,pack,ih,pow_succ']
      simp [mul_assoc]
  let body := List.replicate k (0:Int)
  have limit : (body++[1]).length ≤ m.graph.reach := by simp [body]; omega
  have fields : Every Mild (body++[1]) := by
    intro d hd
    simp [body,List.mem_replicate] at hd
    unfold Mild
    omega
  rw [← powers k] at run
  exact (run.pass limit fields (by decide) (by simpa using small)).2.2.1

end
end Planar.Prism.Machine
