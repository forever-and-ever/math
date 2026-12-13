import Planar.Words

/-! # Forced passages between corridors -/

namespace Planar.Prism
open Mortality Compiler Tape Sieve
noncomputable section
variable {V : Type} {m : Machine V} {z : Goal V} {n : Nat} {x y u : Int}

/-- Concatenate a finite prefix with a homogeneous stream. -/
def pack (l : List Int) (x y : Int) := digits l*y+P^l.length*x

theorem packed (d : Int) (l : List Int) (x y : Int) :
    pack (d::l) x y=d*y+P*pack l x y := by
  rw [pack,pack,digits,List.length_cons,pow_succ']
  ring

theorem bare (x y : Int) : pack [] x y=x := by simp [pack,digits]

theorem low {d : Int} (a : -201≤d ∧ d≤201) (hy : ¬P ∣ y) (h : P ∣ d*y+P*x) : d=0 := by
  have div := (dvd_add_left (dvd_mul_right _ x)).mp h
  obtain ⟨i,e⟩ := (codingPrime_isPrime.int_dvd_mul div).resolve_right hy
  have : d=51859*i := e
  omega

theorem visible {l : List Int} (bound : Every Mild (l++[1])) (hy : ¬P ∣ y) (x : Int) :
    ¬P^(l++[1]).length ∣ pack (l++[1]) x y := by
  induction l with
  | nil =>
    rw [List.nil_append,List.length_cons,List.length_nil,pow_one,packed,one_mul]
    exact fun h => hy ((dvd_add_left (dvd_mul_right _ _)).mp h)
  | cons d l ih =>
    rw [List.cons_append,List.length_cons,pow_succ',packed]
    intro div
    have head := low (d := d) (by have h := bound d (List.mem_cons_self ..); unfold Mild at h; omega) hy ((dvd_mul_right _ _).trans div)
    rw [head,zero_mul,zero_add] at div
    exact ih (fun _ h => bound _ (List.mem_cons_of_mem _ h))
      ((mul_dvd_mul_iff_left (by decide : P≠0)).mp div)

namespace Machine

theorem Hit.weaken {w : Vec2} {k : Nat} (run : m.Hit z k w) (le : k≤n) : m.Hit z n w := by
  cases run with
  | done line => exact .done line
  | step mem lt tail => exact .step mem (lt.trans_le le) tail

theorem Hit.ordinary {d : Int} (small : Mild d) (hy : ¬P ∣ y)
    (no : ¬P^m.graph.reach ∣ d*y+P*x) (run : m.Hit z n (integerVector (d*y+P*x) y)) :
    Bit d ∧ ∃ k<n, m.Hit z k (integerVector x y) := by
  have cannot {i : V} (tag : m.graph.Header i (d*y+P*x) y) : False :=
    no ((pow_dvd_pow P (show m.graph.reach ≤ m.graph.hall from Nat.le_add_right ..)).trans tag.quiet)
  rcases run.inspect hy with ⟨tag,_⟩|⟨_,_,tag,_⟩|⟨hit,_⟩|⟨e,b,div,k,lt,tail⟩
  · exact (cannot tag).elim
  · exact (cannot tag).elim
  · exact (no hit).elim
  have same : d-e=0 := low (by unfold Bit at b; unfold Mild at small; omega) hy
    (x := x) (by rw [show (d-e)*y+P*x=d*y+P*x-e*y by ring]; exact div)
  obtain rfl := sub_eq_zero.mp same
  exact ⟨b,k,lt,tail.transfer (Pipe.delete _ _ _)⟩

theorem Hit.zeros {q : Nat} (small : q < m.graph.reach) (hx : ¬P ∣ x) (hy : ¬P ∣ y)
    (run : m.Hit z n (integerVector (P^q*x) y)) : m.Hit z n (integerVector x y) := by
  induction q with
  | zero => simpa using run
  | succ q ih =>
    have no : ¬P^m.graph.reach ∣ P^(q+1)*x := by
      intro bad
      have div := (pow_dvd_pow P small).trans bad
      rw [pow_succ P (q+1)] at div
      exact hx ((mul_dvd_mul_iff_left (pow_ne_zero _ (by decide : P≠0))).mp div)
    have eq : P^(q+1)*x=0*y+P*(P^q*x) := by rw [pow_succ',zero_mul,zero_add,mul_assoc]
    rw [eq] at no run
    obtain ⟨_,_,lt,tail⟩ := run.ordinary (by unfold Mild; omega) hy no
    exact ih (by omega) (tail.weaken lt.le)

theorem Hit.pass {l : List Int} (small : (l++[1]).length≤m.graph.reach)
    (bound : Every Mild (l++[1])) (hy : ¬P ∣ y)
    (run : m.Hit z n (integerVector (pack (l++[1]) x y) y)) :
    Every Bit (l++[1]) ∧ m.Hit z n (integerVector x y) := by
  induction l with
  | nil =>
    rw [List.nil_append,packed,bare] at run
    obtain ⟨b,_,lt,tail⟩ := run.ordinary (by unfold Mild; omega) hy (by
      rw [one_mul]
      exact fun h => hy ((dvd_add_left (dvd_mul_right _ _)).mp
        ((dvd_pow_self _ m.graph.bounds.2.1.ne').trans h)))
    exact ⟨by simpa [Every] using b,tail.weaken lt.le⟩
  | cons d l ih =>
    have no := mt (dvd_trans (pow_dvd_pow P small)) (visible bound hy x)
    rw [List.cons_append,packed] at run no
    obtain ⟨b,_,lt,tail⟩ := run.ordinary (bound _ (List.mem_cons_self ..)) hy no
    obtain ⟨bits,rest⟩ := ih (by rw [List.cons_append,List.length_cons] at small; omega)
      (fun _ h => bound _ (List.mem_cons_of_mem _ h)) (tail.weaken lt.le)
    exact ⟨List.forall_mem_cons.mpr ⟨b,bits⟩,rest⟩

theorem Win.zeros (q : Nat) (run : m.Win z (integerVector x y)) :
    m.Win z (integerVector (P^q*x) y) := by
  induction q with
  | zero => simpa
  | succ q ih =>
    rw [pow_succ',mul_assoc]
    exact step (bit (.inl rfl)) ih (Pipe.zero_delete _ _)

theorem Win.write {l : List Int} (bits : Every Bit l) (run : m.Win z (integerVector x y)) :
    m.Win z (integerVector (pack l x y) y) := by
  induction l with
  | nil => rwa [bare]
  | cons d l ih =>
    rw [packed]
    exact step (bit (bits _ (List.mem_cons_self ..)))
      (ih fun _ h => bits _ (List.mem_cons_of_mem _ h)) (Pipe.delete _ _ _)

end Machine
end
end Planar.Prism
