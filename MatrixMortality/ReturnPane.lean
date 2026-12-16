import MatrixMortality.ReturnBlend

/-!
# Uniform budgets for the preimage calculations

Every operation costs one level. The height of each expression tree,
not the length of the prospective witness, sets its comparison budget.
-/

namespace MatrixMortality.ReturnHinge

open ReturnSpelling

/-- Successive joint size caps. -/
def mass (B : ℕ) : ℕ → ℕ
  | 0 => B+1024
  | n+1 => (mass B n+1)^2*(drain 37+4)

theorem mass_double (B n : ℕ) : 2*mass B n ≤ mass B (n+1) := by
  rw [mass]
  have a : mass B n ≤ (mass B n+1)^2 := by rw [sq,Nat.mul_add]; omega
  rw [Nat.mul_add]
  omega

theorem mass_mono (B : ℕ) : Monotone (mass B) := by
  refine monotone_nat_of_le_succ ?_
  intro n
  have bound := mass_double B n
  omega

/-- A short film with its budget given by expression depth. -/
def Pane {q : ℚ} (s : Place q) (B h n : ℕ) (x : ℚ) (p : Jet) := Film s (mass B h) n x p

namespace Pane

variable {q x y : ℚ} {s : Place q} {m n B C h k : ℕ} {p r : Jet}

theorem start (f : Film s C n x p) (le : C ≤ B+1024) : Pane s B 0 n x p := f.relax le

theorem film (f : Pane s B h n x p) : Film s (mass B h) n x p := f

theorem next (f : Pane s B h n x p) (le : h ≤ k) : Pane s B k n x p :=
  f.film.relax (mass_mono B le)

theorem change (f : Pane s B h n x p) (eq : ∀ i : Fin n, p i = r i) : Pane s B h n x r :=
  f.film.change (fun i hi => eq ⟨i,hi⟩)

theorem lower (f : Pane s B h n x p) (small : |q| ≤ 1/2) (le : m ≤ n) :
    Pane s B (h+1) m x p := (f.film.lower small le).relax (mass_double _ _)

theorem shift (f : Pane s B h n x p) (small : |q| ≤ 1/2) (l : ℕ) (le : m ≤ l+n) :
    Pane s B (h+1) m (q^l*x) (delay l p) :=
  (f.film.shift small l le).relax (mass_double _ _)

theorem remove (f : Pane s B h (m+n) (q^m*x) p) (hq : q ≠ 0)
    (lead : ∀ j : Fin m, p j = 0) : Pane s B h n x (fun i => p (m+i)) :=
  f.film.remove hq (fun j hj => lead ⟨j,hj⟩)

private theorem sum_bound (B h k : ℕ) : mass B h + mass B k ≤ mass B (max h k + 1) := by
  have left := mass_mono B (le_max_left h k)
  have right := mass_mono B (le_max_right h k)
  exact le_trans (by omega) (mass_double B (max h k))

theorem add (a : Pane s B h n x p) (b : Pane s B k n y r) :
    Pane s B (max h k + 1) n (x+y) (fun i => p i+r i) :=
  (a.film.add b.film).relax (sum_bound _ _ _)

theorem sub (a : Pane s B h n x p) (b : Pane s B k n y r) :
    Pane s B (max h k + 1) n (x-y) (fun i => p i-r i) :=
  (a.film.sub b.film).relax (sum_bound _ _ _)

theorem mul (a : Pane s B h n x p) (b : Pane s B k n y r) (small : |q| ≤ 1/2)
    (size : n ≤ 37) : Pane s B (max h k + 1) n (x*y) (blend p r) := by
  refine (a.film.mul b.film small).relax ?_
  rw [mass,sq]
  have prior := mass_mono B
  have le : drain n ≤ drain 37 := by
    have mono : Monotone drain := by
      refine monotone_nat_of_le_succ ?_
      intro i
      rw [drain]
      omega
    exact mono size
  exact Nat.mul_le_mul (Nat.mul_le_mul ((prior (le_max_left h k)).trans (by omega))
    ((prior (le_max_right h k)).trans (by omega))) (by omega)

theorem scale (a : Pane s B h n x p) {d : ℤ} (le : d.natAbs ≤ B+1024) :
    Pane s B (h+1) n (d*x) (fun i => d*p i) := by
  refine (a.film.scale le).relax ?_
  have cap : B+1024 ≤ mass B h := mass_mono B (Nat.zero_le h)
  rw [mass,sq]
  exact (Nat.mul_le_mul (by omega : B+1024 ≤ mass B h+1) (by omega)).trans
    (Nat.le_mul_of_pos_right _ (by omega))

end Pane
end MatrixMortality.ReturnHinge
