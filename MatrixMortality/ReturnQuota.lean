import MatrixMortality.ReturnPane

/-!
# Checking a quotient by multiplication

A gate with constant zero gives a denominator with leading coefficient
two or minus two. Both are units. No expansion of the reciprocal is
needed to certify a proposed window of the preimage.
-/

namespace MatrixMortality.ReturnHinge

open ReturnSpelling

variable {q x y z : ℚ} {s : Place q} {m n B h k : ℕ} {p r u : Jet}

theorem ink_film (cap : ∀ i : Fin n, (p i).natAbs ≤ B) : Film s B n (ink q n p) p := by
  induction n generalizing p with
  | zero => exact .endAt _ s.ring.zero_mem (by simp [ink])
  | succ n ih =>
    exact .next (cap ⟨0,Nat.succ_pos _⟩) (ih (fun i => cap (Fin.succ i)))

theorem Film.pivot (f : Film s B (n+1) x p) (small : |q| ≤ 1/2)
    (sharp : |q| * B ≤ 1/4) (head : (p 0).natAbs = 2) :
    x ≠ 0 ∧ x⁻¹ ∈ s.ring ∧ |x⁻¹| ≤ 1 := by
  have inv : (↑(p 0):ℚ)⁻¹ ∈ s.ring := by
    rcases (show p 0 = 2 ∨ p 0 = -2 by omega) with h|h
    · simpa [h] using s.half
    · simpa [h] using s.ring.neg_mem s.half
  have zero : (p 0:ℚ) ≠ 0 := by exact_mod_cast (show p 0 ≠ 0 by omega)
  have mem := (f.leading.inv le_rfl zero inv).integral
  have bound : 1 ≤ |x| := by
    obtain ⟨_,y,t,rfl⟩ := f.split
    have e : |(p 0:ℚ)| = 2 := by
      simpa using (show ((p 0).natAbs:ℚ) = 2 by exact_mod_cast head)
    have d := abs_sub (p 0+q*y) (q*y)
    rw [add_sub_cancel_right,e,abs_mul] at d
    linarith only [d,sharp,mul_le_mul_of_nonneg_left (t.total small) (abs_nonneg q)]
  rw [abs_inv]
  exact ⟨abs_pos.mp (zero_lt_one.trans_le bound),mem,inv_le_one_of_one_le₀ bound⟩

theorem Pane.quotient (a : Pane s B h (n+1) x p) (b : Pane s B k (n+1) (x*z) r)
    (small : |q| ≤ 1/2) (short : n+1 ≤ 37) (sharp : |q| * mass B h ≤ 1/4)
    (head : (p 0).natAbs = 2) (cap : ∀ i : Fin (n+1), (u i).natAbs ≤ B+1024)
    (check : ∀ i : Fin (n+1), r i = blend p u i) :
    Pane s B (max k (h+1)+2) (n+1) z u := by
  have ref := Pane.start (s := s) (B := B) (ink_film cap) le_rfl
  have prod := (a.mul ref small short).next (k := h+1) (by simp)
  have diff := (b.sub prod).film
  have vanish := diff.remainder (fun j hj => sub_eq_zero.mpr (check ⟨j,hj⟩))
  obtain ⟨t,ht,bt,line⟩ := vanish
  obtain ⟨nz,inv,lim⟩ := a.film.pivot small sharp head
  have v : Cap (t*x⁻¹) (mass B (max k (h+1)+1)) :=
    (Cap.mul bt lim).relax (by rw [mul_one])
  have rem := Film.error (m := n+1) (s.ring.mul_mem ht inv) v small le_rfl
  have eq : z = ink q (n+1) u+q^(n+1)*(t*x⁻¹) := by
    field_simp
    linear_combination line
  rw [eq]
  have out := ref.film.add rem
  have le : mass B 0 ≤ mass B (max k (h+1)+1) := mass_mono B (Nat.zero_le _)
  have upper : mass B 0 + 2*mass B (max k (h+1)+1) ≤ mass B (max k (h+1)+2) := by
    conv_rhs => rw [mass]
    have huge : mass B (max k (h+1)+1) ≤ (mass B (max k (h+1)+1)+1)^2 := by
      rw [sq,Nat.mul_add]
      omega
    rw [Nat.mul_add]
    omega
  exact (out.change (r := u) (fun i _ => add_zero _)).relax upper

end MatrixMortality.ReturnHinge
