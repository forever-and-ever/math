import MatrixMortality.SliceAction

/-!
# Membership for every sufficiently divisible entry

The exponent bound can depend on the matrix. By taking maxima it
can be shared by any finite list. Nothing here assumes convergence
of the slice subgroups or a bound on the middle shear.
-/

namespace MatrixMortality.PowerSlice

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup ModularGroup
open scoped MatrixGroups

variable {N b : ℕ} {d q : ℤ} {A B : SL(2, ℤ)}

/-- Membership in all slices above some fixed divisibility threshold,
within one residue d modulo N. -/
def tailGroup (N b : ℕ) (d : ℤ) : Subgroup SL(2, ℤ) where
  carrier := {X | ∃ e : ℕ, ∀ q : ℤ, q ≡ d [ZMOD (N : ℤ)] → (b : ℤ)^e ∣ q →
    X ∈ rotated N q}
  one_mem' := ⟨0, fun q _ _ => (rotated N q).one_mem⟩
  mul_mem' := by
    rintro X Y ⟨e, left⟩ ⟨f, right⟩
    refine ⟨e+f, fun q tag cost => (rotated N q).mul_mem (left q tag ?_) (right q tag ?_)⟩
    · exact (pow_dvd_pow _ (Nat.le_add_right e f)).trans cost
    · exact (pow_dvd_pow _ (Nat.le_add_left f e)).trans cost
  inv_mem' := by
    rintro X ⟨e, h⟩
    exact ⟨e, fun q tag cost => (rotated N q).inv_mem (h q tag cost)⟩

/-- The middle translation can vary with the desired entry. -/
def Exchange (N b : ℕ) (d : ℤ) (A B : SL(2, ℤ)) : Prop :=
  ∃ e : ℕ, ∀ q : ℤ, q ≡ d [ZMOD (N : ℤ)] → (b : ℤ)^e ∣ q →
    ∃ k : ℤ, A*T^((N : ℤ)*k)*B⁻¹ ∈ rotated N q

theorem Exchange.mem (cut : Exchange N b d A B) (unit : IsCoprime d (N : ℤ)) :
    A ∈ tailGroup N b d ↔ B ∈ tailGroup N b d := by
  obtain ⟨f, bridge⟩ := cut
  have same (q : ℤ) (tag : q ≡ d [ZMOD (N : ℤ)]) (fee : (b : ℤ)^f ∣ q) :
      A ∈ rotated N q ↔ B ∈ rotated N q := by
    obtain ⟨k, word⟩ := bridge q tag fee
    have mid : T ^ ((N : ℤ)*k) ∈ rotated N q := by
      rw [_root_.zpow_mul]
      exact (rotated N q).zpow_mem (rotatedShears (coprimeOfMod tag.symm unit)).1 _
    constructor
    · intro left
      exact (rotated N q).inv_mem_iff.mp (((rotated N q).mul_mem_cancel_left
        ((rotated N q).mul_mem left mid)).mp word)
    · intro right
      exact ((rotated N q).mul_mem_cancel_right mid).mp
        (((rotated N q).mul_mem_cancel_right ((rotated N q).inv_mem right)).mp word)
  constructor
  · rintro ⟨e, left⟩
    exact ⟨e+f, fun q tag cost => (same q tag
      ((pow_dvd_pow _ (Nat.le_add_left f e)).trans cost)).mp
      (left q tag ((pow_dvd_pow _ (Nat.le_add_right e f)).trans cost))⟩
  · rintro ⟨e, right⟩
    exact ⟨e+f, fun q tag cost => (same q tag
      ((pow_dvd_pow _ (Nat.le_add_left f e)).trans cost)).mpr
      (right q tag ((pow_dvd_pow _ (Nat.le_add_right e f)).trans cost))⟩

/-- Once the conjugate translation belongs, the cut identifies cosets. -/
theorem Exchange.cancel (cut : Exchange N b d A B)
    (turn : A*T^(N : ℤ)*A⁻¹ ∈ tailGroup N b d) : B*A⁻¹ ∈ tailGroup N b d := by
  obtain ⟨f, bridge⟩ := cut
  obtain ⟨e, clear⟩ := turn
  refine ⟨e+f, ?_⟩
  intro q tag cost
  obtain ⟨k, word⟩ := bridge q tag ((pow_dvd_pow _ (Nat.le_add_left f e)).trans cost)
  have paid := (rotated N q).zpow_mem
    (clear q tag ((pow_dvd_pow _ (Nat.le_add_right e f)).trans cost)) k
  have prod := (rotated N q).mul_mem ((rotated N q).inv_mem word) paid
  have move := map_zpow (MulAut.conj A) (T^(N : ℤ)) k
  simp only [MulAut.conj_apply] at move
  rw [_root_.zpow_mul, ← move] at prod
  convert prod using 1
  group

/-- A pair of fixed factors and one exchange for each element of Γ(N). -/
theorem paired (sieve : SquareSieve) (level : 1 < N) (base : 1 < b)
    (free : IsCoprime (b : ℤ) (N : ℤ)) (unit : IsCoprime d (N : ℤ)) :
    ∃ A B : SL(2, ℤ), A ∈ tailGroup N b d ∧ B ∈ tailGroup N b d ∧
      ∀ X ∈ Gamma N, Exchange N b d (A*X) (B*(T^(-d)*X*(T^(-d))⁻¹)) := by
  have inverse := unit
  obtain ⟨c, k, eq⟩ := inverse
  let A := W 1 ^ (-c)
  let B := S * A * T^d
  have member : A ∈ tailGroup N b d :=
    ⟨0, fun q tag _ => (rotated N q).zpow_mem (rotatedShears (coprimeOfMod tag.symm unit)).2 _⟩
  have mark : d*(-c) ≡ -1 [ZMOD (N : ℤ)] := by
    refine Int.modEq_iff_add_fac.mpr ⟨-k, ?_⟩
    linear_combination eq
  have all (X : SL(2, ℤ)) (inP : X ∈ Gamma N) :
      Exchange N b d (A*X) (B*(T^(-d)*X*(T^(-d))⁻¹)) := by
    obtain ⟨top, _, low, _⟩ := Gamma_mem.mp inP
    have first : (A*X : SL(2, ℤ)) 0 0 ≡ 1 [ZMOD (N : ℤ)] := by
      refine (ZMod.intCast_eq_intCast_iff _ _ _).mp ?_
      rw [coe_mul, show A = W 1 ^ (-c) from rfl, Wpow]
      simp [Matrix.mul_apply, Fin.sum_univ_two, top]
    have slot : (A*X : SL(2, ℤ)) 1 0 ≡ -c [ZMOD (N : ℤ)] := by
      refine (ZMod.intCast_eq_intCast_iff _ _ _).mp ?_
      rw [coe_mul, show A = W 1 ^ (-c) from rfl, Wpow]
      simp [Matrix.mul_apply, Fin.sum_univ_two, top, low]
    have rot : B*(T^(-d)*X*(T^(-d))⁻¹) = S*(A*X)*T^d := by
      unfold B
      rw [_root_.zpow_neg]
      group
    rw [rot]
    exact swap sieve level base free unit first ((slot.mul_left d).trans mark)
  have seed : Exchange N b d A B := by simpa using all 1 (Gamma N).one_mem
  exact ⟨A, B, member, (seed.mem unit).mp member, all⟩

/-- No abelian or representation-theoretic input is needed to reach
all commutators with Γ(N). -/
theorem tailCommutes (sieve : SquareSieve) (level : 1 < N) (base : 1 < b)
    (free : IsCoprime (b : ℤ) (N : ℤ)) (unit : IsCoprime d (N : ℤ))
    (g : SL(2, ℤ)) (X : SL(2, ℤ)) (inside : X ∈ Gamma N) :
    g*X*g⁻¹*X⁻¹ ∈ tailGroup N b d := by
  let H := tailGroup N b d
  have top : T ^ (N : ℤ) ∈ H :=
    ⟨0, fun _ tag _ => (rotatedShears (coprimeOfMod tag.symm unit)).1⟩
  have low : W 1 ∈ H :=
    ⟨0, fun _ tag _ => (rotatedShears (coprimeOfMod tag.symm unit)).2⟩
  obtain ⟨A, B, left, right, cuts⟩ := paired sieve level base free unit
  have stable := preserve unit top low (by
    intro Y hY
    have pass := (cuts Y hY).mem unit
    rwa [H.mul_mem_cancel_left left, H.mul_mem_cancel_left right] at pass)
  have key : T ^ (N : ℤ) ∈ Gamma N := by
    rw [Gamma_mem, coe_T_zpow]
    simp
  refine centralize unit top low stable ?_ g X inside
  intro Y hY
  have turn := (stable (A*Y) _ key).mp top
  have bridge := (cuts Y hY).cancel turn
  have cut := H.mul_mem (H.inv_mem right) (H.mul_mem bridge left)
  convert cut using 1
  group

end MatrixMortality.PowerSlice
