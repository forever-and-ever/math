import MatrixMortality.SliceAction

/-!
# Membership along a filter of entries

Each fixed matrix may need its own restriction on the entry.
Filters allow any finite number of these restrictions at once.
-/

namespace MatrixMortality.PowerSlice

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup ModularGroup
open scoped MatrixGroups

open Filter

variable {N : ℕ} {F : Filter ℤ} {d : ℤ} {A B : SL(2, ℤ)}

/-- Membership for every sufficiently late entry. -/
def tailGroup (N : ℕ) (F : Filter ℤ) : Subgroup SL(2, ℤ) where
  carrier := {X | ∀ᶠ q in F, X ∈ rotated N q}
  one_mem' := Eventually.of_forall fun q => (rotated N q).one_mem
  mul_mem' := fun {X Y} (hx : ∀ᶠ q in F, X ∈ rotated N q) (hy : ∀ᶠ q in F, Y ∈ rotated N q) =>
    (hx.and hy).mono fun q h => (rotated N q).mul_mem h.1 h.2
  inv_mem' := fun {X} (hx : ∀ᶠ q in F, X ∈ rotated N q) =>
    hx.mono fun q h => (rotated N q).inv_mem h

/-- The middle translation can vary with the desired entry. -/
def Exchange (N : ℕ) (F : Filter ℤ) (A B : SL(2, ℤ)) : Prop :=
  ∀ᶠ q in F, ∃ k : ℤ, A*T^((N : ℤ)*k)*B⁻¹ ∈ rotated N q

theorem Exchange.mem (cut : Exchange N F A B)
    (unit : ∀ᶠ q in F, IsCoprime q (N : ℤ)) :
    A ∈ tailGroup N F ↔ B ∈ tailGroup N F := by
  have same : ∀ᶠ q in F, A ∈ rotated N q ↔ B ∈ rotated N q := by
    refine (unit.and cut).mono ?_
    rintro q ⟨free, k, word⟩
    have mid : T ^ ((N : ℤ)*k) ∈ rotated N q := by
      rw [_root_.zpow_mul]
      exact (rotated N q).zpow_mem (rotatedShears free).1 _
    constructor
    · intro left
      exact (rotated N q).inv_mem_iff.mp (((rotated N q).mul_mem_cancel_left
        ((rotated N q).mul_mem left mid)).mp word)
    · intro right
      exact ((rotated N q).mul_mem_cancel_right mid).mp
        (((rotated N q).mul_mem_cancel_right ((rotated N q).inv_mem right)).mp word)
  exact ⟨fun h => (same.and h).mono fun _ p => p.1.mp p.2,
    fun h => (same.and h).mono fun _ p => p.1.mpr p.2⟩

/-- Once the conjugate translation belongs, the cut identifies cosets. -/
theorem Exchange.cancel (cut : Exchange N F A B)
    (turn : A*T^(N : ℤ)*A⁻¹ ∈ tailGroup N F) : B*A⁻¹ ∈ tailGroup N F := by
  have clear : ∀ᶠ q in F, A*T^(N : ℤ)*A⁻¹ ∈ rotated N q := turn
  refine (clear.and cut).mono ?_
  rintro q ⟨fee, k, word⟩
  have paid := (rotated N q).zpow_mem fee k
  have prod := (rotated N q).mul_mem ((rotated N q).inv_mem word) paid
  have move := map_zpow (MulAut.conj A) (T^(N : ℤ)) k
  simp only [MulAut.conj_apply] at move
  rw [_root_.zpow_mul, ← move] at prod
  convert prod using 1
  group

/-- The exchange needed by a residue class of entries. -/
def Turns (N : ℕ) (F : Filter ℤ) (d : ℤ) : Prop :=
  ∀ A : SL(2, ℤ), A 0 0 ≡ 1 [ZMOD (N : ℤ)] → d*A 1 0 ≡ -1 [ZMOD (N : ℤ)] →
    Exchange N F A (S*A*T^d)

/-- A pair of fixed factors and one exchange for each element of Γ(N). -/
theorem paired (cuts : Turns N F d) (unit : IsCoprime d (N : ℤ))
    (free : ∀ᶠ q in F, IsCoprime q (N : ℤ)) :
    ∃ A B : SL(2, ℤ), A ∈ tailGroup N F ∧ B ∈ tailGroup N F ∧
      ∀ X ∈ Gamma N, Exchange N F (A*X) (B*(T^(-d)*X*(T^(-d))⁻¹)) := by
  have inverse := unit
  obtain ⟨c, k, eq⟩ := inverse
  let A := W 1 ^ (-c)
  let B := S * A * T^d
  have member : A ∈ tailGroup N F :=
    free.mono fun q tag => (rotated N q).zpow_mem (rotatedShears tag).2 _
  have mark : d*(-c) ≡ -1 [ZMOD (N : ℤ)] := by
    refine Int.modEq_iff_add_fac.mpr ⟨-k, ?_⟩
    linear_combination eq
  have all (X : SL(2, ℤ)) (inP : X ∈ Gamma N) :
      Exchange N F (A*X) (B*(T^(-d)*X*(T^(-d))⁻¹)) := by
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
    exact cuts _ first ((slot.mul_left d).trans mark)
  have seed : Exchange N F A B := by simpa using all 1 (Gamma N).one_mem
  exact ⟨A, B, member, (seed.mem free).mp member, all⟩

/-- No abelian or representation-theoretic input is needed to reach
all commutators with Γ(N). -/
theorem tailCommutes (cuts : Turns N F d) (unit : IsCoprime d (N : ℤ))
    (free : ∀ᶠ q in F, IsCoprime q (N : ℤ))
    (g : SL(2, ℤ)) (X : SL(2, ℤ)) (inside : X ∈ Gamma N) :
    g*X*g⁻¹*X⁻¹ ∈ tailGroup N F := by
  let H := tailGroup N F
  have top : T ^ (N : ℤ) ∈ H :=
    free.mono fun _ tag => (rotatedShears tag).1
  have low : W 1 ∈ H :=
    free.mono fun _ tag => (rotatedShears tag).2
  obtain ⟨A, B, left, right, cuts⟩ := paired cuts unit free
  have stable := preserve unit top low (by
    intro Y hY
    have pass := (cuts Y hY).mem free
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
