import MatrixMortality.SliceTail

/-!
# Power divisibility forces the full upper slice

The external inputs are the three-prime sieve and the principal
subgroup's central quotient calculation.
-/

namespace MatrixMortality.PowerSlice

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup ModularGroup
open scoped MatrixGroups

/-- The class of T^N generates the coinvariants of Γ(N) for
conjugation by the full modular group. -/
def PrincipalCenter (N : ℕ) : Prop :=
  ∀ H : Subgroup SL(2, ℤ), T^(N : ℤ) ∈ H →
    (∀ g : SL(2, ℤ), ∀ X ∈ Gamma N, g*X*g⁻¹*X⁻¹ ∈ H) → Gamma N ≤ H

variable {N b : ℕ} {d q : ℤ}

private theorem extend (full : Gamma N ≤ rotated N q) (unit : IsCoprime q (N : ℤ)) :
    Gamma1 N ≤ upper N q := by
  intro X inside
  obtain ⟨top, endTag, low⟩ := (Gamma1_mem N X).mp inside
  let Y := X*T^(-(X 0 1))
  have clean : Y ∈ Gamma N := by
    unfold Y
    rw [Gamma_mem, coe_mul, coe_T_zpow]
    simp [Matrix.mul_apply, Fin.sum_univ_two, top, low, endTag]
  have back := full ((Gamma_normal N).conj_mem Y clean S⁻¹)
  change (MulAut.conj S) (S⁻¹ * Y * (S⁻¹)⁻¹) ∈ upper N q at back
  have member : X*T^(-(X 0 1)) ∈ upper N q := by
    simpa [MulAut.conj_apply, mul_assoc, Y] using back
  exact ((upper N q).mul_mem_cancel_right ((upper N q).zpow_mem (upperShears unit).1 _)).mp member

private theorem simultaneous {α : Type*} (items : Finset α) (pass : α → ℤ → Prop)
    (each : ∀ i ∈ items, ∃ e : ℕ, ∀ q : ℤ, (b : ℤ)^e ∣ q → pass i q) :
    ∃ e : ℕ, ∀ q : ℤ, (b : ℤ)^e ∣ q → ∀ i ∈ items, pass i q := by
  classical
  induction items using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert i s _ ih =>
    obtain ⟨e, left⟩ := each i (Finset.mem_insert_self ..)
    obtain ⟨f, right⟩ := ih fun j hj => each j (Finset.mem_insert_of_mem hj)
    refine ⟨e+f, ?_⟩
    intro q fee j hj
    rcases Finset.mem_insert.mp hj with rfl | past
    · exact left q ((pow_dvd_pow _ (Nat.le_add_right e f)).trans fee)
    · exact right q ((pow_dvd_pow _ (Nat.le_add_left f e)).trans fee) j past

private theorem onResidue (sieve : SquareSieve) (center : PrincipalCenter N)
    (level : 1 < N) (base : 1 < b) (free : IsCoprime (b : ℤ) (N : ℤ))
    (unit : IsCoprime d (N : ℤ)) :
    ∃ e : ℕ, ∀ q : ℤ, (b : ℤ)^e ∣ q → q ≡ d [ZMOD (N : ℤ)] → Gamma N ≤ rotated N q := by
  have top : T ^ (N : ℤ) ∈ tailGroup N b d :=
    ⟨0, fun _ tag _ => (rotatedShears (coprimeOfMod tag.symm unit)).1⟩
  have inside := center _ top (tailCommutes sieve level base free unit)
  let : NeZero N := ⟨by omega⟩
  let : Group.FG SL(2, ℤ) := Group.fg_iff.mpr
    ⟨_, _root_.SpecialLinearGroup.SL2Z_generators, (Set.finite_singleton _).insert _⟩
  obtain ⟨items, full⟩ := (Group.fg_iff_subgroup_fg (Gamma N)).mp inferInstance
  have mem : ∀ i ∈ items, i ∈ tailGroup N b d := by
    intro i hi
    exact inside (by rw [← full]; exact Subgroup.mem_closure_of_mem hi)
  obtain ⟨e, all⟩ := simultaneous (b := b) items
    (fun i q => q ≡ d [ZMOD (N : ℤ)] → i ∈ rotated N q) (by
      intro i hi
      obtain ⟨f, test⟩ := mem i hi
      exact ⟨f, fun q fee tag => test q tag fee⟩)
  refine ⟨e, ?_⟩
  intro q fee tag
  rw [← full]
  exact (Subgroup.closure_le _).mpr fun i hi => all q fee i hi tag

/-- Every sufficiently divisible entry coprime to N generates Γ₁(N)
inside the upper slice. The other factors of that entry are arbitrary. -/
theorem upperMultiples (sieve : SquareSieve) (center : PrincipalCenter N)
    (level : 1 < N) (base : 1 < b) (free : b.Coprime N) :
    ∃ e : ℕ, ∀ q : ℕ, b^e ∣ q → q.Coprime N → Gamma1 N ≤ upper N (q : ℤ) := by
  have clean : IsCoprime (b : ℤ) (N : ℤ) := by simpa using free
  obtain ⟨e, all⟩ := simultaneous (b := b) (Finset.range N)
    (fun i q => IsCoprime (i : ℤ) (N : ℤ) → q ≡ i [ZMOD (N : ℤ)] →
      Gamma N ≤ rotated N q) (by
      intro i _
      by_cases unit : IsCoprime (i : ℤ) (N : ℤ)
      · obtain ⟨e, test⟩ := onResidue sieve center level base clean unit
        exact ⟨e, fun q fee _ => test q fee⟩
      · exact ⟨0, fun _ _ yes => (unit yes).elim⟩)
  refine ⟨e, ?_⟩
  intro q cost unit
  have hit : (q : ℤ) ≡ ((q % N : ℕ) : ℤ) [ZMOD (N : ℤ)] :=
    Int.natCast_modEq_iff.mpr (Nat.mod_modEq q N).symm
  have pay : (b : ℤ)^e ∣ (q : ℤ) := by exact_mod_cast cost
  have good : IsCoprime (q : ℤ) (N : ℤ) := by simpa using unit
  exact extend (all q pay (q%N) (Finset.mem_range.mpr (Nat.mod_lt q (by omega)))
    (coprimeOfMod hit good) hit) good

/-- Exact subgroup, uniformly on the entire divisibility tail. -/
theorem upperMultiplesExact (sieve : SquareSieve) (center : PrincipalCenter N)
    (level : 1 < N) (base : 1 < b) (free : b.Coprime N) :
    ∃ e : ℕ, ∀ q : ℕ, b^e ∣ q → q.Coprime N → ∀ g : SL(2, ℤ),
      g ∈ upper N (q : ℤ) ↔
        g ∈ Gamma0 N ∧ ∃ i : ℕ, g 0 0 ≡ (q : ℤ)^i [ZMOD (N : ℤ)] := by
  obtain ⟨e, pass⟩ := upperMultiples sieve center level base free
  exact ⟨e, fun q cost unit => exactOfFull (by omega) unit (pass q cost unit)⟩

end MatrixMortality.PowerSlice
