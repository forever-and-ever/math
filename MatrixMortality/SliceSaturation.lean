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

open Filter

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

private theorem onResidue {F : Filter ℤ} (center : PrincipalCenter N)
    (level : 1 < N) (unit : IsCoprime d (N : ℤ))
    (free : ∀ᶠ q in F, IsCoprime q (N : ℤ)) (cuts : Turns N F d) :
    ∀ᶠ q in F, Gamma N ≤ rotated N q := by
  have top : T ^ (N : ℤ) ∈ tailGroup N F :=
    free.mono fun _ h => (rotatedShears h).1
  have inside := center _ top (tailCommutes cuts unit free)
  let : NeZero N := ⟨by omega⟩
  let : Group.FG SL(2, ℤ) := Group.fg_iff.mpr
    ⟨_, _root_.SpecialLinearGroup.SL2Z_generators, (Set.finite_singleton _).insert _⟩
  obtain ⟨items, full⟩ := (Group.fg_iff_subgroup_fg (Gamma N)).mp inferInstance
  have mem : ∀ i ∈ items, i ∈ tailGroup N F := by
    intro i hi
    exact inside (by rw [← full]; exact Subgroup.mem_closure_of_mem hi)
  have all : ∀ᶠ q in F, ∀ i ∈ items, i ∈ rotated N q := (eventually_all_finset items).mpr mem
  rw [← full]
  exact all.mono fun _ h => (Subgroup.closure_le _).mpr fun i hi => h i hi

/-- One exchange per column suffices. Neither the intermediate
translations nor the late-entry condition need be uniform. -/
theorem saturate (F : Filter ℤ) (center : PrincipalCenter N) (level : 1 < N)
    (turn : ∀ d : ℤ, IsCoprime d (N : ℤ) →
      ∃ j : ℤ, IsCoprime j (N : ℤ) ∧
        Turns N (F ⊓ Filter.principal {q | q ≡ d [ZMOD (N : ℤ)]}) j) :
    ∀ᶠ q in F, IsCoprime q (N : ℤ) → Gamma1 N ≤ upper N q := by
  have all : ∀ᶠ q in F, ∀ i ∈ Finset.range N, IsCoprime (i : ℤ) (N : ℤ) →
      q ≡ (i : ℤ) [ZMOD (N : ℤ)] → Gamma N ≤ rotated N q := by
    refine (eventually_all_finset _).mpr ?_
    intro i _
    by_cases unit : IsCoprime (i : ℤ) (N : ℤ)
    · have valid : ∀ᶠ q in F ⊓ Filter.principal {q | q ≡ (i : ℤ) [ZMOD (N : ℤ)]},
          q ≡ (i : ℤ) [ZMOD (N : ℤ)] :=
        eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)
      obtain ⟨j, live, cuts⟩ := turn _ unit
      have pass := onResidue center level live (valid.mono fun _ h => coprimeOfMod h.symm unit) cuts
      exact (eventually_inf_principal.mp pass).mono fun _ f _ h => f h
    · exact Eventually.of_forall fun _ yes => (unit yes).elim
  refine all.mono ?_
  intro q pass good
  let i := (q % N).toNat
  have pos : 0 < (N : ℤ) := by omega
  have size := Int.emod_lt_of_pos q pos
  have nz := Int.emod_nonneg q pos.ne'
  have hit : q ≡ (i : ℤ) [ZMOD (N : ℤ)] := by
    unfold Int.ModEq i
    rw [Int.toNat_of_nonneg nz, Int.emod_emod]
  exact extend (pass i (Finset.mem_range.mpr (by unfold i; omega))
    (coprimeOfMod hit good) hit) good

private def multiples (b : ℕ) : Filter ℤ where
  sets := {s | ∃ e : ℕ, ∀ q : ℤ, (b : ℤ)^e ∣ q → q ∈ s}
  univ_sets := ⟨0, fun _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨e, h⟩ le
    exact ⟨e, fun q fee => le (h q fee)⟩
  inter_sets := by
    rintro _ _ ⟨e, left⟩ ⟨f, right⟩
    exact ⟨e+f, fun q fee => ⟨left q ((pow_dvd_pow _ (Nat.le_add_right e f)).trans fee),
      right q ((pow_dvd_pow _ (Nat.le_add_left f e)).trans fee)⟩⟩

/-- Every sufficiently divisible entry coprime to N generates Γ₁(N)
inside the upper slice. The other factors of that entry are arbitrary. -/
theorem upperMultiples (sieve : SquareSieve) (center : PrincipalCenter N)
    (level : 1 < N) (base : 1 < b) (free : b.Coprime N) :
    ∃ e : ℕ, ∀ q : ℕ, b^e ∣ q → q.Coprime N → Gamma1 N ≤ upper N (q : ℤ) := by
  have clean : IsCoprime (b : ℤ) (N : ℤ) := by simpa using free
  have result := saturate (multiples b) center level (by
    intro d unit
    refine ⟨d, unit, ?_⟩
    intro A first mark
    obtain ⟨e, cut⟩ := swap sieve level base clean unit first mark
    exact eventually_inf_principal.mpr ⟨e, fun q fee tag => cut q tag fee⟩)
  obtain ⟨e, all⟩ := result
  exact ⟨e, fun q cost unit => all q (by exact_mod_cast cost) (by simpa using unit)⟩

/-- Exact subgroup, uniformly on the entire divisibility tail. -/
theorem upperMultiplesExact (sieve : SquareSieve) (center : PrincipalCenter N)
    (level : 1 < N) (base : 1 < b) (free : b.Coprime N) :
    ∃ e : ℕ, ∀ q : ℕ, b^e ∣ q → q.Coprime N → ∀ g : SL(2, ℤ),
      g ∈ upper N (q : ℤ) ↔
        g ∈ Gamma0 N ∧ ∃ i : ℕ, g 0 0 ≡ (q : ℤ)^i [ZMOD (N : ℤ)] := by
  obtain ⟨e, pass⟩ := upperMultiples sieve center level base free
  exact ⟨e, fun q cost unit => exactOfFull (by omega) unit (pass q cost unit)⟩

end MatrixMortality.PowerSlice
