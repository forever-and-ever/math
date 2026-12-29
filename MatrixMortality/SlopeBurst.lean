import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Data.Int.ModEq

/-!
# A slope digit at a prescribed distance

Compare a graph point to its competitors. The input and output agree
to i and i+r digits. Vary a coefficient starting at digit r. The first
new input disagreement bounds the number of coefficients that can
make the output agree for another k digits.
-/

namespace MatrixMortality.SlopeBurst

open Finset

variable {p i r k T : ℕ} {S : Type*} [Fintype S] {c : S → ℤ}

/-- Uniform to precision k; higher digits can be arbitrary. -/
def Flat (p k T : ℕ) (c : S → ℤ) : Prop :=
  ∀ u ≤ k, ∀ z : ℤ, #{s | z ≡ c s [ZMOD (p:ℤ)^(k-u)]} ≤ T*p^u

private abbrev tie (p i r k : ℕ) (d y z : ℤ) : Prop :=
  (p:ℤ)^i ∣ d ∧ (p:ℤ)^(i+r+k) ∣ y + (p:ℤ)^r*d*z

private theorem stable {d y z : ℤ} (u : ℕ) (hu : u ≤ k)
    (same : (p:ℤ)^(i+u) ∣ d) (hit : tie p i r k d y z) :
    (p:ℤ)^(i+r+u) ∣ y := by
  have total := dvd_trans (pow_dvd_pow (p:ℤ) (Nat.add_le_add_left hu (i+r))) hit.2
  have term : (p:ℤ)^(i+r+u) ∣ (p:ℤ)^r*d*z := by
    rw [show i+r+u = r+(i+u) by omega, pow_add]
    exact dvd_mul_of_dvd_left (mul_dvd_mul_left _ same) _
  exact (dvd_add_left term).mp total

private theorem compatible {d y z w : ℤ} (prime : Prime (p:ℤ)) (u : ℕ) (hu : u ≤ k)
    (same : (p:ℤ)^(i+u) ∣ d) (last : u < k → ¬(p:ℤ)^(i+(u+1)) ∣ d)
    (left : tie p i r k d y z) (right : tie p i r k d y w) :
    z ≡ w [ZMOD (p:ℤ)^(k-u)] := by
  rcases hu.eq_or_lt with eq | lt
  · rw [eq, Nat.sub_self, pow_zero, Int.modEq_iff_dvd]
    exact one_dvd _
  obtain ⟨v,rfl⟩ := same
  have unit : ¬(p:ℤ) ∣ v := by
    intro div
    refine last lt ?_
    rw [← add_assoc, pow_succ]
    exact mul_dvd_mul_left _ div
  have total := dvd_sub right.2 left.2
  rw [add_sub_add_left_eq_sub, ← mul_sub, ← mul_assoc ((p:ℤ)^r),
    ← pow_add, mul_assoc] at total
  have eq : i+r+k = r+(i+u)+(k-u) := by omega
  rw [eq, pow_add _ (r+(i+u)), mul_dvd_mul_iff_left (pow_ne_zero _ prime.ne_zero)] at total
  exact Int.modEq_iff_dvd.mpr (prime.pow_dvd_of_dvd_mul_left _ unit total)

private theorem one (prime : Prime (p:ℤ)) (flat : Flat p k T c) (i r : ℕ) (d y : ℤ) :
    (univ.filter (fun z : S => tie p i r k d y (c z))).card ≤ ∑ u ∈ range (k+1),
      if (p:ℤ)^(i+u) ∣ d ∧ (p:ℤ)^(i+r+u) ∣ y then T*p^u else 0 := by
  let hits : Finset S := {s ∈ (univ : Finset S) | tie p i r k d y (c s)}
  rcases hits.eq_empty_or_nonempty with none | ⟨s,hs⟩
  · exact (card_eq_zero.mpr none).le.trans (Nat.zero_le _)
  have start := (mem_filter.mp hs).2
  let good (u : ℕ) := (p:ℤ)^(i+u) ∣ d
  let u := Nat.findGreatest good k
  have inside : u ≤ k := Nat.findGreatest_le _
  have same : good u := Nat.findGreatest_spec (Nat.zero_le k) start.1
  have last (lt : u < k) : ¬good (u+1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self _) lt
  have all : hits ⊆ {v ∈ (univ : Finset S) | c s ≡ c v [ZMOD (p:ℤ)^(k-u)]} :=
    fun v hv => mem_filter.mpr ⟨mem_univ _,
      compatible prime u inside same last start (mem_filter.mp hv).2⟩
  refine ((card_le_card all).trans (flat u inside (c s))).trans ?_
  have mem : u ∈ range (k+1) := mem_range.mpr (Nat.lt_succ_iff.mpr inside)
  refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) mem)
  exact le_of_eq (if_pos ⟨same,stable u inside same start⟩).symm

/-- Sum over slopes of the sizes of the projected cells, in terms of
the joint cells on one diagonal. Divide by T times p to the k for
the uniform probability version. -/
theorem average (prime : Prime (p:ℤ)) (flat : Flat p k T c)
    {X : Type*} (s : Finset X) (d y : X → ℤ) (i r : ℕ) :
    ∑ z, #{x ∈ s | (p:ℤ)^i ∣ d x ∧ (p:ℤ)^(i+r+k) ∣ y x + (p:ℤ)^r*d x*c z} ≤
      ∑ u ∈ range (k+1), T*p^u *
        #{x ∈ s | (p:ℤ)^(i+u) ∣ d x ∧ (p:ℤ)^(i+r+u) ∣ y x} := by
  have each (x : X) (_ : x ∈ s) := one prime flat i r (d x) (y x)
  have total := sum_le_sum each
  rw [sum_comm (s := s) (t := range (k+1))] at total
  simp only [card_filter, tie] at total
  simp only [card_filter, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  exact total

end MatrixMortality.SlopeBurst
