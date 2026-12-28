import MatrixMortality.DigitReset

/-!
# Staggering independent swaps

In a period with i and j letters, use the slots immediately
below the diagonal. Their determinants run through 0,…,i−1.
In a string of periods each slot may be delayed independently.
-/

namespace MatrixMortality.StaggeredSwaps

variable {i j : ℕ}

/-- The positions before consecutive swaps in matrix order. The
second count increases at every step, leaving room for both letters. -/
theorem staircase (pos : 0 < i) (order : i ≤ j) (x : ℕ) (hx : x < i) :
    j*x/i < j ∧ j*x/i + 1 ≤ j*(x+1)/i ∧ i*(j*x/i) + j*x%i = j*x := by
  refine ⟨(Nat.div_lt_iff_lt_mul pos).mpr (Nat.mul_lt_mul_of_pos_left hx (pos.trans_le order)),
    ?_, Nat.div_add_mod _ _⟩
  rw [← Nat.add_div_right _ pos, Nat.mul_add, mul_one]
  exact Nat.div_le_div_right (Nat.add_le_add_left order _)

/-- Every transverse index occurs, including the two boundary cases
of a single swap and of an equal pair of primitive counts. -/
theorem transverse (pos : 0 < i) (cop : i.Coprime j) (m : ℕ) (hm : m < i) :
    ∃ x < i, j*x%i = m := by
  by_cases h : i = 1
  · exact ⟨0,pos,by simp [show m = 0 by omega]⟩
  obtain ⟨k,_,inv⟩ := Nat.exists_mul_mod_eq_one_of_coprime cop.symm (by omega)
  refine ⟨k*m%i, Nat.mod_lt _ pos, ?_⟩
  rw [Nat.mul_mod_mod, ← Nat.mul_assoc, Nat.mul_mod, inv, one_mul, Nat.mod_mod,
    Nat.mod_eq_of_lt hm]

variable {α : Type*} [Fintype α]

/-- Starting from one choice of bits per digit, place bit s of
digit h in period h + shift s. Unused positions stay at zero. -/
theorem stagger (q : ℚ) (n c : ℕ) (digit : α → ℚ) (shift : α → ℕ)
    (room : ∀ s, shift s ≤ c) (bit : ℕ → α → Bool) :
    ∃ flip : ℕ → α → Bool,
      (∑ t ∈ Finset.range (n+c), q^t *
        ∑ s, if flip t s then q^(c-shift s)*digit s else 0) =
      q^c * ∑ h ∈ Finset.range n, q^h * ∑ s, if bit h s then digit s else 0 := by
  let flip (t : ℕ) (s : α) := decide (shift s ≤ t ∧ t < n+shift s ∧ bit (t-shift s) s)
  refine ⟨flip, ?_⟩
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.range n)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_filter_of_ne (p := fun t => shift s ≤ t ∧ t < n+shift s) (by
    intro t _ nz
    by_contra outside
    exact nz (by simp [flip, and_assoc.symm, outside]))]
  symm
  refine Finset.sum_bij (fun h _ => h+shift s) ?_ ?_ ?_ ?_
  · intro h hh
    have inside := Finset.mem_range.mp hh
    have := room s
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega⟩
  · intro h _ k _ eq
    exact Nat.add_right_cancel eq
  · intro t ht
    obtain ⟨_,lo,hi⟩ := Finset.mem_filter.mp ht
    exact ⟨t-shift s,Finset.mem_range.mpr (by omega),Nat.sub_add_cancel lo⟩
  · intro h hh
    have inside := Finset.mem_range.mp hh
    have eq : q^(h+shift s)*q^(c-shift s) = q^c*q^h := by
      rw [← pow_add, ← pow_add, add_assoc, Nat.add_sub_of_le (room s), add_comm]
    simp only [flip, Nat.le_add_left, Nat.add_lt_add_iff_right, inside, Nat.add_sub_cancel,
      true_and, decide_eq_true_eq]
    split
    · rw [← mul_assoc, ← mul_assoc, eq]
    · simp

/-- Give digit r of a base with e places priority (r+θ)/e. -/
def priority (e r : ℤ) (θ : ℚ) : ℚ := (r+θ)/e

/-- The integral part of the assigned height selects the period.
Every lower-priority digit (smaller number) survives this write. -/
theorem protect {e f x y : ℤ} {θ φ : ℚ} (he : 0 < e) (hf : 0 < f)
    (first : priority e x θ < priority f y φ) :
    0 ≤ x - e*(x/e) ∧ x - e*(x/e) < e ∧
    ∀ d : ℤ, priority f d φ < priority e (x - e*(x/e)) θ → d < y - f*(x/e) := by
  have rem : x - e*(x/e) = x%e := by linarith only [Int.emod_add_mul_ediv x e]
  refine ⟨by rw [rem]; exact Int.emod_nonneg _ he.ne',
    by rw [rem]; exact Int.emod_lt_of_pos _ he, fun d ahead => ?_⟩
  have hp : 0 < (e:ℚ) := by exact_mod_cast he
  have shift (u k : ℤ) (v : ℚ) (w : ℤ) (pos : 0 < (k:ℚ)) :
      priority k (u-k*w) v = priority k u v - w := by
    unfold priority
    push_cast
    field_simp
    ring
  have hp' : 0 < (f:ℚ) := by exact_mod_cast hf
  have after : priority f d φ < priority f (y-f*(x/e)) φ := by
    rw [shift _ _ _ _ hp']
    refine ahead.trans ?_
    rw [shift _ _ _ _ hp]
    exact sub_lt_sub_right first _
  have raw := (div_lt_div_iff_of_pos_right hp').mp after
  exact_mod_cast lt_of_add_lt_add_right raw

end MatrixMortality.StaggeredSwaps
