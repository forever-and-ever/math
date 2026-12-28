import MatrixMortality.PowerRatios

/-!
# Steering by the first neutral places

Group the places by the ratio of two valuations. A sequence of
words preserves the first group up to a homeomorphism and forgets
the input on the rest. This upgrades density separately on each
group to density on the full product.
-/

namespace MatrixMortality.PrimeSweep

open Filter Set
open scoped Topology

variable {P W : Type*} {K : P → Type*} [∀ p, TopologicalSpace (K p)]

/-- Simultaneous approximation by one word on a finite set of places. -/
def Fills (act : W → ∀ p, K p ≃ₜ K p) (s : Finset P) : Prop :=
  ∀ (x : ∀ p, K p) (U : ∀ p, Set (K p)), (∀ p, IsOpen (U p)) →
    (∀ p, (U p).Nonempty) → ∃ w, ∀ p ∈ s, act w p (x p) ∈ U p

/-- At rate r, the limiting action on all higher places is constant. -/
def Sweep (act : W → ∀ p, K p ≃ₜ K p) (rate : P → ℚ) (r : ℚ) : Prop :=
  ∃ (w : ℕ → W) (c : ∀ p, K p) (h : ∀ p, K p ≃ₜ K p),
    ∀ p, r ≤ rate p → ∀ z, Tendsto (fun n => act (w n) p z) atTop
      (𝓝 (if rate p = r then h p z else c p))

/-- Pull a box back through the final word before steering the
first places. They need not have equal initial coordinates. -/
theorem simultaneous [Monoid W] (act : W → ∀ p, K p ≃ₜ K p) (rate : P → ℚ)
    (prod : ∀ u v p z, act (u*v) p z = act u p (act v p z))
    (localHits : ∀ r s, (∀ p ∈ s, rate p = r) → Fills act s)
    (sweep : ∀ p, Sweep act rate (rate p)) (s : Finset P) : Fills act s := by
  refine Finset.strongInductionOn (p := Fills act) s ?_
  intro s ih x U op live
  by_cases ne : s.Nonempty
  · obtain ⟨i,hi,least⟩ := Finset.exists_min_image s rate ne
    obtain ⟨w,c,h,limit⟩ := sweep i
    let rest := s.filter (fun p => rate p ≠ rate i)
    have smaller : rest ⊂ s :=
      Finset.filter_ssubset.mpr ⟨i, hi, not_not.mpr rfl⟩
    obtain ⟨v,last⟩ := ih rest smaller c U op live
    let first := s.filter (fun p => rate p = rate i)
    let V (p : P) := h p ⁻¹' (act v p ⁻¹' U p)
    have opens (p : P) : IsOpen (V p) :=
      ((op p).preimage (act v p).continuous).preimage (h p).continuous
    have lives (p : P) : (V p).Nonempty :=
      ((live p).preimage (act v p).surjective).preimage (h p).surjective
    obtain ⟨u,start⟩ := localHits (rate i) first
      (fun _ hp => (Finset.mem_filter.mp hp).2) x V opens lives
    have all : ∀ᶠ n in atTop, ∀ p ∈ s, act (v*(w n*u)) p (x p) ∈ U p := by
      refine (eventually_all_finset s).mpr fun p hp => ?_
      have land := limit p (least p hp) (act u p (x p))
      have inside : (if rate p = rate i then h p (act u p (x p)) else c p) ∈
          act v p ⁻¹' U p := by
        split
        next eq => exact start p (Finset.mem_filter.mpr ⟨hp,eq⟩)
        next diff => exact last p (Finset.mem_filter.mpr ⟨hp,diff⟩)
      simp only [prod]
      exact land.eventually_mem (((op p).preimage (act v p).continuous).mem_nhds inside)
    obtain ⟨n,hn⟩ := all.exists
    exact ⟨_,hn⟩
  · exact ⟨1,fun p hp => (ne ⟨p,hp⟩).elim⟩

/-- An inverse run growing as c uʳ+d can be placed strictly inside
an arbitrary band at scale qⁿ. The counts may have fixed periods. -/
theorem land {u q c d t ε : ℝ} (gu : 1 < u) (gq : 1 < q)
    (ind : Irrational (Real.log u / Real.log q))
    (side : 0 < t/c) (width : 0 < ε) (N : ℕ) {m : ℕ} (step : 0 < m) :
    ∃ r n : ℕ, N ≤ r ∧ N ≤ n ∧ m ∣ r ∧ m ∣ n ∧ |t - (c*u^r+d)/q^n| < ε := by
  have nz : c ≠ 0 := fun zero => by simp [zero] at side
  have cp := abs_pos.mpr nz
  let δ := ε/2/|c|
  have dp : 0 < δ := by positivity
  have small : Tendsto (fun k : ℕ => d/q^k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt gq)
  obtain ⟨J,tail⟩ := eventually_atTop.1 (small.eventually
    (Metric.ball_mem_nhds 0 (show 0 < ε/2 by positivity)))
  obtain ⟨i,j,li,lj,lo,hi⟩ :=
    Ferrers.realRatios gu gq ind 0 0 (max N J) step side (lt_add_of_pos_right _ dp)
  have far := lj.trans (Nat.le_mul_of_pos_left _ step)
  refine ⟨m*i,m*j, (le_max_left _ _).trans (li.trans (Nat.le_mul_of_pos_left _ step)),
    (le_max_left _ _).trans far, dvd_mul_right _ _, dvd_mul_right _ _, ?_⟩
  have rem : |d/q^(m*j)| < ε/2 := by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using
      tail (m*j) ((le_max_right _ _).trans far)
  have close : |t/c - u^(m*i)/q^(m*j)| < ε/2/|c| := by
    simp only [Nat.add_zero] at lo hi
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr lo)]
    exact sub_lt_iff_lt_add'.mpr hi
  have main : |t - c*u^(m*i)/q^(m*j)| < ε/2 := by
    have eq : t - c*u^(m*i)/q^(m*j) = (t/c - u^(m*i)/q^(m*j))*c := by
      rw [sub_mul, div_mul_cancel₀ _ nz, div_mul_eq_mul_div, mul_comm _ c]
    rw [eq,abs_mul]
    exact (lt_div_iff₀ cp).mp close
  rw [add_div, ← sub_sub]
  exact (abs_sub _ _).trans_lt ((add_lt_add main rem).trans_eq (add_halves ε))

end MatrixMortality.PrimeSweep
