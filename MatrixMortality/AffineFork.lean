import MatrixMortality.AffineGroupOrbit
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Completing affine words by controlling their difference

Two maps of the same slope act on a displacement independently of
the base points. A unit gap between two spellings of slope ±2 or ±3
supplies consecutive signed digits on this new line.
-/

namespace MatrixMortality.AffineFork

open AffineGroupOrbit

variable {S : Submonoid RationalAffineUnit} {x y z : ℚ} {r : ℤ}

/-- Transport a displacement using two maps with the same slope. -/
def Carry (S : Submonoid RationalAffineUnit) (x y : ℚ) : Prop :=
  ∃ f ∈ S, ∃ g ∈ S, f.multiplier = g.multiplier ∧
    (f.multiplier : ℚ) * x + f.offset - g.offset = y

theorem Carry.refl (S : Submonoid RationalAffineUnit) (x : ℚ) : Carry S x x :=
  ⟨1, S.one_mem, 1, S.one_mem, rfl, by simp⟩

theorem Carry.trans (first : Carry S x y) (last : Carry S y z) : Carry S x z := by
  obtain ⟨f, hf, g, hg, eq, mid⟩ := first
  obtain ⟨u, hu, v, hv, same, stop⟩ := last
  refine ⟨u*f, S.mul_mem hu hf, v*g, S.mul_mem hv hg, by simp [eq, same], ?_⟩
  rw [← stop, ← mid]
  simp only [RationalAffineUnit.multiplier_mul, RationalAffineUnit.offset_mul, Units.val_mul, same]
  ring

theorem Carry.scale {f : RationalAffineUnit} (hf : f ∈ S) (x : ℚ) :
    Carry S x ((f.multiplier : ℚ) * x) :=
  ⟨f, hf, f, hf, rfl, by ring⟩

variable {u v : RationalAffineUnit}

/-- Killing a displacement gives a common left multiple. -/
theorem Carry.left (same : u.multiplier = v.multiplier)
    (kill : Carry S (u.offset - v.offset) 0) :
    ∃ f ∈ S, ∃ g ∈ S, f*u = g*v := by
  obtain ⟨f, hf, g, hg, eq, gap⟩ := kill
  refine ⟨f, hf, g, hg, ?_⟩
  ext
  · simp [eq, same]
  · simp only [RationalAffineUnit.offset_mul, ← eq]
    linear_combination gap

/-- Making a displacement from zero gives a common right multiple. -/
theorem Carry.right (same : u.multiplier = v.multiplier)
    (ratio : (u.multiplier : ℚ) * x = v.offset - u.offset)
    (make : Carry S 0 x) :
    ∃ f ∈ S, ∃ g ∈ S, u*f = v*g := by
  obtain ⟨f, hf, g, hg, eq, gap⟩ := make
  refine ⟨f, hf, g, hg, ?_⟩
  ext
  · simp [eq, same]
  · simp only [RationalAffineUnit.offset_mul, ← same]
    linear_combination (u.multiplier : ℚ) * gap + ratio

/-- Two available maps a unit apart, of signed binary or ternary slope. -/
structure Radix (S : Submonoid RationalAffineUnit) (r : ℤ) : Prop where
  /-- Absolute base. -/
  base : |r| = 2 ∨ |r| = 3
  /-- Witness maps in the monoid. -/
  pair : ∃ f ∈ S, ∃ g ∈ S, f.multiplier = g.multiplier ∧
    (f.multiplier : ℚ) = r ∧ f.offset - g.offset = 1

private theorem Radix.digit (h : Radix S r) (x : ℚ) {e : ℤ} (small : |e| ≤ 1) :
    Carry S x (r * x + e) := by
  obtain ⟨f, hf, g, hg, same, slope, one⟩ := h.pair
  have bounds := abs_le.mp small
  rcases (show e = 0 ∨ e = 1 ∨ e = -1 by omega) with rfl | rfl | rfl
  · simpa [slope] using Carry.scale hf x
  · refine ⟨f, hf, g, hg, same, ?_⟩
    rw [slope, Int.cast_one]
    linear_combination one
  · refine ⟨g, hg, f, hf, same.symm, ?_⟩
    rw [← same, slope, Int.cast_neg, Int.cast_one]
    linear_combination -one

private theorem divide {m i : ℤ} (base : |r| = 2 ∨ |r| = 3)
    (parity : |r| = 3 → Odd m) (bound : 2 * |i| < m * |r|) :
    ∃ j : ℤ, 2 * |j| < m ∧ |i - r*j| ≤ 1 := by
  have pos : ∃ j : ℤ, 2 * |j| < m ∧ |i - |r| * j| ≤ 1 := by
    rcases base with two | three
    · have size : 2 * |i| < m * 2 := by simpa only [two] using bound
      rw [two]
      refine ⟨if i < 0 then -((-i)/2) else i/2, ?_⟩
      split_ifs with neg
      · rw [abs_of_nonpos (by omega : -(-i / 2) ≤ 0), abs_le]
        have := neg_le_abs i
        omega
      · rw [abs_of_nonneg (by omega : 0 ≤ i / 2), abs_le]
        have := le_abs_self i
        omega
    · have size : 2 * |i| < m * 3 := by simpa only [three] using bound
      obtain ⟨k, hk⟩ := parity three
      rw [three]
      refine ⟨(i+1)/3, ?_, abs_le.mpr (by omega)⟩
      have top := le_abs_self i
      have bot := neg_le_abs i
      rcases le_total 0 ((i+1)/3) with hi | hi
      · rw [abs_of_nonneg hi]
        omega
      · rw [abs_of_nonpos hi]
        omega
  obtain ⟨j, size, gap⟩ := pos
  rcases le_total 0 r with hr | hr
  · exact ⟨j, size, by simpa only [abs_of_nonneg hr] using gap⟩
  · exact ⟨-j, by rwa [abs_neg], by simpa only [abs_of_nonpos hr, neg_mul, mul_neg] using gap⟩

/-- All offsets in the open middle interval, with no parity condition. -/
theorem Radix.fill (h : Radix S r) (x : ℚ) {n : ℕ} {i : ℤ} (bound : 2 * |i| < |r|^n) :
    Carry S x ((r : ℚ)^n * x + i) := by
  induction n generalizing i with
  | zero =>
    have size : 2 * |i| < 1 := by simpa using bound
    have hi := le_abs_self i
    have lo := neg_le_abs i
    simpa [show i = 0 by omega] using Carry.refl S x
  | succ n ih =>
    have parity (three : |r| = 3) : Odd (|r|^n) := by
      rw [three]
      exact Odd.pow (show Odd (3 : ℤ) from ⟨1, rfl⟩)
    obtain ⟨j, size, gap⟩ := divide h.base parity (by rwa [← pow_succ])
    have step := (ih size).trans (h.digit _ gap)
    rw [show (r : ℚ)^(n+1) * x + i =
        r * ((r : ℚ)^n * x + j) + ((i-r*j : ℤ) : ℚ) by
      push_cast
      ring]
    exact step

private theorem period {d h t : ℕ} (pos : 0 < h) (cop : d.Coprime h) :
    ∃ k : ℕ, (h : ℤ) ∣ (d : ℤ)^(2*k) * d^(2*t) - 1 := by
  let m := h.totient
  have enough : t ≤ m * t := Nat.le_mul_of_pos_left t (Nat.totient_pos.mpr pos)
  refine ⟨m*t-t, ?_⟩
  have congr : d^(2*(m*t-t)) * d^(2*t) ≡ 1 [MOD h] := by
    rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel enough,
      show 2*(m*t) = m*(2*t) by ring, pow_mul]
    simpa using (Nat.ModEq.pow_totient cop).pow (2*t)
  simpa using Nat.modEq_iff_dvd.mp congr.symm

private theorem reset {h c d k t : ℕ} (radix : Radix S r) (base : |r| = (d : ℤ))
    (turn : (h : ℤ) ∣ (d : ℤ)^(2*k) * d^(2*t) - 1)
    (small : 2 * d^(2*t) * c < h) :
    Carry S ((d : ℚ)^(2*t) * c / h) (c / (h : ℚ)) := by
  have hd : 1 < d := by have := radix.base; omega
  have hh : 0 < h := by omega
  have size : 2 * (d : ℤ)^(2*t) * c < h := by exact_mod_cast small
  have pd : 0 < (d : ℤ) := by omega
  have ph : 0 < (h : ℤ) := by omega
  have power : r^(2*k) = (d : ℤ)^(2*k) := by
    rw [pow_mul, pow_mul, ← base, sq_abs]
  obtain ⟨e, he⟩ := dvd_mul_of_dvd_left turn (c : ℤ)
  have gain : 0 < (d : ℤ)^(2*k) * d^(2*t) := by positivity
  have nonneg : 0 ≤ e := by
    have paid : 0 ≤ (h : ℤ) * e := by
      rw [← he]
      exact mul_nonneg (by omega) (Int.natCast_nonneg c)
    exact nonneg_of_mul_nonneg_right paid ph
  have price : 2 * |-e| < |r|^(2*k) := by
    rw [abs_neg, abs_of_nonneg nonneg, base]
    have margin := mul_lt_mul_of_pos_left size (show 0 < (d : ℤ)^(2*k) by positivity)
    refine lt_of_mul_lt_mul_left ?_ ph.le
    linarith only [he, margin, Int.natCast_nonneg c]
  have equality : (r : ℚ)^(2*k) * ((d : ℚ)^(2*t) * c / h) + ((-e : ℤ) : ℚ) =
      c / (h : ℚ) := by
    have expand : (r : ℚ)^(2*k) = (d : ℚ)^(2*k) := by exact_mod_cast power
    have debt : ((d : ℚ)^(2*k) * d^(2*t) - 1) * c = h * (e : ℚ) := by exact_mod_cast he
    rw [expand, Int.cast_neg]
    field_simp
    linear_combination debt
  rw [← equality]
  exact radix.fill _ price

/-- Move a bounded numerator from a power of q to the corresponding
power of p, using a fixed digit length for every intermediate denominator. -/
theorem Radix.cross (radix : Radix S r) {d p q t n c : ℕ} (base : |r| = (d : ℤ))
    (hp : 1 < p) (hq : 1 < q) (cop : d.Coprime (p*q))
    (small : 2 * d^(2*t) * c < 2^n) (hb : u ∈ S)
    (slope : (u.multiplier : ℚ) = (d : ℚ)^(2*t) * q / p) :
    Carry S (c / (q : ℚ)^n) (c / (p : ℚ)^n) := by
  obtain ⟨k, turn⟩ := period (t := t) (show 0 < (p*q)^n by positivity) (cop.pow_right n)
  have chain (j i : ℕ) (total : i+j = n) :
      Carry S (c / ((p : ℚ)^i * q^j)) (c / (p : ℚ)^n) := by
    induction j generalizing i with
    | zero =>
      simpa [show i = n by omega] using Carry.refl S (c / (p : ℚ)^n)
    | succ j ih =>
      let h := p^(i+1) * q^j
      have factor : h ∣ (p*q)^n := by
        rw [mul_pow]
        exact mul_dvd_mul (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega))
      have size : 2^n ≤ h := by
        rw [show n = (i+1)+j by omega, pow_add]
        exact Nat.mul_le_mul (Nat.pow_le_pow_left hp _) (Nat.pow_le_pow_left hq _)
      have passes : (h : ℤ) ∣ (d : ℤ)^(2*k) * d^(2*t) - 1 :=
        dvd_trans (by exact_mod_cast factor : (h : ℤ) ∣ (↑((p*q)^n) : ℤ)) turn
      have trip := reset radix base passes (small.trans_le size)
      have shape : (h : ℚ) = (p : ℚ)^(i+1) * q^j := by simp [h]
      have move : Carry S (c / ((p : ℚ)^i * q^(j+1))) ((d : ℚ)^(2*t) * c / h) := by
        have action := Carry.scale hb (c / ((p : ℚ)^i * q^(j+1)))
        rw [show (d : ℚ)^(2*t) * c / h = (u.multiplier : ℚ) * (c / ((p : ℚ)^i * q^(j+1))) by
          rw [slope, shape, pow_succ, pow_succ]
          field_simp]
        exact action
      have step : Carry S (c / (h : ℚ)) (c / (p : ℚ)^n) := by
        rw [shape]
        exact ih (i+1) (by omega)
      exact (move.trans trip).trans step
  simpa using chain n 0 (by omega)

/-- An open invariant set which can be squeezed into any smaller open
patch tests simultaneous right denominators as soon as it tests single ones. -/
theorem simultaneous {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X]
    [ContinuousConstSMul G X] (M : Submonoid G) {C : Set X}
    (openC : IsOpen C) (seed : C.Nonempty)
    (stable : ∀ g ∈ M, ∀ x ∈ C, g • x ∈ C)
    (squeeze : ∀ W : Set X, IsOpen W → W.Nonempty → W ⊆ C →
      ∃ v ∈ M, ∀ x ∈ C, v • x ∈ W)
    (single : ∀ g : G, ∀ x ∈ C, g • x ∈ C → ∃ v ∈ M, g*v ∈ M)
    (s : Finset G) :
    (∃ v ∈ M, ∀ g ∈ s, g*v ∈ M) ↔ ∃ x ∈ C, ∀ g ∈ s, g • x ∈ C := by
  classical
  obtain ⟨a, ha⟩ := seed
  constructor
  · rintro ⟨v, hv, works⟩
    refine ⟨v • a, stable v hv a ha, ?_⟩
    intro g hg
    rw [← mul_smul]
    exact stable _ (works g hg) a ha
  rintro ⟨x, hx, hits⟩
  let W := C ∩ ⋂ g ∈ s, (fun y : X => g • y) ⁻¹' C
  have patch : IsOpen W :=
    openC.inter (isOpen_biInter_finset fun g _ => openC.preimage (continuous_const_smul g))
  have inside : x ∈ W := ⟨hx, Set.mem_iInter₂.mpr hits⟩
  obtain ⟨v, hv, shrinks⟩ := squeeze W patch ⟨x, inside⟩ Set.inter_subset_left
  have clear (t : Finset G) (sub : t ⊆ s) :
      ∃ u ∈ M, ∀ g ∈ t, g*(v*u) ∈ M := by
    induction t using Finset.induction_on with
    | empty => exact ⟨1, M.one_mem, by simp⟩
    | @insert g t _ ih =>
      obtain ⟨u, hu, prev⟩ := ih ((Finset.subset_insert g t).trans sub)
      have member := sub (Finset.mem_insert_self g t)
      have target : (g*(v*u)) • a ∈ C := by
        rw [mul_smul, mul_smul]
        exact Set.mem_iInter₂.mp (shrinks _ (stable u hu a ha)).2 g member
      obtain ⟨k, hk, next⟩ := single _ a ha target
      refine ⟨u*k, M.mul_mem hu hk, ?_⟩
      intro f hf
      rw [← mul_assoc v u k, ← mul_assoc f (v*u) k]
      rcases Finset.mem_insert.mp hf with rfl | rest
      · exact next
      · exact M.mul_mem (prev f rest) hk
  obtain ⟨u, hu, done⟩ := clear s (Finset.Subset.refl s)
  exact ⟨v*u, M.mul_mem hv hu, done⟩

/-- If every beginning at one point can finish at y, any group arrow
into y becomes positive after postcomposition with a positive return.
The return can itself begin with any prescribed map in the monoid. -/
theorem absorb {G X : Type*} [Group G] [MulAction G X] (M : Submonoid G)
    (clear : ∀ g : G, ∃ v ∈ M, v*g ∈ M) {x y z : X}
    (extend : ∀ u ∈ M, ∃ v ∈ M, v • (u • x) = y)
    {g : G} (arrow : g • z = y) (same : ∃ h : G, h • x = z)
    {w : G} (hw : w ∈ M) :
    ∃ k ∈ M, k*w ∈ M ∧ (k*w) • y = y ∧ k*w*g ∈ M := by
  obtain ⟨h, hx⟩ := same
  obtain ⟨v, hv, pos⟩ := clear (w*g)
  obtain ⟨u, hu, lift⟩ := clear (v*(w*g)*h)
  obtain ⟨t, ht, finish⟩ := extend _ lift
  have hk := M.mul_mem ht (M.mul_mem hu hv)
  refine ⟨t*(u*v), hk, M.mul_mem hk hw, ?_, ?_⟩
  · simpa only [mul_smul, hx, arrow] using finish
  · rw [mul_assoc, mul_assoc, mul_assoc]
    exact M.mul_mem ht (M.mul_mem hu pos)

end MatrixMortality.AffineFork
