import MatrixMortality.ReturnBoundary

/-!
# Uniform bounds for delayed terms

All charges are independent of the physical scale. The prime and
the real bound must be checked on the same remaining quotient.
-/

namespace MatrixMortality.ReturnHinge

/-- The ball of radius B in the coefficient ring. -/
structure Meter {q : ℚ} (s : Place q) (B x : ℚ) : Prop where
  /-- At the test prime. -/
  mem : x ∈ s.ring
  /-- Over the reals. -/
  size : |x| ≤ B

/-- A remainder in digit units, not physical powers of q. -/
def Deferred {q : ℚ} (s : Place q) (B : ℚ) (n : ℕ) (x : ℚ) :=
  ∃ y, Meter s B y ∧ x = (q^7)^n*y

variable {q x y z B C : ℚ} {s : Place q} {m n : ℕ}

namespace Meter

theorem relax (h : Meter s B x) (le : B ≤ C) : Meter s C x := ⟨h.mem,h.size.trans le⟩

theorem add (a : Meter s B x) (b : Meter s C y) : Meter s (B+C) (x+y) :=
  ⟨s.ring.add_mem a.mem b.mem,Cap.add a.size b.size⟩

theorem sub (a : Meter s B x) (b : Meter s C y) : Meter s (B+C) (x-y) :=
  ⟨s.ring.sub_mem a.mem b.mem,Cap.sub a.size b.size⟩

theorem neg (a : Meter s B x) : Meter s B (-x) := ⟨s.ring.neg_mem a.mem,Cap.neg a.size⟩

theorem mul (a : Meter s B x) (b : Meter s C y) : Meter s (B*C) (x*y) :=
  ⟨s.ring.mul_mem a.mem b.mem,Cap.mul a.size b.size⟩

theorem pow (a : Meter s B x) (k : ℕ) : Meter s (B^k) (x^k) :=
  ⟨s.ring.pow_mem a.mem k,Cap.pow a.size k⟩

theorem zero : Meter s 0 0 := ⟨s.ring.zero_mem,by simp⟩

theorem one : Meter s 1 1 := ⟨s.ring.one_mem,Cap.one⟩

theorem scale (small : |q| ≤ 1) (n : ℕ) : Meter s 1 (q^n) :=
  ⟨s.ring.pow_mem s.small _,by simpa [Cap] using Cap.pow small n⟩

theorem power (a : Meter s 1 x) (k : ℕ) : Meter s 1 (x^k) :=
  (a.pow k).relax (by simp)

theorem damp (a : Meter s B x) (b : Meter s 1 y) : Meter s B (y*x) :=
  (b.mul a).relax (by simp)

theorem shelter {B : ℕ} (a : Meter s B x) : Shelter s B 0 x :=
  .rest a.mem (a.size.trans (by linarith [(abs_nonneg _).trans a.size]))

theorem later (a : Meter s B x) (n : ℕ) : Deferred s B n ((q^7)^n*x) :=
  ⟨x,a,rfl⟩

end Meter

namespace Deferred

theorem relax (h : Deferred s B n x) (le : B ≤ C) : Deferred s C n x := by
  obtain ⟨y,a,line⟩ := h
  exact ⟨y,a.relax le,line⟩

theorem add (a : Deferred s B n x) (b : Deferred s C n y) : Deferred s (B+C) n (x+y) := by
  obtain ⟨u,h,rfl⟩ := a
  obtain ⟨v,k,rfl⟩ := b
  exact ⟨_,h.add k,by rw [mul_add]⟩

theorem neg (a : Deferred s B n x) : Deferred s B n (-x) := by
  obtain ⟨u,h,rfl⟩ := a
  exact ⟨_,h.neg,by rw [mul_neg]⟩

theorem sub (a : Deferred s B n x) (b : Deferred s C n y) : Deferred s (B+C) n (x-y) :=
  sub_eq_add_neg x y ▸ a.add b.neg

theorem mul (a : Deferred s B n x) (b : Meter s C y) : Deferred s (B*C) n (x*y) := by
  obtain ⟨u,h,rfl⟩ := a
  exact ⟨_,h.mul b,by rw [mul_assoc]⟩

theorem lower (a : Deferred s B n x) (small : |q| ≤ 1) (le : m ≤ n) :
    Deferred s B m x := by
  obtain ⟨u,h,rfl⟩ := a
  exact ⟨_,h.damp ((Meter.scale small 7).power (n-m)),by
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le le]⟩

theorem power (s : Place q) (small : |q| ≤ 1) (le : m ≤ n) :
    Deferred s 1 m ((q^7)^n) :=
  (show Deferred s 1 n ((q^7)^n) from ⟨1,.one,by ring⟩).lower small le

theorem total (a : Deferred s B n x) (small : |q| ≤ 1) : Meter s B x := by
  obtain ⟨_,h,rfl⟩ := a
  exact h.damp ((Meter.scale small 7).power n)

theorem error (a : Deferred s B n (x-y)) (mem : y ∈ s.ring) :
    Reads s (7*n) x y := by
  obtain ⟨_,h,e⟩ := a
  exact ⟨mem,_,h.mem,by rw [pow_mul,← e]; ring⟩

theorem cost (a : Deferred s B n x) (small : |q| ≤ 1) (pos : 1 ≤ n) :
    |x| ≤ |q| * B := by
  obtain ⟨u,h,rfl⟩ := a.lower small pos
  have high := Cap.mul (le_refl |q|) (Meter.damp h (Meter.scale small 6)).size
  rw [pow_one,show q^7*u = q*(q^6*u) by ring]
  exact high

theorem inverse (a : Deferred s B 1 (x-1)) (small : |q| ≤ 1)
    (pay : |q| * B ≤ 1/2) : x ≠ 0 ∧ Meter s 2 x⁻¹ := by
  have u := ((a.error s.ring.one_mem).lower (by decide)).unit
  have pos : 1/2 ≤ |x| := by
    have bound := abs_sub x (x-1)
    rw [sub_sub_cancel,abs_one] at bound
    linarith only [bound,(a.cost small le_rfl).trans pay]
  refine ⟨u.1,u.2,?_⟩
  rw [abs_inv,inv_eq_one_div,div_le_iff₀ (by linarith : 0 < |x|)]
  linarith

end Deferred
end MatrixMortality.ReturnHinge
