import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Finite precision on the rational line

The small parameter q need not be the prime itself. A place records just
the subring and the inversion rule used by the reader. In particular,
coefficients known only to be integral may be used as reference values.
-/

namespace MatrixMortality.ReturnHinge

/-- A rational coefficient ring in which q is small and two is invertible. -/
structure Place (q : ℚ) where
  /-- The coefficient ring. -/
  ring : Subring ℚ
  /-- The scale of the expansion. -/
  small : q ∈ ring
  /-- Two is a unit. -/
  half : (2 : ℚ)⁻¹ ∈ ring
  /-- The principal ideal is proper. -/
  proper : ∀ e ∈ ring, 1+q*e ≠ 0
  /-- Inversion at one. -/
  lift : ∀ e ∈ ring, (1+q*e)⁻¹ ∈ ring

/-- The expansion of x agrees with a through order n−1. -/
structure Reads {q : ℚ} (s : Place q) (n : ℕ) (x a : ℚ) : Prop where
  /-- The reference value is integral. -/
  ref : a ∈ s.ring
  /-- The remainder starts at order n. -/
  error : ∃ e ∈ s.ring, x = a+q^n*e

namespace Reads

variable {q x y a b : ℚ} {m n : ℕ} {s : Place q}

theorem exact_of (h : x ∈ s.ring) : Reads s n x x :=
  ⟨h,0,s.ring.zero_mem,by ring⟩

theorem zero : Reads s n 0 0 := exact_of s.ring.zero_mem

theorem one : Reads s n 1 1 := exact_of s.ring.one_mem

theorem scale : Reads s n q q := exact_of s.small

theorem tail (k : ℕ) : Reads s k (q^k) 0 :=
  ⟨s.ring.zero_mem,1,s.ring.one_mem,by ring⟩

theorem integral (h : Reads s n x a) : x ∈ s.ring := by
  obtain ⟨e,he,eq⟩ := h.error
  rw [eq]
  exact s.ring.add_mem h.ref (s.ring.mul_mem (s.ring.pow_mem s.small _) he)

theorem lower (h : Reads s n x a) (le : m ≤ n) : Reads s m x a := by
  obtain ⟨e,he,eq⟩ := h.error
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  exact ⟨h.ref,q^k*e,s.ring.mul_mem (s.ring.pow_mem s.small _) he,
    by rw [eq,pow_add,mul_assoc]⟩

theorem trans (h : Reads s n x a) (k : Reads s n a b) : Reads s n x b := by
  obtain ⟨e,he,eq⟩ := h.error
  obtain ⟨d,hd,line⟩ := k.error
  exact ⟨k.ref,d+e,s.ring.add_mem hd he,by rw [eq,line]; ring⟩

theorem symm (h : Reads s n x a) : Reads s n a x := by
  obtain ⟨e,he,eq⟩ := h.error
  exact ⟨h.integral,-e,s.ring.neg_mem he,by rw [eq]; ring⟩

theorem add (h : Reads s n x a) (k : Reads s n y b) : Reads s n (x+y) (a+b) := by
  obtain ⟨e,he,eq⟩ := h.error
  obtain ⟨d,hd,line⟩ := k.error
  exact ⟨s.ring.add_mem h.ref k.ref,e+d,s.ring.add_mem he hd,by rw [eq,line]; ring⟩

theorem neg (h : Reads s n x a) : Reads s n (-x) (-a) := by
  obtain ⟨e,he,eq⟩ := h.error
  exact ⟨s.ring.neg_mem h.ref,-e,s.ring.neg_mem he,by rw [eq]; ring⟩

theorem sub (h : Reads s n x a) (k : Reads s n y b) : Reads s n (x-y) (a-b) := by
  rw [sub_eq_add_neg,sub_eq_add_neg a]
  exact h.add k.neg

theorem mul (h : Reads s n x a) (k : Reads s n y b) : Reads s n (x*y) (a*b) := by
  obtain ⟨e,he,eq⟩ := h.error
  obtain ⟨d,hd,line⟩ := k.error
  exact ⟨s.ring.mul_mem h.ref k.ref,e*y+a*d,
    s.ring.add_mem (s.ring.mul_mem he k.integral) (s.ring.mul_mem h.ref hd),
    by rw [eq,line]; ring⟩

theorem pow (h : Reads s n x a) (i : ℕ) : Reads s n (x^i) (a^i) := by
  induction i with
  | zero => rw [pow_zero,pow_zero]; exact one
  | succ i ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem shift (h : Reads s n x a) (k : ℕ) : Reads s (k+n) (q^k*x) (q^k*a) := by
  obtain ⟨e,he,eq⟩ := h.error
  exact ⟨s.ring.mul_mem (s.ring.pow_mem s.small k) h.ref,e,he,
    by rw [eq,pow_add]; ring⟩

theorem alter (h : Reads s n x a) (e : a = b) : Reads s n x b := e ▸ h

theorem coarsen (h : Reads s n x a) (le : m ≤ n) (low : Reads s m a b) :
    Reads s m x b := (h.lower le).trans low

theorem vanish (h : Reads s n x 0) (k : Reads s m y 0) : Reads s (n+m) (x*y) 0 := by
  obtain ⟨e,he,eq⟩ := h.error
  obtain ⟨d,hd,line⟩ := k.error
  exact ⟨s.ring.zero_mem,e*d,s.ring.mul_mem he hd,by rw [eq,line,pow_add]; ring⟩

theorem factor (h : Reads s (n+m) x (q^n*a)) (ha : a ∈ s.ring) :
    ∃ v, x = q^n*v ∧ Reads s m v a := by
  obtain ⟨e,he,eq⟩ := h.error
  exact ⟨a+q^m*e,by rw [eq,pow_add]; ring,ha,e,he,rfl⟩

theorem lead (h : Reads s (n+1) x (q^n*a)) (ha : a ∈ s.ring) (k : Reads s 1 y b) :
    Reads s (n+1) (x*y) (q^n*(a*b)) := by
  obtain ⟨v,rfl,hv⟩ := h.factor ha
  rw [mul_assoc]
  exact (hv.mul k).shift n

theorem unit (h : Reads s 1 x 1) : x ≠ 0 ∧ x⁻¹ ∈ s.ring := by
  obtain ⟨e,he,eq⟩ := h.error
  rw [eq,pow_one]
  exact ⟨s.proper e he,s.lift e he⟩

theorem inv (h : Reads s n x a) (pos : 1 ≤ n) (nz : a ≠ 0) (u : a⁻¹ ∈ s.ring) :
    Reads s n x⁻¹ a⁻¹ := by
  have ratio : Reads s 1 (x*a⁻¹) 1 := by
    simpa only [mul_inv_cancel₀ nz] using (h.lower pos).mul (exact_of u)
  obtain ⟨hne,hu⟩ := ratio.unit
  have xn := left_ne_zero_of_mul hne
  have invx : x⁻¹ ∈ s.ring := by
    have eq : (x*a⁻¹)⁻¹*a⁻¹=x⁻¹ := by field_simp
    exact eq ▸ s.ring.mul_mem hu u
  obtain ⟨e,he,eq⟩ := h.error
  refine ⟨u,-e*x⁻¹*a⁻¹,s.ring.mul_mem (s.ring.mul_mem (s.ring.neg_mem he) invx) u,?_⟩
  field_simp
  rw [eq]
  ring

theorem div (h : Reads s n x a) (k : Reads s n y b)
    (pos : 1 ≤ n) (nz : b ≠ 0) (u : b⁻¹ ∈ s.ring) : Reads s n (x/y) (a/b) := by
  rw [div_eq_mul_inv,div_eq_mul_inv a]
  exact h.mul (k.inv pos nz u)

theorem cancel (hq : q ≠ 0) (ha : a ∈ s.ring)
    (h : Reads s (m+n) (q^m*x) (q^m*a)) : Reads s n x a := by
  obtain ⟨e,he,eq⟩ := h.error
  refine ⟨ha,e,he,mul_left_cancel₀ (pow_ne_zero m hq) ?_⟩
  rw [mul_add,← mul_assoc,← pow_add,eq]

end Reads
end MatrixMortality.ReturnHinge
