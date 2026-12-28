import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Charging a signed path to one component

A cocycle trivial on the forward returns admits a potential on
the component. Two fixed end paths let that potential test a
middle word of unbounded length. Summing the transported values
over a finite coset space removes the end labels.
-/

namespace MatrixMortality.OrbitCharge

variable {G X : Type*} [Group G] [MulAction G X]

/-- An integer increment read at the source of an action. -/
structure Meter (G X : Type*) [Group G] [MulAction G X] where
  /-- The cost of one group element applied at a given point. -/
  step : G → X → ℤ
  add : ∀ g h x, step (g*h) x = step g (h • x) + step h x

variable (c : Meter G X)

/-- The potential accounts for this step. -/
def Pays (f : X → ℤ) (g : G) (x : X) : Prop :=
  f (g • x) = f x + c.step g x

/-- Positive loops suffice: no inverse need act on the component. -/
theorem potential (M : Submonoid G) (S : Set X) (p : X)
    (go : ∀ x ∈ S, ∃ g ∈ M, g • p = x)
    (back : ∀ x ∈ S, ∃ g ∈ M, g • x = p)
    (flat : ∀ g ∈ M, g • p = p → c.step g p = 0) :
    ∃ f : X → ℤ, ∀ g ∈ M, ∀ x ∈ S, g • x ∈ S → Pays c f g x := by
  classical
  choose path pos hit using go
  let f (x : X) : ℤ := if h : x ∈ S then c.step (path x h) p else 0
  refine ⟨f,fun g hg x hx hy => ?_⟩
  obtain ⟨r,hr,returning⟩ := back (g • x) hy
  have direct := flat (r * path (g • x) hy) (M.mul_mem hr (pos _ hy))
    (by rw [mul_smul, hit, returning])
  have indirect := flat (r * (g * path x hx)) (M.mul_mem hr (M.mul_mem hg (pos _ hx)))
    (by rw [mul_smul, mul_smul, hit, returning])
  rw [c.add, hit] at direct
  rw [c.add, c.add g, mul_smul, hit] at indirect
  simp only [Pays, f, dif_pos hx, dif_pos hy]
  linarith

/-- Read the left connector backwards from the destination. -/
theorem bridge {f : X → ℤ} {u s t : G} {x : X}
    (right : Pays c f t x) (middle : Pays c f u (t • x))
    (left : Pays c f s⁻¹ ((s*u*t) • x)) :
    Pays c f (s*u*t) x := by
  have undo : c.step s⁻¹ ((s*u*t) • x) + c.step (s*u*t) x =
      c.step u (t • x) + c.step t x := by
    rw [← c.add, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, c.add]
  unfold Pays at right middle left ⊢
  rw [mul_smul, mul_smul, inv_smul_smul] at left
  rw [mul_smul, mul_smul] at undo ⊢
  linarith

variable {ι : Type*} [Fintype ι]

/-- The total over frames, corrected for the cost of entering each. -/
def total (a : ι → G) (f : X → ℤ) (x : X) :=
  ∑ i, (f (a i • x) - c.step (a i) x)

/-- A step permuting the frames adds its own increment once per frame. -/
theorem transfer (a : ι → G) (f : X → ℤ) (x : X) (g : G)
    (σ : Equiv.Perm ι) (h : ι → G)
    (factor : ∀ i, a i * g = h i * a (σ i))
    (pay : ∀ i, Pays c f (h i) (a (σ i) • x)) :
    total c a f (g • x) = total c a f x + Fintype.card ι * c.step g x := by
  have line (i : ι) : f (a i • g • x) - c.step (a i) (g • x) =
      f (a (σ i) • x) - c.step (a (σ i)) x + c.step g x := by
    have change := c.add (a i) g x
    rw [factor, c.add] at change
    rw [smul_smul, factor, mul_smul, pay i]
    linarith
  unfold total
  simp_rw [line]
  rw [Finset.sum_add_distrib, Equiv.sum_comp σ (fun i => f (a i • x) - c.step (a i) x),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

open Finset

/-- A strictly descending charge between adjacent unmarked states
forces at least one mark per period, including for short cycles. -/
theorem toll {A : Type*} [Fintype A] (T : A → A) (inj : Function.Injective T)
    {n : ℕ} (live : 0 < n) (round : ∀ x, T^[n] x = x) (bad : Finset A)
    (f : A → ℤ) (drop : ∀ x, x ∉ bad → T x ∉ bad → f (T x) < f x) :
    Fintype.card A ≤ n * bad.card := by
  classical
  let spots (i : ℕ) := univ.filter fun x => T^[i] x ∈ bad
  have small (i : ℕ) : (spots i).card ≤ bad.card :=
    card_le_card_of_injOn _ (fun x hx => (mem_filter.mp hx).2) (inj.iterate i).injOn
  have covered : univ ⊆ (range n).biUnion spots := by
    intro x _
    by_contra absent
    have clean (i : ℕ) (hi : i < n) : T^[i] x ∉ bad := fun mark =>
      absent (mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_filter.mpr ⟨mem_univ x,mark⟩⟩)
    have safe (i : ℕ) (hi : i ≤ n) : T^[i] x ∉ bad := by
      rcases hi.eq_or_lt with eq | lt
      · rw [eq, round]
        exact clean 0 live
      · exact clean i lt
    have down (i : ℕ) (hi : i ≤ n) : f (T^[i] x) + i ≤ f x := by
      induction i with
      | zero => simp
      | succ i ih =>
        have lt := Nat.le_of_succ_le hi
        have next : T (T^[i] x) ∉ bad := by
          rw [← Function.iterate_succ_apply' T i x]
          exact safe _ hi
        have step := drop _ (safe i lt) next
        rw [Function.iterate_succ_apply']
        have old := ih lt
        omega
    have last := down n le_rfl
    rw [round] at last
    omega
  have count := (card_le_card covered).trans (card_biUnion_le.trans
    (sum_le_card_nsmul _ _ _ (fun i _ => small i)))
  simpa only [card_univ, card_range, smul_eq_mul] using count

end MatrixMortality.OrbitCharge
