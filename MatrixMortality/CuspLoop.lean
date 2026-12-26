import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic.Group

/-!
# From reversible orbits to reversible affine slopes

At a point with the same forward and backward orbit, forward loops
generate its whole stabilizer as a group. Two affine loops of slope q
can be normalized to qx and qx+1 when their offsets differ. At any
level one can visit the fixed point of a word with slope a power of q.
Each lap there divides the slope of the round trip by that power.
-/

namespace MatrixMortality.CuspLoop

section Returns

variable {G : Type*} [Group G] {S : Submonoid G} {H : Subgroup G}

/-- Both directions of every coset visit have forward witnesses. -/
def Reversible (S : Submonoid G) (H : Subgroup G) : Prop :=
  ∀ g : G, ∃ a ∈ S, ∃ b ∈ S, g⁻¹ * a ∈ H ∧ b * g ∈ H

/-- The positive returns generate the full stabilizer. -/
theorem Reversible.generates (paths : Reversible S H) (words : Subgroup.closure (S : Set G) = ⊤) :
    H ≤ Subgroup.closure {g : G | g ∈ S ∧ g ∈ H} := by
  let L := Subgroup.closure {g : G | g ∈ S ∧ g ∈ H}
  have loop {g : G} (pos : g ∈ S) (fix : g ∈ H) : g ∈ L :=
    Subgroup.subset_closure ⟨pos, fix⟩
  have cut {g : G} (hg : g ∈ Subgroup.closure (S : Set G)) :
      ∀ u ∈ S, ∀ v ∈ S, v*g*u ∈ H → v*g*u ∈ L := by
    induction hg using Subgroup.closure_induction with
    | mem g pos =>
      exact fun _ p _ q => loop (S.mul_mem (S.mul_mem q pos) p)
    | one =>
      exact fun _ p _ q => loop (S.mul_mem (S.mul_mem q S.one_mem) p)
    | mul g f _ _ left right =>
      intro u p v q fix
      obtain ⟨a, pa, b, pb, toMid, fromMid⟩ := paths (f*u)
      have first : b*f*u ∈ L := right u p b pb (by rwa [mul_assoc])
      have last : v*g*a ∈ L := by
        refine left a pa v q ?_
        have close := H.mul_mem fix toMid
        rwa [show v*(g*f)*u*((f*u)⁻¹*a) = v*g*a by group] at close
      have middle : b*a ∈ L := loop (S.mul_mem pb pa) (by
        have join := H.mul_mem fromMid toMid
        rwa [show b*(f*u)*((f*u)⁻¹*a) = b*a by group] at join)
      have split : v*(g*f)*u = v*g*a*(b*a)⁻¹*(b*f*u) := by group
      exact split.symm ▸ L.mul_mem (L.mul_mem last (L.inv_mem middle)) first
    | inv g _ reverse =>
      intro u p v q fix
      obtain ⟨a, pa, _, _, start, _⟩ := paths (g⁻¹*u)
      obtain ⟨_, _, b, pb, _, finish⟩ := paths u
      have first := loop (S.mul_mem pb p) finish
      have last : v*a ∈ L := loop (S.mul_mem q pa) (by
        have join := H.mul_mem fix start
        rwa [show v*g⁻¹*u*((g⁻¹*u)⁻¹*a) = v*a by group] at join)
      have middle : b*g*a ∈ L := reverse a pa b pb (by
        have join := H.mul_mem finish start
        rwa [show b*u*((g⁻¹*u)⁻¹*a) = b*g*a by group] at join)
      have split : v*g⁻¹*u = v*a*(b*g*a)⁻¹*(b*u) := by group
      exact split.symm ▸ L.mul_mem (L.mul_mem last (L.inv_mem middle)) first
  intro g hg
  have gen : g ∈ Subgroup.closure (S : Set G) := by rw [words]; trivial
  simpa using cut gen 1 S.one_mem 1 S.one_mem (by simpa using hg)

/-- Once every forward loop has an inverse, so does every word. -/
theorem Reversible.inverse (paths : Reversible S H)
    (loops : ∀ g ∈ S, g ∈ H → g⁻¹ ∈ S) {g : G} (pos : g ∈ S) : g⁻¹ ∈ S := by
  obtain ⟨_, _, b, pb, _, ret⟩ := paths g
  have paid := S.mul_mem (loops _ (S.mul_mem pb pos) ret) pb
  rwa [show (b*g)⁻¹*b = g⁻¹ by group] at paid

end Returns

section Cusp

variable {R : Type*} [CommRing R]

private theorem repeat_scale (s : R) (i : ℕ) :
    !![s, 0; 0, 1]^i = !![s^i, 0; 0, 1] := by
  induction i with
  | zero => simp [Matrix.one_fin_two]
  | succ i ih => simp [pow_succ, ih]

private theorem period (finite : ∀ x : R, x ≠ 0 → Finite (R ⧸ Ideal.span {x}))
    {x m : R} (unit : IsUnit x) (level : m ≠ 0) :
    ∃ n : ℕ, m ∣ x^(n+1)-1 := by
  let I := Ideal.span {m}
  have : Finite (R ⧸ I) := finite m level
  have : Finite (R ⧸ I)ˣ := Finite.of_injective _ Units.val_injective
  obtain ⟨u, hu⟩ := unit.map (Ideal.Quotient.mk I)
  have lift : m ∣ x^(orderOf u)-1 := by
    refine Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp ?_)
    rw [map_pow, map_one, ← hu, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one]
    simp
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (orderOf_pos u).ne'
  exact ⟨n, by rwa [hn] at lift⟩

/-- A lower shear at the requested level puts the first eigenline
of a positive affine word at infinity in the new coordinates. -/
theorem cusp (finite : ∀ x : R, x ≠ 0 → Finite (R ⧸ Ideal.span {x}))
    {q L : R} (unit : IsUnit q) (level : L ≠ 0) (free : ∀ n : ℕ, q^(n+1) ≠ 1) :
    ∃ (n : ℕ) (u : R), u ≠ 0 ∧ L ∣ u ∧
      (!![q, 1; 0, 1] * !![q, 0; 0, 1]^n) * !![1, 0; u, 1] =
        !![1, 0; u, 1] * !![1, 1; 0, q^(n+1)] := by
  obtain ⟨n, hn⟩ := period finite unit level
  refine ⟨n, 1-q^(n+1), sub_ne_zero.mpr (free n).symm, ?_, ?_⟩
  · simpa [neg_sub] using dvd_neg.mpr hn
  · rw [repeat_scale, Matrix.mul_fin_two, Matrix.mul_fin_two, Matrix.mul_fin_two,
      pow_succ' q n]
    simp

/-- For every number of laps the first diagonal coefficient of the
round trip is unchanged and the second gains the corresponding power. -/
theorem laps {W M F G : Matrix (Fin 2) (Fin 2) R} {q a b c d e f : R}
    (swap : W*M = M*!![1, 1; 0, q]) (enter : F = M*!![a, b; 0, c])
    (leave : G*M = !![d, e; 0, f]) (k : ℕ) :
    ∃ x : R, G*W^k*F = !![d*a, x; 0, f*q^k*c] := by
  have step : ∃ v : R, W^k*M = M*!![1, v; 0, q^k] := by
    induction k with
    | zero => exact ⟨0, by simp [← Matrix.one_fin_two]⟩
    | succ n ih =>
      obtain ⟨v, hv⟩ := ih
      refine ⟨v+q^n, ?_⟩
      rw [pow_succ', mul_assoc, hv, ← mul_assoc, swap, mul_assoc, Matrix.mul_fin_two]
      simp [pow_succ']
  obtain ⟨v, hv⟩ := step
  refine ⟨d*b+(d*v+e*q^k)*c, ?_⟩
  rw [enter, ← mul_assoc, mul_assoc G, hv, ← mul_assoc, leave,
    Matrix.mul_fin_two, Matrix.mul_fin_two]
  simp

end Cusp

section Slopes

variable {A : Type*} [CommGroup A] {P : Submonoid A} {q : A}

/-- A power of q clears any product of the selected factors and their inverses. -/
private theorem clear {x : A}
    (hx : x ∈ Subgroup.closure {a : A | a ∈ P ∧ q*a⁻¹ ∈ P}) :
    (∃ n : ℕ, x*q^n ∈ P) ∧ (∃ n : ℕ, x⁻¹*q^n ∈ P) := by
  induction hx using Subgroup.closure_induction with
  | mem a ha =>
    exact ⟨⟨0, by simpa using ha.1⟩, ⟨1, by simpa [mul_comm] using ha.2⟩⟩
  | one => exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  | mul a b _ _ left right =>
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := left
    obtain ⟨⟨k, hk⟩, ⟨l, hl⟩⟩ := right
    refine ⟨⟨i+k, ?_⟩, ⟨j+l, ?_⟩⟩
    · rw [pow_add, mul_mul_mul_comm]
      exact P.mul_mem hi hk
    · rw [mul_inv, pow_add, mul_mul_mul_comm]
      exact P.mul_mem hj hl
  | inv a _ prev => exact ⟨prev.2, by simpa using prev.1⟩

/-- A single visit with all laps suffices to invert every slope, even
when the two paths to and from the loop have an unknown combined slope. -/
theorem slopes (span : (P : Set A) ⊆ Subgroup.closure {a : A | a ∈ P ∧ q*a⁻¹ ∈ P})
    {h : A} (visit : ∀ n : ℕ, h*(q^n)⁻¹ ∈ P) {x : A} (hx : x ∈ P) : x⁻¹ ∈ P := by
  have ret : h ∈ P := by simpa using visit 0
  obtain ⟨i, hi⟩ := (clear (span hx)).2
  obtain ⟨j, hj⟩ := (clear (span ret)).2
  have paid := P.mul_mem (P.mul_mem hi hj) (visit (i+j))
  rw [mul_mul_mul_comm x⁻¹, ← pow_add,
    mul_mul_mul_comm _ _ h, mul_inv_cancel, mul_one, mul_assoc, inv_mul_cancel, mul_one] at paid
  exact paid

end Slopes

end MatrixMortality.CuspLoop
