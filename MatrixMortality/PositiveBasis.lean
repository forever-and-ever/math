import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Ring

/-!
# Unimodular changes of two forward generators

Take two nonnegative count columns forming a basis. The words
can be chosen to preserve a second monoid too: keep the first
generator forward and turn the second one around.
-/

namespace MatrixMortality.PositiveBasis

variable {G : Type*} [Group G] {x y t c d : G} {i j k l : ℕ}

/-- A forward word with the two prescribed occurrence counts. -/
inductive Spell (x y : G) : ℕ → ℕ → G → Prop
  | empty : Spell x y 0 0 1
  | left : Spell x y 1 0 x
  | right : Spell x y 0 1 y
  | mul {i k j l : ℕ} {a b : G} :
      Spell x y i k a → Spell x y j l b → Spell x y (i+j) (k+l) (a*b)

/-- Two nonnegative rows of determinant one can be subtracted unless
they already form the identity matrix. -/
theorem pivot (det : i*l = j*k+1) :
    (i ≤ k ∧ j ≤ l) ∨ (k ≤ i ∧ l ≤ j) ∨ (i = 1 ∧ j = 0 ∧ k = 0 ∧ l = 1) := by
  rcases le_or_gt i k with left | right
  · exact Or.inl ⟨left, le_of_not_gt fun bad => by
      have := Nat.mul_le_mul left bad.le
      rw [mul_comm k j] at this
      omega⟩
  rcases le_or_gt l j with lo | hi
  · exact Or.inr (Or.inl ⟨right.le, lo⟩)
  have bound := Nat.mul_le_mul (show k+1 ≤ i by omega) (show j+1 ≤ l by omega)
  rw [add_mul, mul_add, one_mul, mul_one, mul_comm k j] at bound
  have kj : k = 0 ∧ j = 0 := by omega
  rw [kj.1, mul_zero, zero_add] at det
  exact Or.inr (Or.inr ⟨Nat.eq_one_of_mul_eq_one_right det, kj.2, kj.1,
    Nat.eq_one_of_mul_eq_one_left det⟩)

/-- Forward words for a basis; also recover the old pair without
subtraction from the new pair after reversing the second generator. -/
structure Basis (x y t d : G) (i j k l : ℕ) : Prop where
  first : Spell x y i k t
  second : Spell x y j l d
  recover : ∀ P : G → Prop, (∀ a b, P a → P b → P (a*b)) →
    P t → P d⁻¹ → P x ∧ P y⁻¹
  commute : Commute t d → Commute x y

private theorem Basis.left (b : Basis x y t d i j k l) :
    Basis x y (t*d) d (i+j) j (k+l) l where
  first := b.first.mul b.second
  second := b.second
  recover := by
    intro P closed pt pd
    exact b.recover P closed (by simpa using closed _ _ pt pd) pd
  commute := by
    intro same
    have eq : t*d*d = d*(t*d) := same
    exact b.commute (mul_right_cancel (eq.trans (mul_assoc _ _ _).symm))

private theorem Basis.right (b : Basis x y t c i j k l) :
    Basis x y t (t*c) i (i+j) k (k+l) where
  first := b.first
  second := b.first.mul b.second
  recover := by
    intro P closed pt pc
    exact b.recover P closed pt (by simpa [mul_assoc] using closed _ _ pc pt)
  commute := by
    intro same
    have eq : t*(t*c) = t*c*t := same
    exact b.commute (mul_left_cancel (eq.trans (mul_assoc _ _ _)))

/-- Every nonnegative basis of determinant one has a forward realization. -/
theorem realize (x y : G) (det : i*l = j*k+1) : ∃ t d, Basis x y t d i j k l := by
  induction size : i+j+k+l using Nat.strong_induction_on generalizing i j k l with
  | h n ih =>
    have ip : 0 < i := Nat.pos_of_mul_pos_right (by omega : 0 < i*l)
    have lp : 0 < l := Nat.pos_of_mul_pos_left (by omega : 0 < i*l)
    rcases pivot (show i*l = k*j+1 by rwa [mul_comm k j]) with
      ⟨ij, kl⟩ | ⟨ji, lk⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · have small : i*(l-k) = (j-i)*k+1 := by
        rw [Nat.mul_sub, Nat.sub_mul]
        have := Nat.mul_le_mul_right k ij
        omega
      obtain ⟨t, c, b⟩ := ih _ (by omega : i+(j-i)+k+(l-k) < n) small rfl
      have w := b.right
      rw [Nat.add_sub_of_le ij, Nat.add_sub_of_le kl] at w
      exact ⟨_, _, w⟩
    · have small : (i-j)*l = j*(k-l)+1 := by
        rw [Nat.sub_mul, Nat.mul_sub]
        have := Nat.mul_le_mul_left j lk
        omega
      obtain ⟨t, d, b⟩ := ih _ (by omega : i-j+j+(k-l)+l < n) small rfl
      have w := b.left
      rw [Nat.sub_add_cancel ji, Nat.sub_add_cancel lk] at w
      exact ⟨_, _, w⟩
    · exact ⟨x, y, .left, .right, fun _ _ a b => ⟨a,b⟩, id⟩

private theorem Basis.grow (b : Basis x y t c i j k l) (e : ℕ) :
    Basis x y t (c*t^e) i (j+e*i) k (l+e*k) := by
  induction e with
  | zero => simpa using b
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, Nat.succ_mul, Nat.succ_mul, ← add_assoc, ← add_assoc]
    refine ⟨b.first, ih.second.mul b.first, ?_, ?_⟩
    · intro P closed pt pc
      exact ih.recover P closed pt (by simpa [← mul_assoc] using closed _ _ pt pc)
    · intro same
      have eq : t*(c*t^e*t) = c*t^e*t*t := same
      exact ih.commute (mul_right_cancel ((mul_assoc _ _ _).trans eq))

/-- Repetition multiplies both counts by the same factor. -/
theorem Spell.pow (w : Spell x y i k t) (e : ℕ) :
    Spell x y (e*i) (e*k) (t^e) := by
  induction e with
  | zero => simpa using (Spell.empty : Spell x y 0 0 1)
  | succ e ih =>
    rw [pow_succ, Nat.succ_mul, Nat.succ_mul]
    exact ih.mul w

/-- Slide up to e copies of the first word across the other factor.
Every resulting spelling has the second count column. -/
theorem fan (x y : G) (det : i*l = j*k+1) {e : ℕ} (ij : e*i ≤ j) (kl : e*k ≤ l)
    (distinct : ¬Commute x y) :
    ∃ t c, Basis x y t (c*t^e) i j k l ∧ ¬Commute t c ∧
      ∀ s ≤ e, Spell x y j l (t^s*c*t^(e-s)) := by
  have small : i*(l-e*k) = (j-e*i)*k+1 := by
    rw [Nat.mul_sub, Nat.sub_mul, show i*(e*k) = e*i*k by ring]
    have := Nat.mul_le_mul_right k ij
    omega
  obtain ⟨t, c, b⟩ := realize x y small
  have f := b.grow e
  rw [Nat.sub_add_cancel ij, Nat.sub_add_cancel kl] at f
  refine ⟨t, c, f, fun h => distinct (b.commute h), fun s hs => ?_⟩
  have w := ((b.first.pow s).mul b.second).mul (b.first.pow (e-s))
  rw [Nat.sub_mul, Nat.sub_mul, show s*i+(j-e*i)+(e*i-s*i) = j by
        have := Nat.mul_le_mul_right i hs
        omega,
      show s*k+(l-e*k)+(e*k-s*k) = l by
        have := Nat.mul_le_mul_right k hs
        omega] at w
  exact w

end MatrixMortality.PositiveBasis
