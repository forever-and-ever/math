import MatrixMortality.DiagonalWord
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Ring.Parity

/-!
# A strip of bounded heights

The left boundary is free. Each height may fall by at most one at
the next step; a last fall goes to r. A positive subeigenvector of
the transition matrix gives a lower bound at every length.
-/

namespace MatrixMortality.StripPaths

open Finset PositiveBasis DiagonalWord

private def steps (r i : ℕ) := {j ∈ range (r+2) | i ≤ j+1}

private def join (p : Σ _ : ℕ, List ℕ) := p.1 :: p.2

private theorem injective : Function.Injective join := by
  rintro ⟨i,l⟩ ⟨j,t⟩ eq
  obtain ⟨rfl,rfl⟩ : i = j ∧ l = t := List.cons.inj eq
  rfl

/-- The previous height is i. Start with i = 0. -/
def paths (r : ℕ) : ℕ → ℕ → Finset (List ℕ)
  | 0, _ => {[]}
  | w+1, i => ((steps r i).sigma (paths r w)).image join

private theorem fits {r w i : ℕ} {l : List ℕ} (prev : i ≤ r+1) (walk : l ∈ paths r w i) :
    l.length = w ∧ i ≤ l.getD 0 r + 1 ∧
      ∀ j < w, l.getD j r ≤ r+1 ∧ l.getD j r ≤ l.getD (j+1) r + 1 := by
  induction w generalizing i l with
  | zero =>
    have nil : l = [] := mem_singleton.mp walk
    subst l
    exact ⟨rfl,prev,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ w ih =>
    obtain ⟨⟨a,t⟩,pair,rfl⟩ := mem_image.mp walk
    obtain ⟨step,tail⟩ := mem_sigma.mp pair
    obtain ⟨width,edge⟩ := mem_filter.mp step
    have room : a ≤ r+1 := Nat.le_of_lt_succ (mem_range.mp width)
    obtain ⟨size,first,later⟩ := ih room tail
    refine ⟨congrArg Nat.succ size,edge,?_⟩
    rintro (_ | j) hj
    · exact ⟨room,first⟩
    exact later j (Nat.lt_of_succ_lt_succ hj)

/-- Exact word and offset of a strip path, including its free endpoints. -/
theorem realize {r w a : ℕ} {l : List ℕ} {X Y : Equiv.Perm ℚ} {R N : ℚ}
    (f : Letters X Y a R N) (walk : l ∈ paths r w 0) :
    l.length = w ∧ (∀ j < w, l.getD j r ≤ r+1) ∧
    ∃ W : Equiv.Perm ℚ, Spell X Y (w+r) w W ∧ ∀ z, W z = R^w * (X^r : Equiv.Perm ℚ) z +
      ∑ j ∈ range w, R^j * (1+(N-1)*∑ g ∈ range (l.getD j r), (R^a*N)^g) := by
  obtain ⟨size,_,valid⟩ := fits (Nat.zero_le _) walk
  refine ⟨size,fun j h => (valid j h).1,strip f (fun j => l.getD j r) ?_
    (fun j h => (valid j h).2)⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none size.le]
  rfl

private theorem lower {r b c : ℕ} (v : ℕ → ℕ) (top : ∀ i ≤ r+1, v i ≤ v 0)
    (grow : ∀ i ≤ r+1, b*v i ≤ c * ∑ j ∈ steps r i, v j)
    (w i : ℕ) (hi : i ≤ r+1) : b^w * v i ≤ c^w * (paths r w i).card * v 0 := by
  induction w generalizing i with
  | zero => simpa [paths] using top i hi
  | succ w ih =>
    rw [paths, card_image_of_injective _ injective, card_sigma, pow_succ b, mul_assoc]
    refine (Nat.mul_le_mul_left _ (grow i hi)).trans ?_
    rw [mul_left_comm, Finset.mul_sum, pow_succ' c, mul_assoc c, mul_assoc c,
      Finset.mul_sum (steps r i) (fun j => (paths r w j).card), Finset.sum_mul]
    refine Nat.mul_le_mul_left _ (sum_le_sum fun j hj => ?_)
    exact ih j (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hj).1))

private def mass (i : ℕ) := [1000,1000,723,447,247,123,55,21].getD i 0

/-- Eight allowed heights carry at least 37 bits per 20 positions. -/
theorem eight (w : ℕ) : 2^(37*w) ≤ (paths 6 w 0).card^20 := by
  have top : ∀ i ≤ 7, mass i ≤ mass 0 := by decide
  have grow : ∀ i ≤ 7, 361*mass i ≤ 100 * ∑ j ∈ steps 6 i, mass j := by decide
  have estimate := Nat.le_of_mul_le_mul_right (lower mass top grow w 0 (Nat.zero_le _))
    (show 0 < mass 0 by decide)
  refine Nat.le_of_mul_le_mul_left (c := (100^20)^w) ?_ (Nat.pow_pos (by decide))
  rw [pow_mul, ← mul_pow]
  refine le_trans (Nat.pow_le_pow_left (show 100^20 * 2^37 ≤ 361^20 by decide) w) ?_
  rw [← pow_mul, ← pow_mul 100, mul_comm 20, pow_mul, pow_mul 100, ← mul_pow]
  exact Nat.pow_le_pow_left estimate _

private theorem vanish {I : Type*} {s : Finset I} {m : ℕ} {bit : I → ℕ}
    (small : ∀ i ∈ s, bit i < m) (distinct : Set.InjOn bit ↑s)
    (d : I → ℤ) (digits : ∀ i, d i = 0 ∨ Odd (d i))
    (div : (2 : ℤ)^m ∣ ∑ i ∈ s, 2^(bit i) * d i) :
    ∀ i ∈ s, d i = 0 := by
  classical
  intro i hi
  by_contra bad
  obtain ⟨j,mj,least⟩ := exists_min_image {k ∈ s | d k ≠ 0} bit
    ⟨i,mem_filter.mpr ⟨hi,bad⟩⟩
  obtain ⟨hj,nz⟩ := mem_filter.mp mj
  have rest : (2 : ℤ)^(bit j+1) ∣ ∑ k ∈ s.erase j, 2^(bit k)*d k := by
    refine dvd_sum fun k hk => ?_
    obtain ⟨ne,inside⟩ := mem_erase.mp hk
    by_cases zero : d k = 0
    · simp [zero]
    have lt : bit j < bit k := lt_of_le_of_ne (least k (mem_filter.mpr ⟨inside,zero⟩))
      (fun eq => ne (distinct inside hj eq.symm))
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ lt) _
  have full := dvd_trans (pow_dvd_pow (2 : ℤ) (show bit j+1 ≤ m from small j hj)) div
  rw [← sum_erase_add _ _ hj] at full
  have term := (dvd_add_right rest).mp full
  rw [pow_succ,
    mul_dvd_mul_iff_left (pow_ne_zero (bit j) (by decide : (2 : ℤ) ≠ 0))] at term
  obtain ⟨u,hu⟩ := term
  obtain ⟨v,hv⟩ := (digits j).resolve_left nz
  omega

/-- Read one digit per cell after dividing out the common swap factor.
Here x and y are the odd parts of the steps along and up the strip. -/
def address (r a w : ℕ) (x y : ℤ) (l : List ℕ) :=
  ∑ z ∈ range w ×ˢ range (r+1), (2 : ℤ)^(z.1+a*z.2) *
    (if z.2 < l.getD z.1 r then x^z.1*y^z.2 else 0)

theorem separate {r a w : ℕ} {x y : ℤ} {l t : List ℕ}
    (narrow : w ≤ a) (row : Odd x) (rise : Odd y)
    (left : l ∈ paths r w 0) (right : t ∈ paths r w 0)
    (tie : address r a w x y l ≡ address r a w x y t [ZMOD 2^(w+a*r)]) : l = t := by
  obtain ⟨hl,_,lo⟩ := fits (Nat.zero_le _) left
  obtain ⟨ht,_,hi⟩ := fits (Nat.zero_le _) right
  let s := range w ×ˢ range (r+1)
  let bit (z : ℕ × ℕ) := z.1+a*z.2
  have inside (z) (hz : z ∈ s) : z.1 < w ∧ z.2 ≤ r := by
    simpa only [s, mem_product, mem_range, Nat.lt_succ_iff] using hz
  have small (z) (hz : z ∈ s) : bit z < w+a*r :=
    Nat.add_lt_add_of_lt_of_le (inside z hz).1 (Nat.mul_le_mul_left a (inside z hz).2)
  have apart (z u) (hz : z ∈ s) (hu : u ∈ s) (lt : z.2 < u.2) : bit z < bit u := by
    have h := Nat.mul_le_mul_left a (show z.2+1 ≤ u.2 from lt)
    rw [Nat.mul_succ] at h
    have bound := (inside z hz).1
    dsimp only [bit]
    omega
  have inj : Set.InjOn bit ↑s := by
    intro z hz u hu eq
    rcases lt_trichotomy z.2 u.2 with smaller | same | larger
    · exact (apart z u hz hu smaller).ne eq |>.elim
    · dsimp only [bit] at eq
      rw [same] at eq
      exact Prod.ext (Nat.add_right_cancel eq) same
    exact (apart u z hu hz larger).ne eq.symm |>.elim
  let digit (p : List ℕ) (z : ℕ × ℕ) :=
    if z.2 < p.getD z.1 r then x^z.1*y^z.2 else 0
  let d (z) := digit t z - digit l z
  have valid (z) : d z = 0 ∨ Odd (d z) := by
    have unit := (row.pow (n := z.1)).mul (rise.pow (n := z.2))
    dsimp only [d,digit]
    split_ifs <;> simp [unit]
  have total : (2 : ℤ)^(w+a*r) ∣ ∑ z ∈ s, 2^(bit z)*d z := by
    simp only [d, mul_sub, sum_sub_distrib]
    exact Int.modEq_iff_dvd.mp tie
  have matchCell := vanish small inj d valid total
  refine List.ext_getElem (hl.trans ht.symm) fun i il it => ?_
  have iw : i < w := il.trans_eq hl
  have cut (g : ℕ) (hg : g ≤ r) : g < t[i] ↔ g < l[i] := by
    have eq := sub_eq_zero.mp (matchCell (i,g)
      (mem_product.mpr ⟨mem_range.mpr iw,mem_range.mpr (Nat.lt_succ_iff.mpr hg)⟩))
    have nz : x^i*y^g ≠ 0 := by
      obtain ⟨u,eq⟩ := (row.pow (n := i)).mul (rise.pow (n := g))
      omega
    simp only [digit, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem il,
      List.getElem?_eq_getElem it, Option.getD_some] at eq
    by_cases a₁ : g < t[i]
    · by_cases a₂ : g < l[i]
      · exact iff_of_true a₁ a₂
      rw [if_pos a₁, if_neg a₂] at eq
      exact (nz eq).elim
    by_cases a₂ : g < l[i]
    · rw [if_neg a₁, if_pos a₂] at eq
      exact (nz eq.symm).elim
    exact iff_of_false a₁ a₂
  have a₁ := (lo i iw).1
  have a₂ := (hi i iw).1
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem il,
    List.getElem?_eq_getElem it, Option.getD_some] at a₁ a₂
  rcases lt_trichotomy l[i] t[i] with less | eq | more
  · exact (lt_irrefl _ ((cut l[i] (by omega)).mp less)).elim
  · exact eq
  exact (lt_irrefl _ ((cut t[i] (by omega)).mpr more)).elim

end MatrixMortality.StripPaths
