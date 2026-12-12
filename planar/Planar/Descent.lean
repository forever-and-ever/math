import Planar.Mark

/-!
# Choosing a representative of a slot

From a high landing one can subtract the translation until the next
inverse operation is integral on the slot. Only the two small divisors
2 and 3 need adjustment; the corresponding numerators are −1 modulo these divisors.
-/

namespace Planar.Shuttle.Scale
open Mortality OneCounter

/-- A high lift of the starting residue. -/
abbrev startSlot := 1847833691214965441602501352403588

theorem first_slot : angle startSlot=start := by decide

theorem start_bounds : 200*stepSize≤startSlot ∧ startSlot≤limit := by decide

variable {t j m p a b y : Nat} {g : Scale}

/-- An integral representative for a given inverse action. -/
theorem select (r : Ratio) (t : Nat) :
    ∃ s j, s<3*stepSize ∧ s ≡ t [MOD stepSize] ∧ r.den*s+cost r=r.num*j ∧
      200*stepSize≤j ∧ j≤limit := by
  let x := t%stepSize
  let k := (r.den*x+cost r)%r.num
  let s := x+k*stepSize
  have small : x<stepSize := Nat.mod_lt _ stepSize_pos
  have bit : k≤2 := by
    have h : k<r.num := Nat.mod_lt _ (num_pos r)
    cases r <;> simp only [Ratio.num] at h <;> omega
  have low : s<3*stepSize := by
    have space := Nat.mul_le_mul_right stepSize bit
    unfold s; omega
  have same : s ≡ t [MOD stepSize] := by
    have rem : x ≡ t [MOD stepSize] := Nat.mod_mod _ _
    simpa only [Nat.add_zero] using rem.add (dvd_mul_left stepSize k).modEq_zero_nat
  have div : r.num ∣ r.den*s+cost r := by
    have unit : stepSize ≡ 1 [MOD r.num] := by cases r <;> decide
    have equal : s ≡ x+k [MOD r.num] := by
      simpa only [mul_one] using (unit.mul_left k).add_left x
    refine Nat.modEq_zero_iff_dvd.mp (((equal.mul_left _).add_right _).trans ?_)
    unfold Nat.ModEq k
    cases r <;> simp only [Ratio.num,Ratio.den] <;> omega
  obtain ⟨j,eq⟩ := div
  refine ⟨s,j,low,same,eq,?_⟩
  obtain ⟨start,finish⟩ := cost_size r
  have := stepSize_pos
  unfold limit
  cases r <;> simp only [Ratio.num,Ratio.den] at start finish eq <;> omega

theorem Code.big (h : g.Code p y t) (pos : 0<y) : stepSize<p := by
  have high := Nat.le_mul_of_pos_right g.stride pos
  have room : g.bias+stepSize<g.stride :=
    (Nat.add_le_add_left (by decide : stepSize≤1000*stepSize) _).trans_lt g.room
  have e := (room.trans_le high).trans_le (Nat.le_add_right _ t)
  rw [← h,Nat.add_comm p] at e
  exact Nat.lt_of_add_lt_add_left e

/-- Descend to an equivalent smaller lift. -/
theorem Code.descend (h : g.Code p (data a b) t)
    (live : Live (angle t) a b) (top : t≤limit) (lower : j≤t) (same : j ≡ t [MOD stepSize]) :
    ∃ m, g.Code m (data a b) j ∧ Reaches g.Jump p m := by
  obtain ⟨k,diff⟩ := (Nat.modEq_iff_dvd' lower).mp same
  have distance : t=stepSize*k+j := by omega
  clear lower same diff
  induction k generalizing t p with
  | zero =>
    rw [Nat.mul_zero,zero_add] at distance
    exact ⟨p,distance ▸ h,.refl _⟩
  | succ k ih =>
    rw [Nat.mul_succ] at distance
    have tall := h.big (data_pos _ _)
    have next : g.Code (p-stepSize) (data a b) (t-stepSize) := by unfold Code at h ⊢; omega
    have turn : t-stepSize ≡ t [MOD stepSize] := by
      conv => rhs; rw [show t=t-stepSize+stepSize by omega]
      exact (Nat.add_mod_right _ _).symm
    have head : Live (angle (t-stepSize)) a b := by rw [angle_eq turn]; exact live
    have legal := next.legal (by omega) head
    have step : g.Jump p (p-stepSize) := ⟨legal,by omega,.inl (by omega)⟩
    obtain ⟨q,eq,run⟩ := ih next head (by omega) (by omega)
    exact ⟨q,eq,(Reaches.single step).trans run⟩

/-- Once the halt word has reached the axis there is no remaining test. -/
theorem clean (g : Scale) (pos : 0<p) (axis : stepSize ∣ p) :
    Reaches g.Jump p stepSize := by
  obtain ⟨k,rfl⟩ := axis
  induction k with
  | zero => simp at pos
  | succ k ih =>
    cases k with
    | zero => rw [Nat.mul_one]; exact .refl _
    | succ k =>
      have prior := Nat.mul_pos stepSize_pos (Nat.succ_pos k)
      have first : g.Jump (stepSize*(k+1+1)) (stepSize*(k+1)) :=
        ⟨.inl (dvd_mul_right _ _),prior,.inl (Nat.mul_succ _ _)⟩
      exact (Reaches.single first).trans (ih prior)

end Planar.Shuttle.Scale
