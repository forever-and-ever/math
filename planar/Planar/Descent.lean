import Planar.Tariff

/-!
# Choosing a representative of a slot

From a high landing one can subtract the translation until the next
inverse operation is integral on the slot. Only the two small divisors
2 and 3 need adjustment; both divide five plus one.
-/

namespace Planar.Drum.Scale
open Mortality OneCounter Sieve

/-- The slot showing phase zero with the initial label. -/
abbrev startSlot : Nat := 4226800875822887220548010135273350729594483270072184192390441821167375

theorem first_slot : Shows startSlot 0 initialWord :=
  ⟨by decide,by decide⟩

theorem start_bounds : 200*period≤startSlot ∧ startSlot≤limit := by decide

variable {t j m p e u y : Nat} {g : Scale}

/-- An integral representative for a given inverse action. -/
theorem select (r : Ratio) (t : Nat) :
    ∃ s j, s<3*period ∧ s ≡ t [MOD period] ∧ r.den*s+cost r=r.num*j ∧
      200*period≤j ∧ j≤limit := by
  let x := t%period
  let k := (r.den*x+cost r)%r.num
  let s := x+k*period
  have small : x<period := Nat.mod_lt _ period_pos
  have bit : k≤2 := by
    have h : k<r.num := Nat.mod_lt _ (num_pos r)
    cases r <;> simp only [Ratio.num] at h <;> omega
  have low : s<3*period := by
    have space := Nat.mul_le_mul_right period bit
    unfold s; omega
  have same : s ≡ t [MOD period] := by
    have rem : x ≡ t [MOD period] := Nat.mod_mod _ _
    simpa only [Nat.add_zero] using rem.add (dvd_mul_left period k).modEq_zero_nat
  have div : r.num ∣ r.den*s+cost r := by
    have unit : period ≡ 1 [MOD r.num] := by cases r <;> decide
    have equal : s ≡ x+k [MOD r.num] := by
      simpa only [mul_one] using (unit.mul_left k).add_left x
    refine Nat.modEq_zero_iff_dvd.mp (((equal.mul_left _).add_right _).trans ?_)
    unfold Nat.ModEq k
    cases r <;> simp only [Ratio.num,Ratio.den] <;> omega
  obtain ⟨j,eq⟩ := div
  refine ⟨s,j,low,same,eq,?_⟩
  obtain ⟨start,finish⟩ := cost_size r
  have := period_pos
  unfold limit
  cases r <;> simp only [Ratio.num,Ratio.den] at start finish eq <;> omega

theorem Code.big (h : g.Code p y t) (pos : 0<y) : period<p := by
  have high := Nat.le_mul_of_pos_right g.stride pos
  have room : g.bias+period<g.stride :=
    (Nat.add_le_add_left (by decide : period≤1000*period) _).trans_lt g.room
  have e := (room.trans_le high).trans_le (Nat.le_add_right _ t)
  rw [← h,Nat.add_comm p] at e
  exact Nat.lt_of_add_lt_add_left e

/-- Descend to an equivalent smaller lift. -/
theorem Code.descend (h : g.Code p y t) (pos : 0<y) (sh : Shows t e u)
    (live : Live e u y) (top : t≤limit) (lower : j≤t) (same : j ≡ t [MOD period]) :
    ∃ m, g.Code m y j ∧ Reaches g.Jump p m := by
  obtain ⟨k,diff⟩ := (Nat.modEq_iff_dvd' lower).mp same
  have distance : t=period*k+j := by omega
  clear lower same diff
  induction k generalizing t p with
  | zero =>
    rw [Nat.mul_zero,zero_add] at distance
    exact ⟨p,distance ▸ h,.refl _⟩
  | succ k ih =>
    rw [Nat.mul_succ] at distance
    have tall := h.big pos
    have next : g.Code (p-period) y (t-period) := by unfold Code at h ⊢; omega
    have turn : t-period ≡ t [MOD period] := by
      conv => rhs; rw [show t=t-period+period by omega]
      exact (Nat.add_mod_right _ _).symm
    have head := sh.transfer turn
    have legal := next.legal (by omega) head live
    have step : g.Jump p (p-period) := ⟨legal,by omega,.inl (by omega)⟩
    obtain ⟨q,eq,run⟩ := ih next head (by omega) (by omega)
    exact ⟨q,eq,(Reaches.single step).trans run⟩

/-- Once the halt word has reached the axis there is no remaining test. -/
theorem clean (g : Scale) (pos : 0<p) (axis : period ∣ p) :
    Reaches g.Jump p period := by
  obtain ⟨k,rfl⟩ := axis
  induction k with
  | zero => simp at pos
  | succ k ih =>
    cases k with
    | zero => rw [Nat.mul_one]; exact .refl _
    | succ k =>
      have prior := Nat.mul_pos period_pos (Nat.succ_pos k)
      have first : g.Jump (period*(k+1+1)) (period*(k+1)) :=
        ⟨.inl (dvd_mul_right _ _),prior,.inl (Nat.mul_succ _ _)⟩
      exact (Reaches.single first).trans (ih prior)

end Planar.Drum.Scale
