import Planar.Mark

/-!
# Choosing a representative of a slot

From a high landing one can subtract the translation until the next
inverse operation divides exactly and every unit of the quotient
has even length. Both constraints can be imposed modulo twelve.
-/

namespace Planar.Shuttle.Scale
open Mortality OneCounter

/-- A high lift of the starting residue. -/
abbrev startSlot := 139735489827714349372703191294198

theorem first_slot : angle startSlot=start := by decide

theorem start_bounds : 200*stepSize≤startSlot ∧ startSlot≤limit := by decide

variable {t j m p a b y : Nat} {g : Scale}

/-- Simultaneously prescribe the phase and the divisibility on the slot. -/
theorem select (r : Ratio) (t y : Nat) (clear : r.num ∣ y) :
    ∃ s j, s<12*stepSize ∧ s ≡ t [MOD stepSize] ∧ r.den*s+cost r=r.num*j ∧
      (y+s+boost)%(2*r.num)=0 ∧ 200*stepSize≤j ∧ j≤limit := by
  let x := t%stepSize
  let k := (12-(y+x+boost)%12)%12
  let s := x+k*stepSize
  have small : x<stepSize := Nat.mod_lt _ stepSize_pos
  have low : s<12*stepSize := by
    have space := Nat.mul_le_mul_right stepSize (show k≤11 by unfold k; omega)
    unfold s; omega
  have same : s ≡ t [MOD stepSize] := by
    have rem : x ≡ t [MOD stepSize] := Nat.mod_mod _ _
    simpa only [Nat.add_zero] using rem.add (dvd_mul_left stepSize k).modEq_zero_nat
  have clock : s ≡ x+k [MOD 12] := by
    simpa only [mul_one] using (show stepSize ≡ 1 [MOD 12] by decide).mul_left k |>.add_left x
  have ready : r.num ∣ r.den*s+cost r ∧ (y+s+boost)%(2*r.num)=0 := by
    have line : (y+s+boost)%12=0 := by
      have add := (clock.add_left y).add_right boost
      have right : (y+(x+k)+boost)%12=0 := by
        rw [show y+(x+k)+boost=y+x+boost+k by omega,Nat.add_mod]
        unfold k
        omega
      exact Eq.trans add right
    cases r <;> simp only [Ratio.num,Ratio.den,boost,cost] at clear line ⊢ <;> omega
  obtain ⟨j,eq⟩ := ready.1
  refine ⟨s,j,low,same,eq,ready.2,?_⟩
  obtain ⟨start,finish⟩ := cost_size r
  have := stepSize_pos
  unfold limit
  cases r <;> simp only [Ratio.num,Ratio.den] at start finish eq <;> omega

theorem Code.clearance (h : g.Code p y t) (pos : 0<y) : 2*g.charge<p := by
  have high := Nat.le_mul_of_pos_right g.stride pos
  have room := g.room
  have small := boost_small
  unfold Code at h
  unfold charge
  omega

theorem Code.big (h : g.Code p y t) (pos : 0<y) : stepSize<p := by
  have paid := h.clearance pos
  have := g.wide
  unfold charge at paid
  omega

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
