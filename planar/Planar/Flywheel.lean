import Planar.Seal

/-!
# One equation updates both registers

Lengths have the form K·y−B+t. The slot t carries the control
residue H+2t mod D, with H the target. Clearing the denominator
fixes a simultaneous update for y and t. The constants are chosen
modulo D to realize U and V, then lifted to put arrivals high.
-/

namespace Planar.Shuttle

/-- Additive terms in the cleared slot equations. -/
def cost : Ratio → Nat
  | .two => 282067983912595243979024493873802
  | .three => 421584136979875058803620274305266

theorem cost_size (r : Ratio) :
    r.num*(200*stepSize) ≤ cost r ∧ cost r ≤ r.num*(210*stepSize) := by cases r <;> decide

theorem num_pos (r : Ratio) : 0<r.num := by cases r <;> decide

/-- Control residue in a slot. -/
def angle (t : Nat) := (stop+2*t)%stepSize

variable {t j a b c d x : Nat} {r : Ratio}

theorem angle_eq (same : t ≡ j [MOD stepSize]) : angle t=angle j :=
  (same.mul_left 2).add_left stop

theorem axis : angle t=stop ↔ stepSize ∣ t := by
  have zero : angle 0=stop := by decide
  rw [← zero]
  constructor
  · intro eq
    have turn : stop+2*t ≡ stop+2*0 [MOD stepSize] := eq
    exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.cancel_left_of_coprime
      (by decide : stepSize.Coprime 2) (Nat.ModEq.add_left_cancel' _ turn))
  · exact fun h => angle_eq h.modEq_zero_nat

theorem rotate (hit : r.den*t+cost r ≡ r.num*j [MOD stepSize]) :
    r.go (angle t)=angle j := by
  have coef : r.num*r.coefficient ≡ r.den [MOD stepSize] := by cases r <;> decide
  have shift : r.den*stop+r.num*r.ink ≡ r.num*stop+2*cost r [MOD stepSize] := by
    cases r <;> decide
  have beginAt : angle t ≡ stop+2*t [MOD stepSize] := Nat.mod_mod _ _
  have first : r.coefficient*angle t+r.ink ≡ stop+2*j [MOD stepSize] := by
    apply Nat.ModEq.cancel_left_of_coprime (by cases r <;> decide : stepSize.Coprime r.num)
    rw [Nat.mul_add r.num,← Nat.mul_assoc]
    refine ((coef.mul beginAt).add_right _).trans ?_
    rw [show r.den*(stop+2*t)+r.num*r.ink=r.den*stop+r.num*r.ink+2*(r.den*t) by ring]
    refine (shift.add_right _).trans ?_
    rw [show r.num*stop+2*cost r+2*(r.den*t)=r.num*stop+2*(r.den*t+cost r) by ring,
      Nat.mul_add r.num stop, Nat.mul_left_comm r.num 2]
    exact (hit.mul_left _).add_left _
  exact first

/-- The data part of the length. -/
def data (a b : Nat) := 2^a*3^b

theorem data_pos (a b : Nat) : 0<data a b := by unfold data; positivity

theorem Ratio.Move.bill (h : r.Move a b c d) : r.den*data a b=r.num*data c d := by
  cases r with
  | two =>
    obtain ⟨rfl,rfl⟩ := h
    simp only [data,Ratio.num,Ratio.den,pow_succ]
    ring
  | three =>
    obtain ⟨rfl,rfl⟩ := h
    simp only [data,Ratio.num,Ratio.den,pow_add]
    ring

theorem factor (h : r.den*data a b=r.num*x) :
    ∃ c d, r.Move a b c d ∧ data c d=x := by
  suffices ∃ c d, r.Move a b c d by
    obtain ⟨c,d,move⟩ := this
    exact ⟨_,_,move,Nat.eq_of_mul_eq_mul_left (num_pos r) (move.bill.symm.trans h)⟩
  cases r with
  | two =>
    cases a with
    | zero =>
      have bad : 2 ∣ 3*3^b := by simpa [Ratio.den,data] using
        (show 2 ∣ Ratio.two.den*data 0 b from ⟨x,h⟩)
      have co : Nat.Coprime 2 3 := by decide
      have := (co.mul_right (co.pow_right b)).eq_one_of_dvd bad
      contradiction
    | succ a => exact ⟨a,b+1,rfl,rfl⟩
  | three =>
    cases b with
    | zero =>
      have bad : 3 ∣ 4*2^a := by simpa [Ratio.den,data] using
        (show 3 ∣ Ratio.three.den*data a 0 from ⟨x,h⟩)
      have co : Nat.Coprime 3 2 := by decide
      have first : Nat.Coprime 3 4 := by decide
      have := (first.mul_right (co.pow_right a)).eq_one_of_dvd bad
      contradiction
    | succ b => exact ⟨a+2,b,rfl,rfl⟩

/-- Excess over the bias in the exit charge. -/
def boost := 3*cost .two-2*cost .three

/-- Amount deducted from the bias in the initial delay. -/
def stagger := 3*cost .three-4*cost .two

theorem boost_small : boost<10*stepSize := by decide

theorem boost_phase : boost%7=1 := by decide

end Planar.Shuttle
