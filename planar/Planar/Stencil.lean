import Planar.Lookup

/-! Installing a periodic set of addresses in the fixed alphabet. -/

namespace Planar.Sieve
open Mortality Compiler Tape Flow OneCounter

/-- An address program with all valid entries on the thirteen-position grid. -/
structure Stencil where
  /-- Period measured in cells. -/
  span : Nat
  positive : 0 < span
  /-- Legal counter exponents. -/
  legal : Nat → Prop
  full : ∀ n, 13*span ∣ n → legal n
  multiples : ∀ {n m}, legal n → n ∣ m → legal m
  spaced : ∀ n, legal n → 13 ∣ n
  cycle : ∀ n, 0 < n → (legal (n+13*span) ↔ legal n)
  /-- Charge at the return from a proportional operation. -/
  fee : Ratio → Nat
  /-- Every output exceeds the length of the guards before charging. -/
  margin : ∀ r, 100 ≤ fee r
  /-- Alignment of the check bits after the three-fifths charge. -/
  shift : fee .three%13=3
  /-- Row length. -/
  rise : Nat

namespace Stencil
variable (s : Stencil)

open Classical in
/-- A permitted address selects the first code. The last cell always
carries a delimiter, which also admits a marker. -/
noncomputable def tab (i : Nat) : Cell :=
  if s.span ∣ i+1 then .endMark else if s.legal (sizeOfData i) then .free else .blank

theorem tab_live (i : Nat) : s.tab i≠.blank ↔ s.legal (sizeOfData i) := by
  by_cases edge : s.span ∣ i+1
  · have good := s.full _ (Nat.mul_dvd_mul_left 13 edge)
    simp [tab,edge,good,sizeOfData]
  · simp [tab,edge]

private theorem periodic (i : Nat) : s.tab (i+s.span)=s.tab i := by
  have eq : sizeOfData (i+s.span) = sizeOfData i + 13*s.span := by unfold sizeOfData; omega
  unfold tab
  rw [eq,s.cycle _ (by unfold sizeOfData; omega), show i+s.span+1=i+1+s.span by omega]
  simp only [Nat.dvd_add_self_right]

/-- The one table used by all the commands. -/
noncomputable def ribbon : Ribbon where
  size := s.span
  positive := s.positive
  cell := s.tab
  cycle := s.periodic
  delimiter i := by
    unfold tab
    split
    · rename_i yes; simp [yes]
    · rename_i no; split <;> simp [no]

/-- Complete deck data. -/
noncomputable def board : Board :=
  ⟨s.ribbon.load,s.ribbon.strip,s.fee,s.margin,s.shift,s.rise⟩

/-- A numerical step which lands in the table. -/
def Step (n m : Nat) := Move s.board n m ∧ s.legal m

/-- The grid must contain even rejected candidates. -/
def Closed : Prop := ∀ {n m}, s.legal n → Move s.board n m → 13 ∣ m

/-- A query at one aligned marker cell. -/
noncomputable def target (m : Nat) : Test := ⟨s.board,s.ribbon.marker m,(s.ribbon.opened m).head⟩

end Stencil

theorem grid {n : Nat} (pn : 0 < n) (hn : 13 ∣ n) : ∃ i, n=sizeOfData i := by
  obtain ⟨k,rfl⟩ := hn
  exact ⟨k-1, by unfold sizeOfData; omega⟩

theorem data_pos (n : Nat) : 0 < sizeOfData n := by unfold sizeOfData; omega

theorem idle_injective {n m : Nat} (hn : 0 < n) (hm : 0 < m)
    (eq : SameLine (idle n) (idle m)) : n=m := by
  have nz (j : Nat) (hj : 0 < j) : (idle j).Nonzero := wire_nonzero _ _ _ (power_unit j hj)
  have dot := (sameLine_iff_dot_perp_eq_zero (nz n hn) (nz m hm)).mp eq
  simp only [idle,ray,wire,integerVector,Vec2.dot,Vec2.perp] at dot
  push_cast at dot
  have hp : (1 : Rat) < codingPrime := by decide
  have same : (codingPrime : Rat)^n = (codingPrime : Rat)^m := by
    apply mul_left_cancel₀ (by linarith : (codingPrime : Rat) ≠ 0)
    linear_combination dot
  exact (pow_right_strictMono₀ hp).injective same

theorem Ribbon.marker_injective (r : Ribbon) {n m : Nat}
    (same : SameLine (r.marker n) (r.marker m)) : sizeOfData n = sizeOfData m := by
  have send (i : Nat) := ((r.opened i).read r.strip).trans (r.strip_act i)
  exact idle_injective (data_pos n) (data_pos m)
    (((send n).symm.trans ((Pipe.read _ _).congruent same)).trans (send m))

theorem Ribbon.injective (r : Ribbon) {n m : Nat}
    (same : SameLine (r.gate n) (r.gate m)) : sizeOfData n = sizeOfData m :=
  r.marker_injective ((r.align n).drop.symm.trans ((read_same Key.stop same).trans (r.align m).drop))

end Planar.Sieve
