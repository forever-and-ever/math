import Planar.Lookup

/-! # Installing a periodic set of addresses in the ten controls -/

namespace Planar.Sieve
open Mortality Compiler Tape

/-- Arithmetic parameters and the periodic predicate used for addresses. -/
structure Stencil where
  /-- Period in seven-digit blocks. -/
  span : Nat
  positive : 0<span
  /-- Permitted addresses in blocks. -/
  legal : Nat → Prop
  full : ∀ n, span ∣ n → legal n
  multiples : ∀ {n m}, legal n → n ∣ m → legal m
  spaced : ∀ n, legal n → 9 ∣ n
  cycle : ∀ n, legal (n+span) ↔ legal n
  /-- Shared charge for the sixth and two-fifths exits, or the separate three-fifths charge. -/
  fee : Bool → Nat
  /-- Length added when choosing a split. -/
  delay : Nat
  /-- Length of a translation. -/
  rise : Nat
  large : ∀ b, delay≤fee b
  shift : ∀ b, fee b%9=1
  high : 100≤delay
  phase : delay%9=3

namespace Stencil
variable (s : Stencil)

open Classical in
/-- A delimiter takes precedence over the ordinary permission bit. -/
noncomputable def tab (i : Nat) : Cell :=
  if s.span ∣ i+1 then .endMark else if s.legal (i+1) then .free else .blank

theorem tab_live (i : Nat) : s.tab i≠.blank ↔ s.legal (i+1) := by
  by_cases edge : s.span ∣ i+1
  · simp [tab,edge,s.full _ edge]
  · simp [tab,edge]

/-- The periodic table realizing the predicate. -/
noncomputable def ribbon : Ribbon where
  size := s.span
  positive := s.positive
  cell := s.tab
  cycle i := by
    unfold tab
    rw [show i+s.span+1=i+1+s.span by omega,s.cycle]
    simp only [Nat.dvd_add_self_right]
  delimiter i := by
    unfold tab
    split
    · rename_i yes; simp [yes]
    · rename_i no; split <;> simp [no]
  spaced i h := s.spaced (i+1) ((s.tab_live i).mp h)

/-- The ten controls specialized to this program. -/
noncomputable def board : Board :=
  ⟨s.ribbon.load,s.ribbon.strip,s.fee,s.delay,s.rise,
    fun b => s.high.trans (s.large b),s.shift,s.high,s.phase⟩

/-- A numerical move whose destination is permitted. -/
def Step (n m : Nat) := Move s.board n m ∧ s.legal m

/-- From each permitted entry, the corrupted exit must fail before
the next common delimiter. -/
def Closed := ∀ {n}, s.legal n → s.ribbon.Shield s.board n

/-- Query for the delimiter of a stream of period m+1. -/
noncomputable def target (m : Nat) : Test := ⟨s.board,s.ribbon.marker m,(s.ribbon.opened m).head⟩

end Stencil

private theorem idle_injective {n m : Nat} (eq : SameLine (idle (n+1)) (idle (m+1))) :
    n=m := by
  have nz (j : Nat) : (idle (j+1)).Nonzero := wire_nonzero _ _ _ (unit_period j)
  have dot := (sameLine_iff_dot_perp_eq_zero (nz n) (nz m)).mp eq
  simp only [idle,ray,wire,integerVector,Vec2.dot,Vec2.perp] at dot
  push_cast at dot
  have hp : (1 : Rat) < codingPrime := by decide
  have same : ((codingPrime : Rat)^7)^(n+1) = ((codingPrime : Rat)^7)^(m+1) := by
    apply mul_left_cancel₀ (by linarith : (codingPrime : Rat) ≠ 0)
    linear_combination dot
  exact Nat.succ.inj ((pow_right_strictMono₀ (by decide : (1 : Rat)<(codingPrime : Rat)^7)).injective same)

theorem Ribbon.marker_injective (r : Ribbon) {n m : Nat}
    (same : SameLine (r.marker n) (r.marker m)) : n=m := by
  have send (i : Nat) := ((r.opened i).read r.strip).trans (r.strip_act i)
  exact idle_injective (((send n).symm.trans ((Pipe.read _ _).congruent same)).trans (send m))

theorem Ribbon.injective (r : Ribbon) {n m : Nat}
    (same : SameLine (r.gate n) (r.gate m)) : n=m :=
  r.marker_injective ((r.align n).drop.symm.trans ((read_same Key.stop same).trans (r.align m).drop))

end Planar.Sieve
