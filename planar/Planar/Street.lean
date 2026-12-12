import Planar.Calls

/-!
# A comb with two moves

The input columns end in horizontal rows, the rightmost column first.
Each row carries teeth one slot above it for the enabled arithmetic calls.
Only a tooth, never its supporting row, can make a call. The last column
is reserved for the answer. All motion is up or to the right.
-/

namespace Planar.Street
open Mortality OneCounter Sieve

/-- Reverse the order so the cleanup column stands on its own at the left. -/
def input (s : Nat) := 64800*(278-s)

/-- Each contraction has its own interval of key columns. -/
def origin : Ratio → Nat
  | .half => 32399999 | .third => 75599999 | .two => 140399999 | .three => 194399999

/-- Pitch which the contraction reduces to 64800. -/
def pitch : Ratio → Nat
  | .half => 129600 | .third => 194400 | .two => 162000 | .three => 108000

/-- Key for one operation and destination. -/
def key (r : Ratio) (s : Nat) := origin r+pitch r*(278-s)

/-- Column reached by a final sequence of tests. -/
abbrev goal : Nat := 248400001
/-- First slot from which calls can be issued. -/
abbrev launch : Nat := 4320002
/-- The row indexed by z at label s lies one slot below the teeth for z. -/
def row (s z : Nat) := 4320001+360*(30*s+30+z)
/-- End of the answer column. -/
abbrev last : Nat := 7600000
/-- Enough columns before the program to number every slot-column pair. -/
abbrev ramp : Nat := 10800000000000000
/-- Number of calibration primes skipped per slot. -/
abbrev pitchSlot : Nat := 270000000

/-- Each positive-slot position has its own calibration index. -/
def index (l c : Nat) := pitchSlot*l+c+1

variable {s t x y c d l : Nat}

theorem index_bound (h : l≤last) (k : c≤goal) : 0 < index l c ∧ index l c<ramp := by
  unfold last at h
  unfold goal at k
  unfold index pitchSlot ramp
  omega

theorem input_bound (s : Nat) : input s≤18014400 ∧ 30 ∣ input s := by
  unfold input; omega

theorem key_bound (r : Ratio) (h : s≤278) :
    32000000 ≤ key r s ∧ key r s ≤ 225000000 ∧ 10800 ∣ key r s+1 := by
  cases r <;> simp only [key,origin,pitch] <;> omega

theorem key_unique {r p : Ratio} (h : s≤278) (k : t≤278) (eq : key r s=key p t) :
    r=p ∧ s=t := by
  cases r <;> cases p <;> simp [key,origin,pitch] at eq ⊢ <;> omega

/-- One enabled arithmetic instruction preceded by tests. -/
def Request (x s d : Nat) : Prop :=
  ∃ e ∈ fixedProgram.edges, ∃ r, ratio e.instruction=some r ∧
    Tests x s e.source ∧ Enabled x e ∧ d=key r e.target

theorem Request.bound (h : Request x s d) : 32000000 ≤ d ∧ d ≤ 225000000 ∧ 10800 ∣ d+1 := by
  obtain ⟨e,he,r,_,_,_,rfl⟩ := h
  exact key_bound r (Network.bounds he).2.1

theorem Request.periodic : Request (x+30) s d ↔ Request x s d := by
  constructor
  · rintro ⟨e,he,r,m,tests,on,rfl⟩
    exact ⟨e,he,r,m,Tests.periodic.mp tests,(Enabled.periodic he).mp on,rfl⟩
  · rintro ⟨e,he,r,m,tests,on,rfl⟩
    exact ⟨e,he,r,m,Tests.periodic.mpr tests,(Enabled.periodic he).mpr on,rfl⟩

/-- Paths of tests and requests only depend on the counter residue. -/
theorem periodic {R : Nat → Prop} (step : ∀ z, R (z+30) ↔ R z)
    (h : x ≡ y [MOD 30]) : R x ↔ R y := by
  have repeatAt (a n : Nat) : R (a+30*n) ↔ R a := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ,← add_assoc,step,ih]
  have fix (n : Nat) : R n ↔ R (n%30) := by
    have p := repeatAt (n%30) (n/30)
    rwa [Nat.mod_add_div] at p
  exact (fix x).trans ((congrArg R (show x%30=y%30 from h)).to_iff.trans (fix y).symm)

/-- A single residue of the counter chooses which of thirty bars can fire. -/
inductive Road (x z : Nat) : Nat → Nat → Nat → Prop
  | inputLine {s l : Nat} (small : s≤278) (top : l≤row s 29)
      (start : l=0 → s=278) : Road x z s l (input s)
  | bar {s c u : Nat} (small : s≤278) (id : u<30) (lo : input s≤c) (hi : c<goal)
      (endAt : c+1=goal → u=z ∧ Tests x s 1) : Road x z s (row s u) c
  | tooth {s c : Nat} (small : s≤278) (gate : Request x s c) : Road x z s (row s z+1) c
  | answer {l : Nat} (lo : 0<l) (top : l≤last) : Road x z 1 l goal

variable {z : Nat}

theorem Road.bounds (h : Road x z s l c) (hz : z<30) : l≤last ∧ c≤goal := by
  cases h with
  | inputLine _ top =>
    have := input_bound s
    unfold row at top
    unfold last goal; omega
  | bar small id _ hi =>
    exact ⟨by unfold row last; omega,hi.le⟩
  | tooth _ gate =>
    have := gate.bound
    unfold row last goal; omega
  | answer lo top => exact ⟨top,le_rfl⟩

theorem Road.start (h : Road x z s l c) (base : l=0) : s=278 ∧ c=0 := by
  cases h with
  | inputLine small _ start =>
    obtain rfl := start base
    exact ⟨rfl,rfl⟩
  | bar | tooth => unfold row at base; omega
  | answer lo => omega

end Planar.Street
