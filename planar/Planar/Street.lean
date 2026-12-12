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
def input (s : Nat) := 12+12*(278-s)

/-- Each contraction has its own interval of key columns. -/
def origin : Ratio → Nat
  | .half => 4000 | .third => 10800 | .two => 21000 | .three => 29500

/-- Pitch which the contraction reduces to twelve. -/
def pitch : Ratio → Nat
  | .half => 24 | .third => 36 | .two => 30 | .three => 20

/-- Key for one operation and destination. -/
def key (r : Ratio) (s : Nat) := origin r+pitch r*(278-s)

/-- Column reached by a final sequence of tests. -/
abbrev goal : Nat := 36000
/-- First slot from which calls can be issued. -/
abbrev launch : Nat := 6000
/-- The row of a state lies one slot below its teeth. -/
def row (s : Nat) := 5999+30*s
/-- End of the answer column. -/
abbrev last : Nat := 15000
/-- Number of slots per counter value. -/
abbrev slots : Nat := 100000

variable {s t x c d l : Nat}

theorem input_bound (h : s≤278) : 0 < input s ∧ input s≤3348 ∧ 2 ∣ input s := by
  unfold input; omega

theorem key_bound (r : Ratio) (h : s≤278) :
    4000 ≤ key r s ∧ key r s ≤ 35060 ∧ 2 ∣ key r s := by
  cases r <;> simp only [key,origin,pitch] <;> omega

theorem key_unique {r p : Ratio} (h : s≤278) (k : t≤278) (eq : key r s=key p t) :
    r=p ∧ s=t := by
  cases r <;> cases p <;> simp [key,origin,pitch] at eq ⊢ <;> omega

/-- One enabled arithmetic instruction preceded by tests. -/
def Request (x s d : Nat) : Prop :=
  ∃ e ∈ fixedProgram.edges, ∃ r, ratio e.instruction=some r ∧
    Tests x s e.source ∧ Enabled x e ∧ d=key r e.target

theorem Request.bound (h : Request x s d) : 4000 ≤ d ∧ d ≤ 35060 ∧ 2 ∣ d := by
  obtain ⟨e,he,r,_,_,_,rfl⟩ := h
  exact key_bound r (Network.bounds he).2.1

theorem Request.periodic : Request (x+30) s d ↔ Request x s d := by
  constructor
  · rintro ⟨e,he,r,m,tests,on,rfl⟩
    exact ⟨e,he,r,m,Tests.periodic.mp tests,(Enabled.periodic he).mp on,rfl⟩
  · rintro ⟨e,he,r,m,tests,on,rfl⟩
    exact ⟨e,he,r,m,Tests.periodic.mpr tests,(Enabled.periodic he).mpr on,rfl⟩

/-- The part of the table belonging to label s at counter x. -/
inductive Road (x : Nat) : Nat → Nat → Nat → Prop
  | inputLine {s l : Nat} (small : s≤278) (top : l≤row s ∨ s=278) :
      Road x s l (input s)
  | bar {s c : Nat} (small : s≤278) (lo : input s≤c) (hi : c<goal)
      (endAt : c+1=goal → Tests x s 1) : Road x s (row s) c
  | tooth {s c : Nat} (small : s≤278) (gate : Request x s c) : Road x s (row s+1) c
  | answer {l : Nat} (top : l≤last) : Road x 1 l goal

theorem Road.periodic : Road (x+30) s l c ↔ Road x s l c := by
  constructor
  · intro h
    cases h with
    | inputLine a b => exact .inputLine a b
    | bar a b lo hi => exact .bar a b lo fun e => Tests.periodic.mp (hi e)
    | tooth a b => exact .tooth a (Request.periodic.mp b)
    | answer a => exact .answer a
  · intro h
    cases h with
    | inputLine a b => exact .inputLine a b
    | bar a b lo hi => exact .bar a b lo fun e => Tests.periodic.mpr (hi e)
    | tooth a b => exact .tooth a (Request.periodic.mpr b)
    | answer a => exact .answer a

/-- A permitted address has no need to record the label separately. -/
def Site (x l c : Nat) := l<slots ∧ ∃ s, Road x s l c

theorem Site.periodic : Site (x+30) l c ↔ Site x l c := by
  simp only [Site,Road.periodic]

theorem Site.ridge (p : Site x l c) (h : last<l) : c=input 278 := by
  obtain ⟨_,s,r⟩ := p
  cases r with
  | inputLine small top =>
    have : s=278 := by unfold last at h; unfold row at top; omega
    rw [this]
  | bar small | tooth small => unfold last row at h; omega
  | answer top => omega

theorem Site.column (p : Site x l c) : 0<c ∧ c≤goal := by
  obtain ⟨_,s,r⟩ := p
  cases r with
  | inputLine small => have := input_bound small; unfold goal; omega
  | bar small lo hi => have := input_bound small; omega
  | tooth small gate => have := gate.bound; unfold goal; omega
  | answer => decide

end Planar.Street
