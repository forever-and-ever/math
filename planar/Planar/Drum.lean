import Planar.Interpreter

/-!
# A three-letter clock

Read the numerical graph backwards. H, U and V multiply by 6, 5/2
and 5/3. The two beats UVH and VHU have identical data and phase
effects. A phase cycle contains seventeen full beats and a final UV:
the last H would be a loop at the entry phase.
-/

namespace Planar.Drum
open Mortality Sieve

/-- Modulus equal to the eighteenth iterate of e ↦ 25e+16 at 1. -/
abbrev modulus : Nat := 24253192047278086344401041

/-- Phase after the arithmetic prefix and i full beats. -/
def beat (i : Nat) := (5*25^i-2)/3

/-- Phase action for one inverse letter, with division taken modulo the cycle. -/
def go : Ratio → Nat → Nat
  | .six,e => 6*e%modulus
  | .two,e => (5*12126596023639043172200521*e+1)%modulus
  | .three,e => (5*16168794698185390896267361*e+1)%modulus

/-- The affine term after clearing denominators. -/
def advanceBy : Ratio → Nat
  | .six => 0
  | .two => 2
  | .three => 3

theorem go_eq {e f : Nat} {r : Ratio} (lt : f<modulus) :
    go r e=f ↔ r.den*e+advanceBy r ≡ r.num*f [MOD modulus] := by
  cases r <;> simp only [go,Ratio.den,Ratio.num,advanceBy,modulus,Nat.ModEq] at lt ⊢ <;> omega

/-- First letter of a beat: divide by two. -/
def afterU (i : Nat) := go .two (beat i)
/-- First letter of a beat: divide by three. -/
def afterV (i : Nat) := go .three (beat i)
/-- Between the V and H in UVH. -/
def afterUV (i : Nat) := go .three (afterU i)
/-- Between the H and U in VHU. -/
def afterVH (i : Nat) := go .six (afterV i)

/-- The ninety permitted residues. -/
def phases := 0 :: (List.range 18).flatMap fun i => [beat i,afterU i,afterV i,afterUV i,afterVH i]

/-- Every live position at a beat. -/
def Places (i : Nat) :=
  beat i ∈ phases ∧ afterU i ∈ phases ∧ afterV i ∈ phases ∧ afterUV i ∈ phases ∧ afterVH i ∈ phases

theorem places {i : Nat} (bound : i≤17) : Places i := by
  have here : i ∈ List.range 18 := List.mem_range.mpr (by omega)
  have mem {k} (h : k ∈ [beat i,afterU i,afterV i,afterUV i,afterVH i]) : k ∈ phases :=
    List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i,here,h⟩)
  exact ⟨mem (by simp),mem (by simp),mem (by simp),mem (by simp),mem (by simp)⟩

theorem phase_lt {e : Nat} (h : e ∈ phases) : e<modulus := by
  have all : phases.all fun x => decide (x<modulus) := by decide
  exact of_decide_eq_true (List.all_eq_true.mp all _ h)

/-- Exclusion of all other arrows and identification of the two ends
of each beat. On beat seventeen UV already lands at entry. -/
def Diagram (i : Nat) :=
  go .six (beat i) ∉ phases ∧
  go .six (afterU i) ∉ phases ∧ go .two (afterU i) ∉ phases ∧
  go .two (afterV i) ∉ phases ∧ go .three (afterV i) ∉ phases ∧
  go .six (afterVH i) ∉ phases ∧ go .three (afterVH i) ∉ phases ∧
  go .two (afterVH i) = (if i=17 then 0 else beat (i+1)) ∧
  (i<17 → go .two (afterUV i) ∉ phases ∧ go .three (afterUV i) ∉ phases ∧
    go .six (afterUV i)=beat (i+1)) ∧
  (beat i≠0 ∧ (beat i=beat 17 → i=17)) ∧
  (afterU i≠0 ∧ afterU i≠beat 17) ∧ (afterV i≠0 ∧ afterV i≠beat 17) ∧
  (afterVH i≠0 ∧ afterVH i≠beat 17) ∧ (i<17 → afterUV i≠0 ∧ afterUV i≠beat 17)

instance (i : Nat) : Decidable (Diagram i) := by unfold Diagram; infer_instance

theorem diagram {i : Nat} (hi : i≤17) : Diagram i := by
  have check : ∀ j : Fin 18, Diagram j.val := by decide
  exact check ⟨i,by omega⟩

theorem last : afterUV 17=0 := by decide

end Planar.Drum
