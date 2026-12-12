import Planar.Interpreter

/-!
# Nineteen beats

Run the numerical graph backwards. The four contractions now multiply by
2, 3, 5/2 and 5/3. Following 2 by 5/2, or 3 by 5/3, advances the same clock.
The phase distinguishes the two halves of each beat. At phase zero the
first half can repeat. Two accidental arrows at beat one will be excluded
by the register.
-/

namespace Planar.Drum
open Mortality Sieve

/-- The nineteenth power of five brings the phase back to zero. -/
abbrev modulus : Nat := 4768371582031

/-- Phase at the start of beat i. -/
def beat (i : Nat) := (5^i-1)/4

theorem zero : beat 0=0 := by decide
theorem endBeat : beat 19=modulus := by decide

theorem advance (i : Nat) : beat (i+1)=5*beat i+1 := by
  have one : 5^i%4=1 := by simp [Nat.pow_mod]
  unfold beat
  rw [pow_succ]
  omega

/-- The ordinary phases and their two intermediate states. -/
def phases := (List.range 19).flatMap fun i => [beat i,2*beat i,3*beat i]

/-- Phase update for one letter of arithmetic. -/
def go : Ratio → Nat → Nat
  | .half,e => 2*e%modulus
  | .third,e => 3*e%modulus
  | .two,e => (5*2384185791016*e+1)%modulus
  | .three,e => (5*3178914388021*e+1)%modulus

/-- The affine term in the phase update after clearing denominators. -/
def advanceBy : Ratio → Nat
  | .half | .third => 0
  | .two => 2
  | .three => 3

variable {e f i : Nat} {r : Ratio}

theorem go_eq (lt : f<modulus) :
    go r e=f ↔ r.den*e+advanceBy r ≡ r.num*f [MOD modulus] := by
  cases r <;> simp only [go,Ratio.den,Ratio.num,advanceBy,modulus,Nat.ModEq] at lt ⊢ <;> omega

theorem beat_lt (bound : i≤18) : 3*beat i<modulus := by
  have h := Nat.pow_le_pow_right (by decide : 0<5) bound
  unfold beat modulus
  omega

theorem beat_mem (bound : i≤18) :
    beat i ∈ phases ∧ 2*beat i ∈ phases ∧ 3*beat i ∈ phases := by
  have here : i ∈ List.range 19 := List.mem_range.mpr (by omega)
  exact ⟨List.mem_flatMap.mpr ⟨i,here,by simp⟩,List.mem_flatMap.mpr ⟨i,here,by simp⟩,
    List.mem_flatMap.mpr ⟨i,here,by simp⟩⟩

theorem phase_lt (h : e ∈ phases) : e<modulus := by
  obtain ⟨j,mem,point⟩ := List.mem_flatMap.mp h
  have := beat_lt (i := j) (by have := List.mem_range.mp mem; omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at point
  omega

theorem tick (lo : 1 ≤ i) (bound : i≤18) (dest : go r (beat i) ∈ phases) :
    r=.half ∨ r=.third := by
  have blocked : ∀ j : Fin 19, 1 ≤ j.val →
      go .two (beat j.val) ∉ phases ∧ go .three (beat j.val) ∉ phases := by decide
  obtain ⟨left,right⟩ := blocked ⟨i,by omega⟩ lo
  cases r with
  | half => exact .inl rfl
  | third => exact .inr rfl
  | two => exact False.elim (left dest)
  | three => exact False.elim (right dest)

theorem tock (lo : 1 ≤ i) (bound : i≤18) {b : Nat} (bit : b≤1)
    (dest : go r ((2+b)*beat i) ∈ phases) :
    (r=.two ∧ b=0) ∨ (r=.three ∧ b=1) ∨
      (i=1 ∧ (r=.half ∧ b=1 ∨ r=.third ∧ b=0)) := by
  have blocked : ∀ j : Fin 19, 1 ≤ j.val →
      go .half (2*beat j.val) ∉ phases ∧ go .three (2*beat j.val) ∉ phases ∧
      go .third (3*beat j.val) ∉ phases ∧ go .two (3*beat j.val) ∉ phases ∧
      (j.val=1 ∨ go .half (3*beat j.val) ∉ phases ∧ go .third (2*beat j.val) ∉ phases) := by
    decide
  obtain ⟨h1,h2,h3,h4,h5⟩ := blocked ⟨i,by omega⟩ lo
  change i=1 ∨ _ at h5
  rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
  · change go r (2*beat i) ∈ phases at dest
    cases r with
    | half => exact False.elim (h1 dest)
    | third => exact .inr (.inr ⟨h5.resolve_right fun w => w.2 dest,.inr ⟨rfl,rfl⟩⟩)
    | two => exact .inl ⟨rfl,rfl⟩
    | three => exact False.elim (h2 dest)
  · change go r (3*beat i) ∈ phases at dest
    cases r with
    | half => exact .inr (.inr ⟨h5.resolve_right fun w => w.1 dest,.inl ⟨rfl,rfl⟩⟩)
    | third => exact False.elim (h3 dest)
    | two => exact False.elim (h4 dest)
    | three => exact .inr (.inl ⟨rfl,rfl⟩)

end Planar.Drum
