import Planar.Endpoint

/-! Encode a finite control state in the low residue of a single unary counter.
A scanner chooses a transition; after a constant subtraction, its arithmetic
routine no longer needs to know either endpoint of the transition. -/

namespace Planar.Address
set_option maxHeartbeats 4000000
open Mortality Mortality.OneCounter Mortality.Compiler Mortality.Compiler.FixedForward

/-- Modulus for the control label; it is one modulo every arithmetic denominator. -/
def stride : Nat := 30001

/-- A distinct bias per state, divisible by both possible output numerators. -/
def bias (q : Nat) := 6001 + 6*q

/-- Unary length representing a control state and logical counter. -/
def pack (q x : Nat) := stride*(x+1) - (bias q+1)

/-- A shared arithmetic routine acts after its caller has already installed the target label. -/
inductive Core | half | third | two | three | grow
  deriving DecidableEq, Repr

/-- Counter relation implemented by each shared routine. -/
def run : Core → Nat → Nat → Prop
  | .half => Instruction.Relates .divideTwoOdd
  | .third => Instruction.Relates .divideThreeTwo
  | .two => Instruction.Relates .contractTwo
  | .three => Instruction.Relates .contractThree
  | .grow => fun x y => y=x+stride+1

/-- Routine selected by a reversed source instruction. -/
def core : Instruction → Core
  | .divideTwoOdd => .half
  | .divideThreeTwo => .third
  | .contractTwo => .two
  | .contractThree => .three
  | _ => .grow

/-- Constant subtracted before a call to install its destination bias. -/
def skip (e : Edge Nat) : Nat :=
  match e.instruction with
  | .divideTwoOdd => 2*(bias e.target-1)-bias e.source
  | .divideThreeTwo => 3*(bias e.target-1)-bias e.source
  | .contractTwo => 5*((bias e.target-1)/2)-bias e.source
  | .contractThree => 5*((bias e.target-1)/3)-bias e.source
  | .congruenceTest _ _ => stride+bias e.target-bias e.source
  | .increment => 0

/-- Number of logical residue classes inspected by an instruction. -/
def modulus : Instruction → Nat
  | .congruenceTest d _ => d
  | _ => 1

/-- Allowed residues before a call; arithmetic calls use the single class modulo one. -/
def residues : Instruction → List Nat
  | .congruenceTest _ a => a
  | _ => [0]

/-- Number of zeros between the last full scanner turn and the marker. -/
def exitZeros (q j : Nat) := stride*(j+1)-(bias q+2)

theorem scan_iff {s t x d j : Nat} (hs : s ≤ 278) (ht : t ≤ 278) (hj : j < d) :
    (∃ k, pack s x = 1 + (k*d)*stride + exitZeros t j) ↔ s=t ∧ x%d=j := by
  constructor
  · rintro ⟨k,hk⟩
    simp only [pack, exitZeros, stride, bias] at hk
    have eq : k*d+j=x := by omega
    exact ⟨by omega, by rw [← eq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj]⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨x/d, ?_⟩
    have := Nat.div_add_mod' x d
    simp only [pack, exitZeros, stride, bias]
    omega

theorem legal_residue {e : Edge Nat} {x y : Nat} (h : SupportedInstruction e.instruction)
    (ev : e.instruction.evaluate x = some y) : x % modulus e.instruction ∈ residues e.instruction := by
  generalize he : e.instruction = op at h ev
  cases h <;> simp [modulus, residues, Instruction.evaluate] at ev ⊢ <;> first | tauto | omega

theorem call_complete {e : Edge Nat} {x y : Nat} (hs : e.source ≤ 278) (ht : e.target ≤ 278)
    (h : SupportedInstruction e.instruction) (hx : 4 ≤ x)
    (clean : e.instruction = .increment → e.source=e.target) (ev : e.instruction.evaluate x = some y) :
    skip e ≤ pack e.source x ∧ run (core e.instruction) (pack e.source x - skip e) (pack e.target y + 1) := by
  generalize he : e.instruction = op at h ev
  cases h with
  | increment =>
    have eq := clean he
    simp [he, eq, skip, pack, stride, bias, core, run, Instruction.evaluate] at ev ⊢
    omega
  | testTwo | testThree | divideTwo | divideThree | contractTwo | contractThree =>
    simp [he, skip, pack, stride, bias, core, run, Instruction.Relates,
      Instruction.evaluate] at ev ⊢ ; omega

theorem call_sound {e : Edge Nat} {x out : Nat} (hs : e.source ≤ 278) (ht : e.target ≤ 278)
    (h : SupportedInstruction e.instruction) (tag : x % modulus e.instruction ∈ residues e.instruction)
    (enough : skip e ≤ pack e.source x)
    (ev : run (core e.instruction) (pack e.source x - skip e) out)
    (clean : e.instruction = .increment → e.source=e.target) :
    ∃ y, e.instruction.evaluate x = some y ∧ out=pack e.target y + 1 := by
  generalize he : e.instruction = op at h
  cases h with
  | increment =>
    refine ⟨x+1, by rfl, ?_⟩
    have eq := clean he
    simp [he, core, run, skip, eq, pack, stride, bias] at ev ⊢
    omega
  | testTwo | testThree =>
    refine ⟨x, ?_, ?_⟩ <;>
      simp [he, skip, pack, stride, bias, modulus, residues, core, run,
        Instruction.evaluate] at tag enough ev ⊢ <;> omega
  | divideTwo | divideThree =>
    first | refine ⟨x/2, ?_, ?_⟩ <;>
              simp [he, skip, pack, stride, bias, core, run, Instruction.Relates,
                Instruction.evaluate] at ev enough ⊢ <;> omega
          | refine ⟨x/3, ?_, ?_⟩ <;>
              simp [he, skip, pack, stride, bias, core, run, Instruction.Relates,
                Instruction.evaluate] at ev enough ⊢ <;> omega
  | contractTwo | contractThree =>
    first | refine ⟨2*(x/5)+1, ?_, ?_⟩ <;>
              simp [he, skip, pack, stride, bias, core, run, Instruction.Relates,
                Instruction.evaluate] at ev enough ⊢ <;> omega
          | refine ⟨3*(x/5)+2, ?_, ?_⟩ <;>
              simp [he, skip, pack, stride, bias, core, run, Instruction.Relates,
                Instruction.evaluate] at ev enough ⊢ <;> omega

end Planar.Address
