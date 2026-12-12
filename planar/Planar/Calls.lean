import Planar.Interpreter

/-!
# Grouping the counter program into arithmetic calls

At a fixed counter a run of congruence tests is reachability in a
finite graph. Its enabled edges depend only on the counter modulo thirty.
A call consists of such a path and one contraction, or such a path to
the input label. The only increment is the cleanup loop.
-/

namespace Planar.Street
open Mortality OneCounter Compiler FixedForward Sieve

/-- Identify the four contractions. -/
def ratio : Instruction → Option Ratio
  | .divideTwoOdd => some .half
  | .divideThreeTwo => some .third
  | .contractTwo => some .two
  | .contractThree => some .three
  | _ => none

/-- A charge acts on one more than the counter. -/
def Effect (r : Ratio) (x y : Nat) := r.den*(y+1)=r.num*(x+1)

theorem Effect.unique {r : Ratio} {x y z : Nat} (a : Effect r x y) (b : Effect r x z) : y=z := by
  cases r <;> simp only [Effect,Ratio.den,Ratio.num] at a b <;> omega

variable {e : Edge Nat} {x y s u q : Nat} {r : Ratio}

theorem effect (mode : ratio e.instruction=some r) (fire : e.instruction.evaluate x = some y) :
    Effect r x y := by
  generalize e.instruction = op at mode fire
  cases op <;> simp [ratio] at mode <;> subst r <;>
    simp [Instruction.evaluate,Effect,Ratio.num,Ratio.den] at fire ⊢ <;> omega

/-- Domain depends only on the residue. -/
def Enabled (x : Nat) (e : Edge Nat) := ∃ y, e.instruction.evaluate x=some y

theorem Enabled.periodic (he : e ∈ fixedProgram.edges) : Enabled (x+30) e ↔ Enabled x e := by
  have support := fixedEdge_supported he
  unfold Enabled
  generalize e.instruction=op at support ⊢
  cases support <;> simp [Instruction.evaluate] <;> omega

theorem cleanup (x : Nat) : Step fixedProgram ⟨278,x⟩ ⟨278,x+1⟩ :=
  ⟨reversedCleanupEdge,List.mem_cons_self,rfl,rfl,rfl⟩

theorem at_halt (h : Step fixedProgram ⟨q,x⟩ ⟨278,y⟩) : q=278 ∧ y=x+1 := by
  rcases (fixedProgram_step_iff _ _).mp h with step | step
  · exact False.elim (not_forwardSimulationStep_of_state_eq_halt rfl step)
  · exact ⟨step.2.1,step.2.2⟩

/-- A test-only step. -/
def TestStep (x s t : Nat) : Prop :=
  ∃ e ∈ fixedProgram.edges, e.source=s ∧ e.target=t ∧ ratio e.instruction=none ∧
    e.instruction≠.increment ∧ Enabled x e

/-- Tests do not change the counter. -/
abbrev Tests (x : Nat) := Reaches (TestStep x)

theorem test_fire (mode : ratio e.instruction=none) (noninc : e.instruction≠.increment)
    (fire : e.instruction.evaluate x=some y) : y=x := by
  generalize e.instruction=op at mode noninc fire
  cases op <;> simp [ratio,Instruction.evaluate] at mode noninc fire
  omega

theorem Tests.periodic : Tests (x+30) s u ↔ Tests x s u := by
  constructor
  · exact fun h => h.mono fun ⟨a,ha,src,dst,m,ni,on⟩ =>
      ⟨a,ha,src,dst,m,ni,(Enabled.periodic ha).mp on⟩
  · exact fun h => h.mono fun ⟨a,ha,src,dst,m,ni,on⟩ =>
      ⟨a,ha,src,dst,m,ni,(Enabled.periodic ha).mpr on⟩

theorem Tests.realize (h : Tests x s u) : Reaches (Step fixedProgram) ⟨s,x⟩ ⟨u,x⟩ := by
  induction h with
  | refl => exact .refl _
  | tail _ step ih =>
    obtain ⟨a,ha,src,dst,m,ni,z,act⟩ := step
    obtain rfl := test_fire m ni act
    exact .tail ih ⟨a,ha,src,dst,act⟩

theorem Tests.halt (h : Tests x s 278) : s=278 := by
  cases h with
  | refl => rfl
  | tail _ step =>
    obtain ⟨a,ha,src,dst,m,ni,z,act⟩ := step
    have eq := test_fire m ni act
    have bad := at_halt (x := x) (y := z) (q := a.source) ⟨a,ha,rfl,dst,act⟩
    omega

end Planar.Street
