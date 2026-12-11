import Planar.SpliceRun

/-! The integer mortality reduction after routine-boundary fusion. -/

namespace Planar.Splice
open Mortality Mortality.OneCounter Mortality.Compiler FixedAllocation Tape Small
open Planar.Network (play)
set_option maxRecDepth 25000
set_option maxHeartbeats 2500000

/-- Integer matrix of one fused generator. -/
def value (a : Small.Atom) := blockMatrix (word a)

private theorem flat (xs : List Small.Atom) :
    matrixWordProduct (xs.map fun a => (Splice.value a).cast) =
      matrixWordProduct ((Small.expand (xs.flatMap parts)).map interpret) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons,matrixWordProduct_cons,List.flatMap_cons,Small.expand,List.flatMap_append,
      List.map_append,matrixWordProduct_append]
    exact congrArg₂ _ ih (block_cast (word a))

theorem nonsingular : ∀ m∈Splice.matrices,m.Nonsingular := by
  intro m hm
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hm
  exact block_nonsingular _

private theorem lift {w : List Matrix2} (h : WordOver (Splice.matrices.map IntMatrix2.cast) w) :
    ∃ xs : List Small.Atom, (∀ a∈xs,a∈alphabet) ∧ w=xs.map fun a => (Splice.value a).cast := by
  induction w with
  | nil => exact ⟨[],by simp,rfl⟩
  | cons x w ih =>
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (h x (by simp))
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    obtain ⟨xs,ok,rfl⟩ := ih (fun l hl => h l (List.mem_cons_of_mem _ hl))
    exact ⟨a::xs,fun l hl => (List.mem_cons.mp hl).elim (fun e => e ▸ ha) (ok l),rfl⟩

theorem reachable (n : Nat) : ProjectivelyReachable (Splice.matrices.map IntMatrix2.cast)
    (frame halt) (frame (Planar.initial n)) ↔ SourceMachine.QuotientHalts n := by
  constructor
  · rintro ⟨w,over,act⟩
    obtain ⟨xs,ok,rfl⟩ := lift over
    rw [flat] at act
    apply halts_of_action (xs := xs.flatMap parts)
    · intro l hl
      obtain ⟨a,ha,mem⟩ := List.mem_flatMap.mp hl
      exact valid_parts a (ok a ha) l mem
    · rw [play,physicalWordAction_eq_product];exact act
  · intro h
    obtain ⟨_,⟨xs,ok,rfl⟩,act⟩ := route_run (Store.encode_run (seeded_complete h))
    refine ⟨xs.map (fun a => (Splice.value a).cast),?_,?_⟩
    · intro m hm
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
      obtain ⟨b,hb,eq⟩ := realization a (ok a ha)
      exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨b,hb,congrArg blockMatrix eq⟩,rfl⟩
    · rw [flat]
      exact physicalWordAction_eq_product codingPrime _ (frame halt) ▸ act

theorem planar_112 :
    ∃ fixed : List IntMatrix2, fixed.length+1=112 ∧ (∀ m ∈ fixed, m.Nonsingular) ∧
      ¬ ∃ accepts : IntMatrix2 → Prop, ComputablePred accepts ∧
        ∀ m, m.RankOne → (accepts m ↔ IntegerMortal (m::fixed)) :=
  ⟨Splice.matrices,Splice.count,Splice.nonsingular,exclude_decider _ fun n =>
    mortal_of_reach _ Splice.nonsingular n (Splice.reachable n)⟩

end Planar.Splice
