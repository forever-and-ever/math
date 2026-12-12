import Planar.EncodeStreet

/-!
# From the reversed counter program to the numerical graph

A path may finish partway through its string of tests. Keep that suffix
apart until the next arithmetic instruction, or dispatch it directly to
the final column.
-/

namespace Planar.Street
open Mortality OneCounter Sieve

/-- Start at label 278 with counter zero. -/
def start := pack 0 0 (input 278)

/-- The final column at the requested input counter. -/
def finish (x : Nat) := pack x last goal

/-- The pending tests are all at the current counter value. -/
def PartialPath (s : Configuration Nat) :=
  ∃ q ≤ 278, ∃ j < 5999, Reaches program.Step start (pack s.counter j (input q)) ∧
    Tests s.counter q s.state

private theorem extend {s t : Configuration Nat} (before : PartialPath s)
    (move : Step fixedProgram s t) : PartialPath t := by
  obtain ⟨q,hq,j,low,run,tests⟩ := before
  obtain ⟨e,mem,src,dst,fire⟩ := move
  obtain ⟨_,bound,inc⟩ := Network.bounds mem
  cases mode : ratio e.instruction with
  | none =>
    by_cases loop : e.instruction=.increment
    · have h := inc loop
      have state : s.state=278 := src.symm.trans h.1
      have next : t.state=278 := dst.symm.trans h.2
      rw [state] at tests
      obtain rfl := Tests.halt tests
      rw [loop,Instruction.evaluate] at fire
      refine ⟨278,le_rfl,0,by decide,?_, by rw [next]; exact .refl _⟩
      rw [← Option.some.inj fire]
      exact run.trans (increment s.counter low)
    · have same := test_fire mode loop fire
      refine ⟨q,hq,j,low,by rw [same]; exact run,?_⟩
      rw [same]
      exact .tail tests ⟨e,mem,src,dst,mode,loop,_,fire⟩
  | some r =>
    have entry : Tests s.counter q e.source := src.symm ▸ tests
    have ask : Request s.counter q (key r e.target) :=
      ⟨e,mem,r,mode,entry,⟨_,fire⟩,rfl⟩
    have site := exitSite hq ask
    have arrival := landing_low r hq
    have dest := Street.entry t.counter bound arrival
    refine ⟨_,bound,_,arrival,?_,by rw [dst]; exact .refl _⟩
    exact (run.trans (route hq low ask)).tail
      (settle (encode site) site (encode dest) dest (effect mode fire))

theorem compile_run {x : Nat}
    (path : Reaches (Step fixedProgram) zeroHaltConfiguration ⟨1,x⟩) :
    Reaches program.Step start (finish x) := by
  have encode {s : Configuration Nat} (h : Reaches (Step fixedProgram) zeroHaltConfiguration s) :
      PartialPath s := by
    induction h with
    | refl => exact ⟨278,le_rfl,0,by decide,.refl _,.refl _⟩
    | tail _ step ih => exact extend ih step
  obtain ⟨q,hq,j,low,run,tests⟩ := encode path
  exact run.trans (report hq low tests)

end Planar.Street
