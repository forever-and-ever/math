import Planar.EncodeStreet

/-!
# From the reversed counter program to the numerical graph

A path may finish partway through its string of tests. Keep that suffix
apart until the next arithmetic instruction, or dispatch it directly to
the final column.
-/

namespace Planar.Street.Gauge
open Mortality OneCounter Sieve

/-- The pending tests are all at the current counter value. -/
def PartialPath (g : Gauge) (s : Configuration Nat) :=
  ∃ q ≤ 278, g.Arrived s.counter q ∧ Tests s.counter q s.state

private theorem extend {g : Gauge} {s t : Configuration Nat} (before : g.PartialPath s)
    (move : Step fixedProgram s t) : g.PartialPath t := by
  obtain ⟨q,hq,run,tests⟩ := before
  obtain ⟨e,mem,src,dst,fire⟩ := move
  obtain ⟨_,bound,inc⟩ := Network.bounds mem
  cases mode : ratio e.instruction with
  | none =>
    by_cases loop : e.instruction=.increment
    · have h := inc loop
      have next : t.state=278 := dst.symm.trans h.2
      exact ⟨278,le_rfl,g.choose _,by rw [next]; exact .refl _⟩
    · have same := test_fire mode loop fire
      refine ⟨q,hq,by rw [same]; exact run,?_⟩
      rw [same]
      exact .tail tests ⟨e,mem,src,dst,mode,loop,_,fire⟩
  | some r =>
    have entry : Tests s.counter q e.source := src.symm ▸ tests
    have ask : Request s.counter q (key r e.target) :=
      ⟨e,mem,r,mode,entry,⟨_,fire⟩,rfl⟩
    exact ⟨_,bound,call hq bound run ask (effect mode fire),by rw [dst]; exact .refl _⟩

theorem compile_run (g : Gauge) {x : Nat}
    (path : Reaches (Step fixedProgram) zeroHaltConfiguration ⟨1,x⟩) :
    g.Reached (g.pack x last goal) := by
  have build {s : Configuration Nat} (h : Reaches (Step fixedProgram) zeroHaltConfiguration s) :
      g.PartialPath s := by
    induction h with
    | refl => exact ⟨278,le_rfl,g.choose _,.refl _⟩
    | tail _ step ih => exact extend ih step
  obtain ⟨q,hq,run,tests⟩ := build path
  exact report hq run tests

end Planar.Street.Gauge
