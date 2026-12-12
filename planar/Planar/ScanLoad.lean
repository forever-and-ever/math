import Planar.Crossbar

/-!
# Recovering the source run

Before turning, the books record all completed groups and a prefix of
the current one. After turning, one linear conservation law suffices.
-/

namespace Planar.Shuttle
open Mortality

/-- What a prefix of the transfer program certifies. -/
inductive Sound (n : Nat) : Node → Nat → Nat → Prop
  | start {s x} (run : Active n s x) : Sound n (.enter s) (14*x) 0
  | group {s t r m i x a b} (order : Order s r t)
      (run : Active n s (r.quota*m+x))
      (paid : r.Paid i (14*x) (14*(r.gain*m)) a b) :
      Sound n (.body t r (m%r.cycle) i) a b
  | home {t x a b} (run : Active n t x) (bill : a+5*b=14*x) :
      Sound n (.turn t) a b

variable {n a b c d : Nat} {p q : Node} {g : Check}

theorem Sound.advance (good : Sound n p a b) (arc : Arc p q g)
    (go : p.side.Move a b c d) (h : g.Holds c d) : Sound n q c d := by
  cases good with
  | @start s x run =>
    cases arc with
    | @start _ t r _ rule =>
      have opening : r.Paid 0 (14*x) (14*(r.gain*0)) (14*x) 0 := by simpa using r.ready (14*x) 0
      have first : (r.side 0).Move (14*x) 0 c d := r.first.symm ▸ go
      exact .group (m := 0) rule (by simpa using run) (opening.step first)
  | @group s t r m i x a b order run paid =>
    have next := paid.step go
    cases arc with
    | work => exact .group order run next
    | repeatGroup last =>
      rw [last] at next
      obtain ⟨out,income⟩ := next.close
      have low : r.quota≤x := by omega
      have balance : r.quota*(m+1)+(x-r.quota)=r.quota*m+x := by rw [Nat.mul_succ]; omega
      rw [Nat.mod_add_mod]
      refine Sound.group (m := m+1) (x := x-r.quota) order (balance.symm ▸ run) ?_
      have first := r.ready (14*(x-r.quota)) (14*(r.gain*(m+1)))
      rw [show c=14*(x-r.quota) by omega,show d=14*(r.gain*(m+1)) by rw [Nat.mul_succ]; omega]
      exact first
    | turn last allow =>
      rw [last] at next
      obtain ⟨out,income⟩ := next.close
      change c=0 at h
      have mass : r.quota*m+x=r.quota*(m+1) := by rw [Nat.mul_succ]; omega
      have permit : r.accepts (m+1) := by
        unfold Task.accepts at allow ⊢
        rwa [Nat.mod_add_mod] at allow
      refine .home (run.step order mass permit) ?_
      rw [Nat.mul_succ]
      omega
  | @home t x a b run bill =>
    change c=a+5 ∧ b=d+1 at go
    cases arc with
    | pump => exact .home run (by omega)
    | home =>
      change d=0 at h
      rw [h,show c=14*x by omega]
      exact .start run

theorem decode (walk : OneCounter.Reaches Edge (entry 1 (2^n)) ⟨.enter 278,a,b⟩) :
    SourceMachine.U2Halts n := by
  have trace {z : Scene} (path : OneCounter.Reaches Edge (entry 1 (2^n)) z) :
      Sound n z.node z.a z.b := by
    induction path with
    | refl => exact .start (.start n)
    | tail _ step ih =>
      obtain ⟨_,arc,go,h⟩ := step
      exact ih.advance arc go h
  cases trace walk with
  | start run => exact run.halt

end Planar.Shuttle
