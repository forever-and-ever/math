import Planar.Light

/-!
# Recovering clock ticks from an arbitrary fraction path

A final hit needs no data test or even an exact last division.
Permission is already recorded after the fourth letter. The final
setting of the dials forces the node that was executing to be halt.
-/

namespace Planar.Shuttle
open Mortality Paths

theorem Paths.small {t : Nat} {l : List Ratio} (lt : t<stepSize) : Paths.apply t l<stepSize := by
  induction l generalizing t with
  | nil => exact lt
  | cons r l ih => exact ih (r.go_small _)

/-- A word that reaches the target. The final letter tests only the control. -/
inductive Wins : Nat → Nat → Nat → List Ratio → Prop
  | stop {z a b r} (endAt : Ratio.go r z=Shuttle.stop) : Wins z a b [r]
  | step {z a b i j r g w} (move : Ratio.Move r a b i j) (lit : Lit (r.go z) g)
      (ok : g.Holds i j) (later : Wins (r.go z) i j w) : Wins z a b (r::w)

namespace Wins
variable {z a b n : Nat} {u v w : List Ratio}

theorem trail (run : Wins z a b w) :
    w≠[] ∧ clear (z%pitch) w=true ∧ Paths.apply z w=Shuttle.stop := by
  induction run with
  | @stop z _ _ r endAt =>
    refine ⟨by simp,?_,endAt⟩
    rw [clear,← Ratio.local_phase,endAt,stop_phase,home,clear]
    rfl
  | step _ lit _ _ ih =>
    refine ⟨by simp,?_,ih.2.2⟩
    rw [clear,← Ratio.local_phase,lit.1,ih.2.1]
    rfl

private theorem peel (run : Wins z a b (u++v)) (more : v≠[]) :
    ∃ i j, Trip u a b i j ∧ Wins (Paths.apply z u) i j v ∧
      (u≠[] → ∃ g, Lit (Paths.apply z u) g ∧ g.Holds i j) := by
  induction u generalizing z a b with
  | nil => exact ⟨a,b,.nil,run,fun bad => (bad rfl).elim⟩
  | cons r u ih =>
    rw [List.cons_append] at run
    generalize eq : u++v=l at run
    cases run with
    | stop => simp [more] at eq
    | step move lit ok next =>
      subst l
      obtain ⟨i,j,h,future,check⟩ := ih next
      refine ⟨i,j,.cons move h,future,fun _ => ?_⟩
      by_cases ne : u=[]
      · subst u
        cases h
        exact ⟨_,lit,ok⟩
      · exact check ne

private theorem bounded {l : Nat} (len : w.length≤l) (low : z<stepSize) (eq : z%pitch=hub)
    (good : Current n (dials z) a b) (run : Wins z (unit*a) (unit*b) w) :
    SourceMachine.U2Halts n := by
  induction l generalizing w z a b with
  | zero =>
    have := List.length_pos_iff.mpr run.trail.1
    omega
  | succ l ih =>
    obtain ⟨ne,passed,endAt⟩ := run.trail
    have goal : pose (z%pitch) w=hub := by rw [← phase,endAt,stop_phase]
    rw [eq] at passed goal
    obtain ⟨s,p,tail,rfl⟩ := parse ne passed goal
    have yes : (dials z).Permit s p := by
      rw [word,List.append_assoc] at run
      have rest_ne : rest s p≠[] := by
        intro empty
        have last := (body s p).2.2.2.2.2
        rw [empty,pose] at last
        exact separated s p last
      obtain ⟨_,_,_,_,test⟩ := run.peel (by simp [rest_ne])
      obtain ⟨_,lit,_⟩ := test (by cases s <;> cases p <;> decide)
      exact lit.permit low eq
    have tick := ticks z s p
    by_cases done : tail=[]
    · rw [done,List.append_nil] at endAt
      rw [endAt,stop_board] at tick
      exact good.finish yes tick
    obtain ⟨_,_,paid,future,test⟩ := run.peel done
    obtain ⟨g,lit,ok⟩ := test (List.length_pos_iff.mp (positive s p))
    obtain ⟨i,j,rfl,rfl,move⟩ := transfer paid
    have homeAt : Paths.apply z (word s p)%pitch=hub := by rw [phase,eq,through]
    rcases good.next yes tick move (lit.board homeAt) (Check.lower ok) with next|halt
    · refine ih ?_ (Paths.small low) homeAt next future
      rw [List.length_append] at len
      have := positive s p
      omega
    · exact halt

theorem sound (low : z<stepSize) (eq : z%pitch=hub)
    (good : Current n (dials z) a b) (run : Wins z (unit*a) (unit*b) w) :
    SourceMachine.U2Halts n :=
  bounded le_rfl low eq good run

end Wins
end Planar.Shuttle
