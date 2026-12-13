import Planar.Impact

/-!
# Decoding unrestricted numerical walks

Track a slot with its control and exponents. On arrival the divisibility
test may still be outstanding, but the next ordinary arithmetic step
is below the inspection. A direct jump onto the axis is different:
its predecessor cannot be a hub, so it needs no data test.
-/

namespace Planar.Shuttle.Scale
open Mortality OneCounter

/-- The test has been witnessed, or a compulsory inspection lies below. -/
def Due (t a b : Nat) :=
  ∃ h, Lit (angle t) h ∧ (h.Holds a b ∨ ∃ j<t, j ≡ t [MOD stepSize] ∧ Inspect j)

/-- An accepting continuation, including the current test unless already at the target. -/
def Future (z a b : Nat) :=
  z=stop ∨ ∃ h w, Lit z h ∧ h.Holds a b ∧ Wins z a b w

/-- At this length, any accepting continuation would certify the input. -/
def Trace (g : Scale) (n p : Nat) :=
  ∃ t a b, t≤limit ∧ g.Code p (data a b) t ∧ Due t a b ∧
    (Future (angle t) a b → SourceMachine.U2Halts n)

variable {g : Scale} {n p m t j a b : Nat} {r : Ratio} {h : Check}

theorem Trace.halt (walk : g.Trace n p) (done : stepSize ∣ p) : SourceMachine.U2Halts n := by
  obtain ⟨_,_,_,_,src,_,claim⟩ := walk
  exact claim (.inl (axis.mpr (Nat.modEq_zero_iff_dvd.mp
    (src.vertical.symm.trans done.modEq_zero_nat))))

private theorem descend (walk : g.Trace n p) (step : p=m+stepSize) (ok : Legal m) :
    SourceMachine.U2Halts n ∨ g.Trace n m := by
  rcases ok with done|⟨j,h,low,lit,tag,guard⟩
  · exact .inl (walk.halt (step.symm ▸ dvd_add done (dvd_refl _)))
  obtain ⟨t,a,b,hi,src,⟨k,prior,due⟩,claim⟩ := walk
  obtain ⟨eq,land⟩ := src.drop step hi low tag
  have same : t ≡ j [MOD stepSize] := by simp only [eq,Nat.ModEq,Nat.add_mod_right]
  rw [angle_eq same] at prior claim
  refine .inr ⟨j,a,b,low,land,?_,claim⟩
  rcases due with now|⟨i,lt,tagged,ask⟩
  · exact ⟨k,prior,.inl now⟩
  have modj := tagged.trans same
  by_cases before : i<j
  · exact ⟨k,prior,.inr ⟨i,before,modj,ask⟩⟩
  have d : stepSize ∣ i-j := (Nat.modEq_iff_dvd' (by omega : j ≤ i)).mp modj.symm
  have equal : i=j := by
    by_contra wrong
    have := Nat.le_of_dvd (by omega : 0 < i-j) d
    omega
  subst i
  exact ⟨h,lit,.inl (land.collected ask (guard ask))⟩

private theorem exit (lit : Lit (angle t) h) (eq : r.go (angle t)=stop) :
    Future (angle t) a b := by
  have off : angle t%pitch≠hub := by
    intro hit
    have last := congrArg (·%pitch) eq
    rw [Ratio.local_phase,hit,stop_phase] at last
    exact (by cases r <;> decide : r.hop hub≠hub) last
  have free : h=.free := by
    rcases lit.2 with home|plain|⟨_,_,_,_,_,_,_,rfl⟩
    · exact (off home.1).elim
    · exact plain.2
    · rfl
  subst h
  exact .inr ⟨_,_,lit,trivial,.stop eq⟩

private theorem arith (walk : g.Trace n p) (step : g.Fire r p m) (ok : Legal m) :
    SourceMachine.U2Halts n ∨ g.Trace n m := by
  obtain ⟨t,a,b,hi,src,⟨k,prior,due⟩,claim⟩ := walk
  rcases ok with done|⟨j,h,low,lit,tag,_⟩
  · exact .inl (claim (exit prior ((rotate (step.exit src done)).trans (by decide))))
  have hit := src.land step hi low tag
  obtain ⟨small,big⟩ := landing_bounds r hit low
  obtain ⟨x,code,effect⟩ := src.counter step hit
  obtain ⟨c,d,move,rfl⟩ := factor effect
  have turn : r.go (angle t)=angle j := rotate (hit ▸ Nat.ModEq.refl _)
  have paid : k.Holds a b := by
    rcases due with now|⟨_,_,_,test⟩
    · exact now
    · have := test.1
      omega
  refine .inr ⟨j,c,d,low,code,⟨h,lit,.inr (checkpoint big)⟩,fun next => claim ?_⟩
  rw [← turn] at next
  rcases next with done|⟨_,_,good,ok,later⟩
  · exact exit prior done
  · exact .inr ⟨k,_,prior,paid,.step move good ok later⟩

theorem decode (initial : g.Trace n p) (path : Reaches g.Jump p stepSize) :
    SourceMachine.U2Halts n := by
  have read {m : Nat} (h : Reaches g.Jump p m) : SourceMachine.U2Halts n ∨ g.Trace n m := by
    induction h with
    | refl => exact .inr initial
    | tail _ step ih =>
      rcases ih with done|walk
      · exact .inl done
      rcases step with ⟨ok,_,drop|⟨_,move⟩⟩
      · exact descend walk drop ok
      · cases move with
        | trade r bill _ => exact arith walk ((g.fire_iff r).mpr bill) ok
  exact (read path).elim id (fun h => h.halt (dvd_refl _))

end Planar.Shuttle.Scale
