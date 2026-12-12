import Planar.Impact

/-!
# Decoding unrestricted walks

At a high slot the data test need not hold yet. Instead the remaining
descent must cross a slot imposing it. A contraction is impossible until
the obligation has been discharged.
-/

namespace Planar.Drum.Scale
open Mortality Sieve OneCounter

/-- A reachable position, with a possibly outstanding test. -/
def Trace (g : Scale) (n p : Nat) :=
  ∃ t e u y z, t≤limit ∧ g.Code p y t ∧ Shows t e u ∧ Site e u z ∧
    Past n e u y ∧ Due t y z

variable {g : Scale} {n p m t j e u y z : Nat} {r : Ratio}

theorem Trace.halt (walk : g.Trace n p) (done : period ∣ p) : SourceMachine.U2Halts n := by
  obtain ⟨t,e,u,y,_,_,code,sh,site,past,_⟩ := walk
  have axis := Shows.axis.transfer (code.vertical.symm.trans done.modEq_zero_nat)
  obtain ⟨rfl,h⟩ := sh.unique axis (phase_lt site.phase) (by decide)
  exact past.finish (h.of_dvd (by decide))

private theorem descend (src : g.Code p y t) (sh : Shows t e u) (site : Site e u z)
    (prior : Past n e u y) (due : Due t y z) (hi : t≤limit)
    (step : p=m+period) (ok : Legal m) :
    SourceMachine.U2Halts n ∨ g.Trace n m := by
  rcases ok with axis|⟨j,f,v,a,low,showing,entered,tag,guard⟩
  · have here : g.Trace n p := ⟨t,e,u,y,z,hi,src,sh,site,prior,due⟩
    exact .inl (here.halt (step.symm ▸ dvd_add axis (dvd_refl _)))
  obtain ⟨eq,land⟩ := src.drop step hi low tag
  have same : t ≡ j [MOD period] := by simp only [eq,Nat.ModEq,Nat.add_mod_right]
  have read := sh.transfer same.symm
  obtain ⟨rfl,word⟩ := read.unique showing (phase_lt site.phase) (phase_lt entered.phase)
  obtain rfl : z=a := site.unique (entered.transfer word)
  refine .inr ⟨j,e,u,y,z,low,land,read,site,prior,?_⟩
  rcases due with now | ⟨i,lt,tagged,ask⟩
  · exact .inl now
  have modj := tagged.trans same
  by_cases before : i<j
  · exact .inr ⟨i,before,modj,ask⟩
  have d : period ∣ i-j := (Nat.modEq_iff_dvd' (by omega : j ≤ i)).mp modj.symm
  have equal : i=j := by
    by_contra wrong
    have := Nat.le_of_dvd (by omega : 0 < i-j) d
    omega
  subst i
  exact .inl (land.collected site ask (guard ask))

private theorem arith (src : g.Code p y t) (sh : Shows t e u) (site : Site e u z)
    (prior : Past n e u y) (due : Due t y z) (hi : t≤limit)
    (step : g.Fire r p m) (ok : Legal m) :
    SourceMachine.U2Halts n ∨ g.Trace n m := by
  rcases ok with axis | ⟨j,f,v,a,low,showing,entered,tag,_⟩
  · obtain ⟨turn,ink⟩ := sh.read Shows.axis (by decide) (step.exit src axis)
    have other : e≠beat 17 := by
      rintro rfl
      exact (by cases r <;> decide : go r (beat 17)≠0) turn
    exact .inl (prior.axis ⟨z,site,.inl (site.plain other)⟩ turn ink)
  have same := src.land step hi low tag
  obtain ⟨small,big⟩ := landing_bounds r same low
  obtain ⟨x,code,effect⟩ := src.counter step same
  obtain ⟨turn,ink⟩ := sh.read (r := r) showing (phase_lt entered.phase) (same ▸ Nat.ModEq.refl _)
  have live : Live e u y := ⟨z,site,due.low small⟩
  have send : Stroke r e u y f v x := ⟨turn,ink,effect⟩
  exact .inr ⟨j,f,v,x,a,low,code,showing,entered,prior.next live send entered,Due.high big _ _⟩

theorem decode (start : g.Trace n p) (path : Reaches g.Jump p period) : SourceMachine.U2Halts n := by
  have read {m : Nat} (h : Reaches g.Jump p m) : SourceMachine.U2Halts n ∨ g.Trace n m := by
    induction h with
    | refl => exact .inr start
    | tail _ step ih =>
      rcases ih with done|⟨_,_,_,_,_,hi,src,sh,site,prior,due⟩
      · exact .inl done
      rcases step with ⟨ok,_,walk|⟨_,move⟩⟩
      · exact descend src sh site prior due hi walk ok
      · exact arith src sh site prior due hi move ok
  exact (read path).elim id (fun h => h.halt (dvd_refl _))

end Planar.Drum.Scale
