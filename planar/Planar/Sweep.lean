import Planar.Crossbar

/-! # Executing an exact number of groups -/

namespace Planar.Shuttle
open Mortality.OneCounter (Reaches)

variable {s t i j m x y n : Nat} {r : Task} {p q : Scene}

/-- Reach a point in a group with the specified initial balances. -/
private def Flying (p : Scene) (t : Nat) (r : Task) (m i x y : Nat) :=
  ∃ a b, Reaches Edge p ⟨.body t r m i,a,b⟩ ∧ r.Paid i x y a b

private theorem Flying.advance (st : Flying p t r m i x y) (funds : 14*r.quota≤x)
    (le : i≤j) (lt : j<r.width) : Flying p t r m j x y := by
  induction j, le using Nat.le_induction with
  | base => exact st
  | @succ j _ ih =>
    obtain ⟨a,b,reach,bill⟩ := ih (by omega)
    obtain ⟨c,d,move⟩ := bill.can funds (by omega)
    exact ⟨c,d,.tail reach ⟨.free,.work lt,move,trivial⟩,bill.step move⟩

private theorem Flying.depart (st : Flying p t r m i x y) (time : i<r.width)
    (funds : 14*r.quota≤x) {z : Node} {g : Check}
    (arc : Arc (.body t r m (r.width-1)) z g)
    (accept : g.Holds (x-14*r.quota) (y+14*r.gain)) :
    Reaches Edge p ⟨z,x-14*r.quota,y+14*r.gain⟩ := by
  obtain ⟨a,b,reach,bill⟩ := st.advance (j := r.width-1) funds (by omega) (by omega)
  obtain ⟨c,d,move⟩ := bill.can funds (by omega)
  have done := bill.step move
  rw [show r.width-1+1=r.width by omega] at done
  obtain ⟨out,income⟩ := done.close
  have cash : x-14*r.quota=c := by omega
  exact .tail reach ⟨g,arc,by rw [cash,← income]; exact move,accept⟩

private theorem Flying.land (st : Flying p t r m i (14*r.quota) y)
    (time : i<r.width) (ok : r.accepts (m+1)) :
    Reaches Edge p ⟨.turn t,0,y+14*r.gain⟩ := by
  have final := st.depart time le_rfl (.turn (by omega) ok)
    (show 14*r.quota-14*r.quota=0 by omega)
  simpa only [Nat.sub_self] using final

private theorem Flying.again (st : Flying p t r (m%r.cycle) i (14*(r.quota*(n+1))) y)
    (time : i<r.width) :
    Flying p t r ((m+1)%r.cycle) 0 (14*(r.quota*n)) (y+14*r.gain) := by
  have final := st.depart time (by rw [Nat.mul_succ]; omega) (.repeatGroup (by omega)) trivial
  rw [Nat.mod_add_mod, Nat.mul_succ,
    show 14*(r.quota*n+r.quota)-14*r.quota=14*(r.quota*n) by omega] at final
  exact ⟨_,_,final,r.ready _ _⟩

private theorem Flying.groups
    (st : Flying p t r (m%r.cycle) i (14*(r.quota*(n+1))) y)
    (time : i<r.width) (ok : r.accepts (m+(n+1))) :
    Reaches Edge p ⟨.turn t,0,y+14*(r.gain*(n+1))⟩ := by
  induction n generalizing m i y with
  | zero =>
    have allow : r.accepts (m%r.cycle+1) := by
      unfold Task.accepts at ok ⊢
      rwa [Nat.mod_add_mod]
    rw [Nat.mul_one] at st ⊢
    exact st.land time allow
  | succ n ih =>
    have path := ih (st.again time) (by have := r.room; omega)
      (by rwa [show m+1+(n+1)=m+(n+1+1) by omega])
    rwa [Nat.mul_succ r.gain (n+1),
      show y+14*(r.gain*(n+1)+r.gain)=y+14*r.gain+14*(r.gain*(n+1)) by omega]

private theorem pump (n : Nat) (paid : Reaches Edge p ⟨.turn t,x,n+1⟩) :
    Reaches Edge p ⟨.enter t,x+5*(n+1),0⟩ := by
  induction n generalizing x with
  | zero => exact .tail paid ⟨.right,.home,⟨rfl,rfl⟩,rfl⟩
  | succ n ih =>
    have step : Edge ⟨.turn t,x,n+2⟩ ⟨.turn t,x+5,n+1⟩ :=
      ⟨.free,.pump,⟨rfl,rfl⟩,trivial⟩
    rw [show x+5*(n+1+1)=x+5+5*(n+1) by omega]
    exact ih (.tail paid step)

theorem travel (order : Order s r t) (small : t≤278) (count : 0<n)
    (ok : r.accepts n) :
    Reaches Edge (entry s (r.quota*n)) (entry t (5*(r.gain*n))) := by
  obtain ⟨n,rfl⟩ : ∃ m, n=m+1 := ⟨n-1,by omega⟩
  have start := r.ready (14*(r.quota*(n+1))) 0
  obtain ⟨c,d,move⟩ := start.can (by rw [Nat.mul_succ]; omega) (by have := r.room; omega)
  have st : Flying (entry s (r.quota*(n+1))) t r (0%r.cycle) 1 (14*(r.quota*(n+1))) 0 := by
    rw [Nat.zero_mod]
    refine ⟨c,d,Reaches.single ⟨.free,.start small order,?_,trivial⟩,start.step move⟩
    rwa [r.first] at move
  have reached := st.groups r.room (by rwa [Nat.zero_add])
  have pos : 0<r.gain := by cases r <;> decide
  have big : 0<0+14*(r.gain*(n+1)) := by positivity
  obtain ⟨m,eq⟩ : ∃ m, 0+14*(r.gain*(n+1))=m+1 := ⟨14*(r.gain*(n+1))-1,by omega⟩
  rw [eq] at reached
  have home := pump m reached
  unfold entry
  rwa [show 14*(5*(r.gain*(n+1)))=0+5*(m+1) by omega]

end Planar.Shuttle
