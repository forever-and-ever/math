import Planar.Descent
import Planar.Reap

/-!
# Lifting logical runs to numerical walks

Choose a low representative, fire the arithmetic operation and use
the new high representative. The input occupies one fixed slot.
-/

namespace Planar.Shuttle.Scale
open Mortality OneCounter

variable {g : Scale} {m n p t j y z : Nat} {r : Ratio} {a b : Register}

/-- Physical address of a positive counter in a slot. -/
def pack (g : Scale) (y t : Nat) := g.stride*y+t-g.bias

theorem encode (g : Scale) (pos : 0<y) (t : Nat) : g.Code (g.pack y t) y t := by
  have le : g.bias≤g.stride :=
    by have := g.room; omega
  exact Nat.sub_add_cancel (le.trans ((Nat.le_mul_of_pos_right _ pos).trans (Nat.le_add_right _ _)))

theorem Code.fire (h : g.Code p y t) (k : g.Code m z j)
    (dial : r.den*t+cost r=r.num*j) (bill : r.den*y=r.num*z) : g.Fire r p m := by
  unfold Fire
  rw [h,k,Nat.mul_add r.den,Nat.mul_left_comm r.den g.stride,bill]
  rw [Nat.add_assoc,dial,Nat.mul_add,Nat.mul_left_comm g.stride r.num]

/-- A high representative awaiting its next instruction. -/
def Dock (g : Scale) (p : Nat) (q : Register) :=
  Live q.z q.a q.b ∧ ∃ t, 200*stepSize≤t ∧ t≤limit ∧
    g.Code p (data q.a q.b) t ∧ angle t=q.z

theorem Dock.launch (base : g.Dock p a) (move : Raw a b) :
    ∃ m, g.Dock m b ∧ Reaches g.Jump p m := by
  obtain ⟨live,t,hi,top,src,showing⟩ := base
  obtain ⟨r,turn,event,valid⟩ := move
  have divides : r.num ∣ data a.a a.b := by
    have bill := event.bill
    cases r <;> simp only [Ratio.num,Ratio.den] at bill ⊢ <;> omega
  obtain ⟨s,j,low,modulo,dial,phase,big,bound⟩ :=
    select r t _ (dvd_mul_of_dvd_right divides g.stride)
  have less : s≤t := low.le.trans ((by decide : 12*stepSize≤200*stepSize).trans hi)
  obtain ⟨u,start,path⟩ := src.descend (by rw [showing]; exact live) top less modulo
  have target := g.encode (data_pos b.a b.b) j
  have read : angle j=b.z := by
    rw [← rotate (r := r) (t := s) (j := j) (dial ▸ Nat.ModEq.refl _),
      angle_eq modulo,showing,turn]
  have legal := target.legal bound (by rw [read]; exact valid)
  refine ⟨_,⟨valid,j,big,bound,target,read⟩,.tail path ?_⟩
  exact ⟨legal,stepSize_pos.trans (target.big (data_pos _ _)),
    .inr ⟨start.clearance (data_pos _ _),
      .trade r ((g.fire_iff r).mp (start.fire target dial event.bill)) (by rw [charge,← Nat.add_assoc,start]; exact phase)⟩⟩

theorem lift (base : g.Dock p a) (path : Reaches Raw a b) :
    ∃ m, g.Dock m b ∧ Reaches g.Jump p m := by
  induction path with
  | refl => exact ⟨_,base,.refl _⟩
  | tail _ step ih =>
    obtain ⟨_,prior,run⟩ := ih
    obtain ⟨m,land,more⟩ := prior.launch step
    exact ⟨m,land,run.trans more⟩

/-- Address queried by an input n. -/
def input (g : Scale) (n : Nat) := g.pack (data (initialPower n) 0) startSlot

theorem base (g : Scale) (n : Nat) : g.Dock (g.input n) (beginAt n) :=
  ⟨ready n,startSlot,start_bounds.1,start_bounds.2,g.encode (data_pos _ _) _,first_slot⟩

theorem opened (g : Scale) (n : Nat) :
    stepSize<g.input n ∧ Legal (g.input n) ∧ g.Trace n (g.input n) := by
  have src : g.Code (g.input n) (data (initialPower n) 0) startSlot :=
    g.encode (data_pos _ _) _
  have first : Lit (angle startSlot) .free := by
    rw [first_slot]
    exact .center start_phase (by rw [start_board]; exact Board.firstSite)
  refine ⟨src.big (data_pos _ _),src.legal start_bounds.2 ⟨_,first,trivial⟩,
    startSlot,_,_,start_bounds.2,src,⟨_,first,.inl trivial⟩,?_⟩
  rw [first_slot]
  rintro (bad|⟨_,w,_,_,run⟩)
  · contradiction
  · exact Wins.sound (a := period*(14*2^n)) (b := 0) start_lt start_phase
      (by rw [start_board]; exact Current.initial n) run

theorem exact_input (g : Scale) (n : Nat) :
    Reaches g.Jump (g.input n) stepSize ↔ SourceMachine.U2Halts n := by
  refine ⟨decode (g.opened n).2.2,fun halt => ?_⟩
  obtain ⟨_,_,path⟩ := send halt
  obtain ⟨m,⟨_,_,_,_,code,showing⟩,run⟩ := lift (g.base n) path
  have last : stepSize ∣ m := Nat.modEq_zero_iff_dvd.mp
    (code.vertical.trans (axis.mp showing).modEq_zero_nat)
  exact run.trans (clean g (stepSize_pos.trans (code.big (data_pos _ _))) last)

end Planar.Shuttle.Scale
