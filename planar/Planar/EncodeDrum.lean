import Planar.Descent
import Planar.DecodeDrum

/-!
# Lifting logical runs to numerical walks

Choose a low representative, fire the arithmetic operation and use
the new high representative. The input occupies one fixed slot.
-/

namespace Planar.Drum.Scale
open Mortality OneCounter Sieve

variable {g : Scale} {m n p t j y z : Nat} {r : Ratio} {a b : Point}

/-- Physical address of a positive counter in a slot. -/
def pack (g : Scale) (y t : Nat) := g.stride*y+t-g.bias

theorem encode (g : Scale) (pos : 0<y) (t : Nat) : g.Code (g.pack y t) y t := by
  have le : g.bias≤g.stride :=
    (Nat.le_add_right _ _).trans g.room.le
  exact Nat.sub_add_cancel (le.trans ((Nat.le_mul_of_pos_right _ pos).trans (Nat.le_add_right _ _)))

theorem Code.fire (h : g.Code p y t) (k : g.Code m z j)
    (dial : r.den*t+cost r=r.num*j) (bill : r.den*y=r.num*z) : g.Fire r p m := by
  unfold Fire
  rw [h,k,Nat.mul_add r.den,Nat.mul_left_comm r.den g.stride,bill]
  rw [Nat.add_assoc,dial,Nat.mul_add,Nat.mul_left_comm g.stride r.num]

/-- A high representative awaiting its next instruction. -/
def Dock (g : Scale) (p : Nat) (q : Point) :=
  0<q.count ∧ Live q.phase q.word q.count ∧
    ∃ t, 200*period≤t ∧ t≤limit ∧ g.Code p q.count t ∧ Shows t q.phase q.word

theorem Dock.launch (base : g.Dock p a) (move : Step a b) :
    ∃ m, g.Dock m b ∧ Reaches g.Jump p m := by
  obtain ⟨pos,live,t,hi,top,src,showing⟩ := base
  obtain ⟨⟨r,event⟩,valid⟩ := move
  obtain ⟨s,j,low,modulo,dial,big,bound⟩ := select r t
  have less : s≤t := low.le.trans ((by decide : 3*period≤200*period).trans hi)
  obtain ⟨u,start,path⟩ := src.descend pos showing live top less modulo
  have next : 0<b.count :=
    Nat.pos_of_mul_pos_left (event.effect ▸ Nat.mul_pos (den_pos r) pos)
  have target := g.encode next j
  have read := (showing.transfer modulo).send dial event.turn event.ink
  have legal := target.legal bound read valid
  refine ⟨_,⟨next,valid,j,big,bound,target,read⟩,.tail path ?_⟩
  exact ⟨legal,period_pos.trans (target.big next),.inr ⟨r,start.fire target dial event.effect⟩⟩

theorem lift (base : g.Dock p a) (path : Travel a b) :
    ∃ m, g.Dock m b ∧ Reaches g.Jump p m := by
  induction path with
  | refl => exact ⟨_,base,.refl _⟩
  | tail _ step ih =>
    obtain ⟨_,prior,run⟩ := ih
    obtain ⟨m,land,more⟩ := prior.launch step
    exact ⟨m,land,run.trans more⟩

/-- Address queried by an input n. -/
def input (g : Scale) (n : Nat) := g.pack (2^n) startSlot

theorem base (g : Scale) (n : Nat) : g.Dock (g.input n) (first n) := by
  have pos : 0<2^n := Nat.pow_pos (by decide)
  exact ⟨pos,ready 1 _ initial_label,startSlot,start_bounds.1,start_bounds.2,g.encode pos _,first_slot⟩

theorem opened (g : Scale) (n : Nat) :
    period<g.input n ∧ Legal (g.input n) ∧ g.Trace n (g.input n) := by
  obtain ⟨pos,live,t,hi,top,code,sh⟩ := base g n
  have firstSim : Sim n 1 (2^n) :=
    .inl ⟨n,0,0,.refl _,by simp [primeClock]⟩
  have past : Past n 0 initialWord (2^n) := Past.start (by decide) firstSim initial_label
  obtain ⟨z,site,check⟩ := live
  exact ⟨code.big pos, code.legal top sh ⟨z,site,check⟩,
    t,_,_,_,z,top,code,sh,site,past,.inl check⟩

theorem exact_input (g : Scale) (n : Nat) :
    Reaches g.stencil.Step (13*period) (13*g.input n) ↔ SourceMachine.U2Halts n := by
  obtain ⟨big,ok,start⟩ := opened g n
  refine ⟨fun path => decode start (extract path),fun halt => ?_⟩
  obtain ⟨_,_,endAt,path⟩ := compile halt
  obtain ⟨m,⟨pos,_,_,_,_,code,showing⟩,run⟩ := lift (g.base n) path
  have last : period ∣ m := Nat.modEq_zero_iff_dvd.mp
    (code.vertical.trans (showing.exact endAt).modEq_zero_nat)
  exact transmit (period_pos.trans big) ok (run.trans (clean g (period_pos.trans (code.big pos)) last))

end Planar.Drum.Scale
