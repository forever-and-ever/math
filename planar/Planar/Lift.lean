import Planar.Trades

/-! # Realizing every numerical walk and closing the simulation -/

namespace Planar.Shuttle.Scale
open Mortality Compiler Tape OneCounter Prism Sieve
noncomputable section
variable {g : Scale} {z a b m p : Nat} {long : Bool}

theorem Route.payGate (large : 2*g.charge<p) (mark : (p+g.charge)%7=2)
    (win : g.Can z front (g.radix^p) (g.backing p)) :
    g.Route z .pay (g.radix^(p+g.charge)) 1 := by
  have high := g.fee_high
  have pos : 0<p+g.charge := by omega
  have check : g.Charge true (p+g.charge) :=
    ⟨by have := g.affordable true; omega,fun _ => ⟨by omega,mark⟩⟩
  exact ⟨_,(g.restored pos).symm,Can.reload check (by rw [fee]) win⟩

private theorem arm (cost : a+b=m+g.shift) (high : 4<b) (tint : a%7=2) (mark : b%7=phase long)
    (ok : Admit m)
    (tail : g.Route z .split (g.radix^a) (1+g.radix^(a+b)-g.radix^a)) :
    g.Can z front (g.radix^m) (g.backing m) := by
  have eq : g.radix^(m+g.shift)=g.radix^b*g.radix^a := by rw [← pow_add,← cost,Nat.add_comm b]
  have ask : Delay (.arm long) b := ⟨high,mark⟩
  have ready := Can.delay b (by simp) ask eq tail
  have drop : g.radix^(m+g.shift)/g.radix=g.radix^(m+g.shift-1) := by
    have pos := g.delay_pos m
    rw [← g.restored (by omega : 0<m+g.shift),Int.mul_ediv_cancel_left _ g.radix_ne]
  rw [drop,cost] at ready
  have small : phase long≤3 := by cases long <;> decide
  exact Can.opening ok ⟨rfl,.inr (.inr ⟨long,by omega,rfl⟩)⟩ ready

private theorem trade (ok : Admit m) (large : 2*g.charge<p)
    (drop : Drop (m+g.shift) (p+g.charge)) (win : g.Can z front (g.radix^p) (g.backing p)) :
    g.Can z front (g.radix^m) (g.backing m) := by
  have := g.fee_high
  cases drop with
  | trade r bill mark =>
    have start := Route.payGate large mark win
    cases r with
    | two =>
      change 3*(p+g.charge)=2*(m+g.shift) at bill
      let t := m+g.shift-(p+g.charge)
      have length : p+g.charge=t*2 := by unfold t; omega
      have color : t%7=1 := by omega
      rw [length] at start mark
      have route := Route.two (by omega) color start
      rw [show t*3=t*2+t by omega] at route
      exact arm (by unfold t; omega) (by omega) mark (long := false) color ok route
    | three =>
      change 4*(p+g.charge)=3*(m+g.shift) at bill
      let t := m+g.shift-(p+g.charge)
      have length : p+g.charge=t*3 := by unfold t; omega
      have color : t%7=3 := by omega
      rw [length] at start mark
      have route := Route.three (by omega) color start
      rw [show t*4=t*3+t by omega] at route
      exact arm (by unfold t; omega) (by omega) mark (long := true) color ok route

theorem transmit (pos : 0<z) (legal : Legal z) (path : Reaches g.Jump z m) :
    g.Can z front (g.radix^m) (g.backing m) := by
  induction path with
  | refl => exact Can.opening ⟨pos,legal⟩ ⟨rfl,.inl rfl⟩ (Can.done g z)
  | tail _ step ih =>
    obtain ⟨valid,high,move⟩ := step
    rcases move with rfl|⟨space,action⟩
    · exact Can.opening ⟨high,valid⟩ ⟨rfl,.inr (.inl rfl)⟩ (Can.rise ih)
    · exact trade ⟨high,valid⟩ space action ih

/-- Initial vertex. -/
def startAt (g : Scale) := g.face front reset

/-- Origin of all queries. -/
def source (g : Scale) := g.engine.point g.startAt (g.radix^stepSize) (g.backing stepSize)

/-- Input-dependent destination, after checking the input length. -/
def destination (g : Scale) (z : Nat) :=
  g.engine.point (.inl .stop) (g.radix^(z+g.shift-1)) (g.backing z)

theorem exact_run (g : Scale) (pos : 0<z) (legal : Legal z) :
    ProjectivelyReachable (g.motor.matrices.map IntMatrix2.cast) g.source (g.destination z) ↔
      Reaches g.Jump z stepSize := by
  refine (Machine.unrestricted (m := g.motor) (z := g.target z) (v := g.source)).trans ?_
  constructor
  · rintro ⟨n,h⟩
    exact Run.inverse (g := g) (n := n) ⟨reset,h⟩
  · exact fun path => transmit pos legal path reset

theorem simulate (g : Scale) (n : Nat) :
    ProjectivelyReachable (g.motor.matrices.map IntMatrix2.cast) g.source (g.destination (g.input n)) ↔
      SourceMachine.U2Halts n :=
  (g.exact_run (stepSize_pos.trans (g.opened n).1) (g.opened n).2.1).trans (g.exact_input n)

end
end Planar.Shuttle.Scale
