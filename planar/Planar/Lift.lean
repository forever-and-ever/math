import Planar.Trades

/-! # Realizing every numerical walk and closing the simulation -/

namespace Planar.Shuttle.Scale
open Mortality Compiler Tape OneCounter Prism Sieve
noncomputable section
variable {g : Scale} {z a b m p : Nat} {paid long : Bool}

theorem Route.payGate (win : g.Can z (front true) (g.radix^p) (g.backing p)) :
    g.Route z .pay (g.radix^(p+g.charge)) 1 := by
  have high := g.fee_high
  have pos : 0<p+g.charge := by omega
  have eq : g.radix^(p+g.charge-1)=g.radix^(g.skip .pay)*g.radix^p := by
    rw [skip,← pow_add,show p+g.charge-1=g.charge-1+p by omega]
  refine ⟨_,(g.restored pos).symm,Can.gate (by decide) eq ?_⟩
  rw [if_pos (by decide : Calendar.Band.pay.shear=true),adjust _ _ (by decide),
    pow_succ',mul_assoc,← eq,g.restored pos,add_sub_cancel_right,
    mul_comm (g.radix^g.shift),← pow_add]
  exact win

private theorem arm (cost : a+b=m+g.shift) (high : 4<b) (tint : a%7=2) (mark : b%7=phase long)
    (ok : g.Admit paid m)
    (tail : g.Route z .split (g.radix^a) (1+g.radix^(a+b)-g.radix^a)) :
    g.Can z (front paid) (g.radix^m) (g.backing m) := by
  have eq : g.radix^(m+g.shift)=g.radix^b*g.radix^a := by rw [← pow_add,← cost,Nat.add_comm b]
  have ask : Delay (.arm long) b := ⟨high,mark⟩
  have ready := Can.delay b (by simp) ask eq tail
  have drop : g.radix^(m+g.shift)/g.radix=g.radix^(m+g.shift-1) := by
    have pos := g.delay_pos m
    rw [← g.restored (by omega : 0<m+g.shift),Int.mul_ediv_cancel_left _ g.radix_ne]
  rw [drop,cost] at ready
  have small : phase long≤3 := by cases long <;> decide
  exact Can.opening ok ⟨rfl,.inr (.inr ⟨long,by omega,rfl⟩)⟩ ready

private theorem trade (ok : g.Admit paid m) (large : 2*g.charge<p)
    (drop : Drop (m+g.shift) (p+g.charge)) (win : g.Can z (front true) (g.radix^p) (g.backing p)) :
    g.Can z (front paid) (g.radix^m) (g.backing m) := by
  have start := Route.payGate win
  have := g.fee_high
  cases drop with
  | trade r bill mark =>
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

theorem transmit (pos : 0<z) (legal : Legal z) (path : Reaches g.Jump z m)
    (ok : g.Admit paid m) : g.Can z (front paid) (g.radix^m) (g.backing m) := by
  have lift : 0<m ∧ Legal m ∧ ∀ t, g.Admit t m → g.Can z (front t) (g.radix^m) (g.backing m) := by
    clear ok
    induction path with
    | refl =>
      exact ⟨pos,legal,fun _ a => Can.opening a ⟨rfl,.inl rfl⟩ (Can.done g z)⟩
    | tail _ step ih =>
      obtain ⟨valid,high,move⟩ := step
      refine ⟨high,valid,fun _ h => ?_⟩
      rcases move with rfl|⟨space,action⟩
      · refine Can.opening h ⟨rfl,.inr (.inl rfl)⟩ (Can.gate (by decide) (g.rise_fit _) ?_)
        rw [rise_den]
        exact ih.2.2 false ⟨ih.1,ih.2.1,by simp⟩
      · obtain ⟨rate,bill,mark⟩ := action
        exact trade h space (.trade rate bill mark) (ih.2.2 true ⟨ih.1,ih.2.1,fun _ => ⟨space,mark⟩⟩)
  exact lift.2.2 paid ok

/-- Initial vertex. -/
def startAt (g : Scale) := g.face (front false) reset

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
    exact Run.inverse (g := g) (n := n) (paid := false) ⟨reset,h⟩
  · exact fun path => transmit pos legal path (paid := false)
      ⟨stepSize_pos,.inl (dvd_refl _),by simp⟩ reset

theorem simulate (g : Scale) (n : Nat) :
    ProjectivelyReachable (g.motor.matrices.map IntMatrix2.cast) g.source (g.destination (g.input n)) ↔
      SourceMachine.U2Halts n :=
  (g.exact_run (stepSize_pos.trans (g.opened n).1) (g.opened n).2.1).trans (g.exact_input n)

end
end Planar.Shuttle.Scale
