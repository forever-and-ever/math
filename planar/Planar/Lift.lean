import Planar.Trades

/-! # Realizing every numerical walk and closing the simulation -/

namespace Planar.Shuttle.Scale
open Mortality Compiler Tape OneCounter Prism Sieve Calendar
noncomputable section
variable {g : Scale} {z m p : Nat} {long : Bool}

theorem Path.open (legal : Legal m) (pos : 0<m)
    (tail : g.Path z .plus (g.radix^g.addr m) (g.echo (g.addr m))) : g.Ready z m :=
  read (g.addr m) ⟨g.deep m,rfl,⟨m,rfl,pos,legal⟩,rfl⟩ (.inr rfl) (by rw [echo]; ring) tail

theorem Path.minus (tail : g.Path z .minus (-(g.radix^g.addr m)) (g.echo (g.addr m))) :
    g.Path z .plus (g.radix^g.addr m) (g.echo (g.addr m)) :=
  read (g.addr m) ⟨g.deep m,rfl,.inr (.inl rfl)⟩ (.inl rfl) (by rw [echo]; ring) tail

theorem Path.arm (test : g.addr m%82=12)
    (tail : g.Path z (.arm long) (g.radix^g.addr m*sign long) (g.echo (g.addr m))) :
    g.Path z .plus (g.radix^g.addr m) (g.echo (g.addr m)) := by
  cases long with
  | false =>
    apply Path.minus
    exact read (g.addr m) ⟨g.deep m,rfl,.inr ⟨test,rfl⟩⟩ (.inr rfl)
      (by rw [echo,show sign false=1 by rfl]; ring) tail
  | true =>
    exact read (g.addr m) ⟨g.deep m,rfl,.inr (.inr ⟨test,rfl⟩)⟩ (.inl rfl)
      (by rw [echo,show sign true= -1 by rfl]; ring) tail

theorem Path.contract (space : 2*g.charge<p) (drop : Drop (m+g.shift) (p+g.charge))
    (win : g.Ready z p) : g.Path z .plus (g.radix^g.addr m) (g.echo (g.addr m)) := by
  obtain ⟨long,b,high,tally⟩ := trade_of_drop space drop
  have endAt := Path.pay tally.paid tally.high win
  refine arm (long := long) tally.phase_in (delayed b ⟨high,tally.mark⟩
    (u := g.radix^(b*rate long)*sign long) ?_ ?_)
  · rw [tally.enter,pow_add]; ring
  · rw [tally.enter]
    cases long
    · exact AfterReflection.two high tally.mark endAt
    · exact AfterReflection.three high tally.mark endAt

theorem transmit (pos : 0<z) (legal : Legal z) (path : Reaches g.Jump z m) : g.Ready z m := by
  induction path with
  | refl =>
    refine Path.open legal pos (Path.minus ?_)
    exact Path.pulse (g.addr z) ⟨g.deep z,rfl,.inl rfl⟩ (.inr rfl)
      (by rw [g.restored (g.addr_pos z),echo]; ring) (Can.done g z)
  | tail _ step ih =>
    obtain ⟨valid,high,move⟩ := step
    apply Path.open valid high
    rcases move with rfl|⟨space,action⟩
    · rename_i current _
      unfold Ready at ih
      rw [show g.addr (current+stepSize)=g.addr current+beat by unfold addr beat; omega] at ih
      have next := Can.translate (g.deep current) (g.addr_tag current) ih
      exact Path.pulse (g.addr current) ⟨g.deep current,rfl,.inl rfl⟩ (.inl rfl)
        (by rw [← mul_assoc g.radix,g.restored (g.addr_pos current),echo]; ring) next
    · exact Path.contract space action ih

/-- Initial vertex. -/
def startAt (g : Scale) := g.face front reset

/-- Origin of all queries. -/
def source (g : Scale) := ray (g.engine.point g.startAt
  (ratio (g.radix^(g.addr stepSize-1)*(-1)) (echo_low (g := g) (g.addr_pos stepSize)).one))

/-- Input-dependent destination, after checking the input length. -/
def destination (g : Scale) (z : Nat) := ray (g.engine.point (.inl .stop) (g.target z).x)

theorem exact_run (g : Scale) (pos : 0<z) (legal : Legal z) :
    ProjectivelyReachable (g.motor.matrices.map IntMatrix2.cast) g.source (g.destination z) ↔
      Reaches g.Jump z stepSize := by
  refine (g.motor.unrestricted (z := g.target z) (g.engine.point g.startAt
    (ratio (g.radix^(g.addr stepSize-1)*(-1)) (echo_low (g := g) (g.addr_pos stepSize)).one))).trans ?_
  constructor
  · rintro ⟨n,h⟩
    exact inverse (g := g) (n := n) ⟨reset,(echo_low (g := g) (g.addr_pos stepSize)).one,h⟩
  · intro path
    obtain ⟨r,eq,win⟩ := transmit pos legal path
    have same : r=g.radix^(g.addr stepSize-1)*(-1) :=
      g.unshift (g.addr_pos _) (by rw [← eq,mul_neg_one])
    rw [same] at win
    exact win reset (echo_low (g := g) (g.addr_pos stepSize)).one

theorem simulate (g : Scale) (n : Nat) :
    ProjectivelyReachable (g.motor.matrices.map IntMatrix2.cast) g.source (g.destination (g.input n)) ↔
      SourceMachine.U2Halts n :=
  (g.exact_run (stepSize_pos.trans (g.opened n).1) (g.opened n).2.1).trans (g.exact_input n)

end
end Planar.Shuttle.Scale
