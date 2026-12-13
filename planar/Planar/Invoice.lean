import Planar.Timer

/-!
# Converting a measured division into a numerical move

The offset 504 is 12 modulo 41. In thirds it contributes 168 positions
per unit, in quarters 126. The fee absorbs exactly this difference.
-/

namespace Planar.Shuttle.Scale
open Mortality Compiler Tape Sieve
noncomputable section
variable {g : Scale} {z n m a b t p : Nat} {long : Bool}

/-- Numerator of the requested division. -/
def rate (long : Bool) := if long then 3 else 2

/-- Sign of the pulse at the initial reflection. -/
def sign (long : Bool) : Int := if long then -1 else 1

theorem sign_pulse (g : Scale) (long : Bool) : g.Pulse (sign long) (sign long) := by
  cases long
  · exact .positive g
  · exact .negative g

/-- A pair of lengths and the measurements made during the division. -/
structure Trade (g : Scale) (m p : Nat) (long : Bool) (a b : Nat) : Prop where
  enter : g.addr m=a+b
  unit : a=b*rate long
  mark : (b:Int)%82=phase long
  paid : a=g.addr p+fee long
  high : g.floor<a

private theorem two_color {b v : Nat} (mark : (b:Int)%82=4) (eq : b*2=41*v+336) :
    v%4=0 := by
  have count : v+8=4*(b/82) := by omega
  rw [show v=4*(b/82)-8 by omega,show 4*(b/82)-8=4*(b/82-2) by omega]
  simp

private theorem three_color {b v : Nat} (mark : (b:Int)%82=44) (eq : b*3=41*v+378) :
    v%6=0 := by
  have count : v+6=6*(b/82) := by omega
  rw [show v=6*(b/82)-6 by omega,show 6*(b/82)-6=6*(b/82-1) by omega]
  simp

theorem Trade.action (tally : g.Trade m p long a b) :
    2*g.charge<p ∧ Drop (m+g.shift) (p+g.charge) := by
  have diff : g.charge=g.shift+boost+stagger := by
    have := g.enough
    unfold charge shift; omega
  cases long <;> obtain ⟨enter,unit,mark,paid,high⟩ := tally <;>
    unfold addr at enter paid <;> unfold floor at high
  · change a=b*2 at unit
    change (b:Int)%82=4 at mark
    have fees : fee false+168=41*(boost+stagger) := by decide
    have endAt : a=41*(p+g.charge)+336 := by omega
    clear diff paid fees
    have color := two_color mark (unit.symm.trans endAt)
    exact ⟨by omega,.trade .two (by change 3*(p+g.charge)=2*(m+g.shift); omega) color⟩
  · change a=b*3 at unit
    change (b:Int)%82=44 at mark
    have fees : fee true+126=41*(boost+stagger) := by decide
    have endAt : a=41*(p+g.charge)+378 := by omega
    clear diff paid fees
    have color := three_color mark (unit.symm.trans endAt)
    exact ⟨by omega,.trade .three (by change 4*(p+g.charge)=3*(m+g.shift); omega) color⟩

theorem trade_of_drop (space : 2*g.charge<p) (hit : Drop (m+g.shift) (p+g.charge)) :
    ∃ long b, 4*beat<b ∧ g.Trade m p long (b*rate long) b := by
  have diff : g.charge=g.shift+boost+stagger := by
    have := g.enough
    unfold charge shift; omega
  have tall := g.tall
  have even : 2 ∣ g.charge := by
    have bias : 2 ∣ g.bias := (by decide : 2 ∣ 6*stepSize).trans g.offset
    exact dvd_add bias (by decide : 2 ∣ boost)
  cases hit with
  | trade r bill mark =>
    let t := m+g.shift-(p+g.charge)
    cases r with
    | two =>
      change 3*(p+g.charge)=2*(m+g.shift) at bill
      change (p+g.charge)%4=0 at mark
      have fees : fee false+168=41*(boost+stagger) := by decide
      refine ⟨false,41*t+168,?_,?_,rfl,?_,?_,?_⟩ <;>
        simp only [t,beat,addr,rate,phase,floor,Bool.false_eq_true,if_false] <;> omega
    | three =>
      change 4*(p+g.charge)=3*(m+g.shift) at bill
      change (p+g.charge)%6=0 at mark
      have fees : fee true+126=41*(boost+stagger) := by decide
      refine ⟨true,41*t+126,?_,?_,rfl,?_,?_,?_⟩ <;>
        simp only [t,beat,addr,rate,phase,floor,if_true] <;> omega

theorem Trade.phase_in (tally : g.Trade m p long a b) : g.addr m%82=12 := by
  obtain ⟨enter,unit,mark,_⟩ := tally
  cases long <;> simp only [rate,phase,Bool.false_eq_true,if_false,if_true] at unit mark <;> omega

theorem settle (high : g.floor<a) (paid : a=t+fee long) (tag : t%41=12) :
    ∃ p, t=g.addr p := by
  have bound := (fee_bounds long).2
  have wide := g.wide
  refine ⟨(t-504)/41-g.shift,?_⟩
  unfold addr floor shift charge at *
  omega

end
end Planar.Shuttle.Scale
