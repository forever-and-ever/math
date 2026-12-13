import Planar.Needle

/-! # One exit at two different prices -/

namespace Planar.Shuttle.Scale
open Mortality Compiler Tape Sieve
noncomputable section
variable {g : Scale} {z n m y p : Nat} {paid : Bool}

/-- The total cost for a given choice of trim. -/
def price (g : Scale) (paid : Bool) := g.skip .load+1+trim paid

theorem fee (g : Scale) : g.price true=g.charge := by
  have := g.delay_high
  have t : trim true=11+stepSize+boost+stagger := rfl
  rw [price,t,skip]
  unfold shift at this ⊢
  unfold charge
  omega

theorem free (g : Scale) : g.price false+stepSize=g.shift := by
  have := g.delay_high
  rw [price,skip,show trim false=11 by rfl]
  omega

theorem after_load (g : Scale) (m : Nat) :
    1+g.radix*g.weight .load*g.radix^m=g.backing m := by
  have low := g.delay_high
  rw [weight,if_neg (by decide : Gate.load≠.split),g.restored (by omega),mul_comm
    (g.radix^g.shift),← pow_add]
  rfl

theorem Run.reload (pos : 0<y)
    (run : g.Run z n (.read (.issue paid) 1) (g.radix^(y-1)) (g.echo y)) :
    g.Charge paid y ∧ ∃ p, y=p+g.price paid ∧ ∃ l<n, g.Run z l front (g.radix^p) (g.backing p) := by
  obtain ⟨ok,t,count,k,lt,tail⟩ := run.issue pos
  have high := ok.1
  have hit : g.Run z k (.gate .load) (g.radix^(t-1)*1) 1 := by rwa [mul_one]
  have room := hit.room (by decide) (by decide) ((Pulse.positive g).clear g.first _) (by decide)
  let p := t-1-g.skip .load
  have eq : g.radix^(t-1)=g.radix^(g.skip .load)*g.radix^p := by rw [← pow_add,Nat.add_sub_of_le room]
  obtain ⟨l,less,out⟩ := tail.openGate (by decide) (by decide) eq
  rw [after_load] at out
  exact ⟨ok,p,by unfold price p; omega,l,less.trans lt,out⟩

theorem Can.reload (test : g.Charge paid y) (eq : y=p+g.price paid)
    (win : g.Can z front (g.radix^p) (g.backing p)) :
    g.Can z (.read (.issue paid) 1) (g.radix^(y-1)) (g.echo y) := by
  refine issue (t := p+g.skip .load+1) test (by unfold price at eq; omega) ?_
  refine gate (r := g.radix^p) (by decide) ?_ ?_
  · rw [Nat.add_sub_cancel,← pow_add,Nat.add_comm]
  · rw [after_load]; exact win

theorem Run.rise (run : g.Run z n (.read (.issue false) 1) (g.radix^(m+g.shift-1)) (g.backing m)) :
    ∃ l<n, g.Run z l front (g.radix^(m+stepSize)) (g.backing (m+stepSize)) := by
  obtain ⟨_,p,eq,out⟩ := run.reload (by have := g.delay_high; omega)
  rwa [show p=m+stepSize by have := g.free; omega] at out

theorem Can.rise (win : g.Can z front (g.radix^(m+stepSize)) (g.backing (m+stepSize))) :
    g.Can z (.read (.issue false) 1) (g.radix^(m+g.shift-1)) (g.backing m) := by
  have space := g.delay_high
  exact reload (y := m+g.shift) ⟨by rw [show trim false=11 by rfl]; omega,by simp⟩
    (by have := g.free; omega) win

end
end Planar.Shuttle.Scale
