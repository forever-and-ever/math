import Planar.Reader

/-! # Decoding the paid exit -/

namespace Planar.Shuttle.Scale
open Mortality Compiler Tape Sieve Calendar
noncomputable section
variable {g : Scale} {z n m a b y : Nat}

/-- The remainder before a length operation. -/
def echo (g : Scale) (y : Nat) := 1+g.radix^y

theorem echo_low (g : Scale) (pos : 0<y) : g.Tone (g.echo y) 1 := by
  simpa only [echo,mul_one] using g.first.plus 1 pos

theorem restored (g : Scale) (pos : 0<y) : g.radix*g.radix^(y-1)=g.radix^y := by
  rw [← pow_succ',Nat.sub_add_cancel pos]

theorem Run.outcomes (pa : 4<a) (ha : a%7=2) (pb : 4<b) (hb : b%7=1 ∨ b%7=3)
    (hit : g.Run z n (.read .cut 1) (g.radix^(a-1)) (g.echo (a+b))) :
    ∃ y, 0<y ∧ Drop (a+b) y ∧ g.Run z n (.gate .pay) (g.radix^(y-1)) (g.echo y) := by
  have start : g.active z n .split ((g.radix:Rat)^(a:Int))
      (1+(-(g.radix:Rat)^(a:Int)+(g.radix:Rat)^((a:Int)+b))) := by
    refine ⟨_,_,?_,?_,g.echo_low (by omega : 0<a+b),hit⟩
    · rw [g.restored (by omega),zpow_natCast,Int.cast_pow]
    · rw [if_pos (by decide : Band.split.shear=true)]
      rw [g.restored (by omega),echo,← Int.natCast_add,zpow_natCast,zpow_natCast]
      push_cast; ring
  have nz : (g.radix:Rat)≠0 := by exact_mod_cast g.radix_ne
  obtain ⟨k,pos,shape,r,u,x,line,_,out⟩ :=
    classify nz (g.reader z n) (by omega) (by omega) (by omega) (by omega) start
  obtain ⟨l,rfl⟩ := Int.eq_ofNat_of_zero_le pos.le
  have high : 0<l := by omega
  rw [zpow_natCast] at x
  have eq : g.radix^l=g.radix*r := by exact_mod_cast x
  have power : r=g.radix^(l-1) := mul_left_cancel₀ g.radix_ne (eq.symm.trans (g.restored high).symm)
  rw [if_pos (by decide : Band.pay.shear=true)] at line
  have sum : (1:Int)=u-g.radix*r := by exact_mod_cast line
  have den : u=g.echo l := by rw [echo,eq]; omega
  rw [power,den] at out
  exact ⟨l,high,by simpa only [← Int.natCast_add,Int.toNat_natCast] using shape,out⟩

/-- The initial place with length m, after payment or on the ordinary track. -/
def front (paid : Bool) := Place.read (.entry paid) 0

theorem Run.paid (pos : 0<y)
    (run : g.Run z n (.gate .pay) (g.radix^(y-1)) (g.echo y)) :
    ∃ p, y=p+g.charge ∧ g.Admit true p ∧
      ∃ l<n, g.Run z l (front true) (g.radix^p) (g.backing p) := by
  have den := g.echo_low pos
  have hit : g.Run z n (.gate .pay) (g.radix^(y-1)*1) (g.echo y) := by rwa [mul_one]
  have room := hit.room den.one (by decide) ((Pulse.positive g).clear den _) (by decide)
  obtain ⟨l,lt,next⟩ := hit.change den.one (by decide) (by decide) room
  let p := y-1-g.skip .pay
  have high := g.fee_high
  have eq : y=p+g.charge := by unfold p; rw [skip] at room ⊢; omega
  rw [mul_one,mul_one,Nat.sub_add_cancel pos,echo,add_sub_cancel_right,
    mul_comm (g.radix^g.shift),← pow_add] at next
  have test : g.Admit true p := Run.entry (g.constant p) (Pulse.positive g)
    (by rw [mul_one]; exact next : g.Run z l (front true) (g.radix^p*1) (g.backing p))
  exact ⟨p,eq,test,l,lt,next⟩

end
end Planar.Shuttle.Scale
