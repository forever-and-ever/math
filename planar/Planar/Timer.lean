import Planar.Blade

/-!
# Trimming a repeating stream to a single pulse

Write y=t+f. The negative numerator at distance f produces Z^f+Z^y
on the first pulse. Split immediately: subtracting just that sum
restores denominator one. The positive pulse at distance f now leaves
Z^t. Both signs use the same split and the same reserved distance.
-/

namespace Planar.Shuttle.Scale
open Mortality Compiler Tape Sieve Calendar
noncomputable section
variable {g : Scale} {z n t f : Nat}

private theorem first_cut (g : Scale) (t f : Nat) :
    g.echo (t+f)-g.radix^f*(-1)-g.radix^f*g.echo t=1 := by
  unfold echo; rw [pow_add]; ring

private theorem minus (g : Scale) (t : Nat) (pos : 0<f) :
    -1= -1*(g.echo (t+f)-g.radix^f*(-1))+g.radix*(g.radix^(f-1)*g.echo t) := by
  rw [← mul_assoc g.radix,g.restored pos]
  linear_combination g.first_cut t f

private theorem plus (g : Scale) (f : Nat) (pos : 0<t) :
    g.echo t=1*(g.echo (t+f)-g.radix^f*(-1)-g.radix^f*g.echo t)+g.radix*g.radix^(t-1) := by
  rw [first_cut,g.restored pos,echo,one_mul]

theorem Run.stripEcho (pos : 0<t) (room : 0<f) (mark : f%7=4)
    (run : g.Run z n (.read .cut 1) (g.radix^(f-1)*(-1)) (g.echo (t+f))) :
    Timer f ∧ ∃ l<n, g.Run z l (.gate .load) (g.radix^(t-1)) 1 := by
  have den := g.echo_low (by omega : 0<t+f)
  obtain ⟨_,read,i,lt,next⟩ := run.blade room den (Pulse.negative g) (g.minus t room)
  obtain ⟨clock,rfl⟩ := minus_rule mark read
  have pulse : g.Pulse (g.echo t) 1 := ⟨g.echo_low pos,by decide,by decide⟩
  obtain ⟨_,rule,l,less,out⟩ := next.blade room (den.minus _ room) pulse (g.plus f pos)
  rw [plus_rule mark rule,first_cut] at out
  exact ⟨clock,l,less.trans lt,out⟩

theorem Can.stripEcho (pos : 0<t) (clock : Timer f)
    (win : g.Can z (.gate .load) (g.radix^(t-1)) 1) :
    g.Can z (.read .cut 1) (g.radix^(f-1)*(-1)) (g.echo (t+f)) := by
  have high : 4<f := by rcases clock with h|h <;> rw [h] <;> exact trim_pos _
  have read : g.Signal (.cycle .split) f (-1) (.read .cut 1) :=
    ⟨fun _ => high,.inr ⟨rfl,clock,.inl ⟨rfl,rfl⟩⟩⟩
  have write : g.Signal (.cycle .split) f 1 (.gate .load) :=
    ⟨fun _ => high,.inr ⟨rfl,clock,.inr ⟨rfl,rfl⟩⟩⟩
  refine blade high (.inr rfl) read (g.minus t (by omega)) ?_
  refine blade high (.inl rfl) write (g.plus f pos) ?_
  rw [first_cut]
  exact win

end
end Planar.Shuttle.Scale
