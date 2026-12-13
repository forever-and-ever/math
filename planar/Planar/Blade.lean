import Planar.Output

/-! # Reading a pulse at a reserved distance after a split -/

namespace Planar.Shuttle.Scale
open Mortality Compiler Tape Sieve Calendar
noncomputable section

variable {g : Scale} {z n f : Nat} {b v d r : Int} {p : Place}

theorem Run.blade (pos : 0<f) (den : g.Tone b 1) (pulse : g.Pulse v d)
    (eq : v=d*(b-g.radix^f*v)+g.radix*r)
    (run : g.Run z n (.read .cut 1) (g.radix^(f-1)*v) b) :
    ∃ p, g.Signal (.cycle .split) f d p ∧ ∃ l<n, g.Run z l p r (b-g.radix^f*v) := by
  obtain ⟨k,len,i,lt,tail⟩ := run.split den pulse
  rw [Nat.sub_add_cancel pos] at tail
  rcases tail.seek (by decide) (den.minus v pos) pulse eq with ⟨p,event,l,less,out⟩|⟨_,_,ask,_⟩
  · rw [show 3+k=f by omega] at event
    exact ⟨p,event,l,less.trans lt,out⟩
  · simp [Delay,Band.wait] at ask

theorem Can.blade (high : 4<f) (sign : d=1 ∨ d= -1)
    (edge : g.Signal (.cycle .split) f d p) (eq : v=d*(b-g.radix^f*v)+g.radix*r)
    (win : g.Can z p r (b-g.radix^f*v)) : g.Can z (.read .cut 1) (g.radix^(f-1)*v) b := by
  refine split (by omega) ?_
  rw [Nat.sub_add_cancel (by omega : 1≤f)]
  exact seek (by decide) (by rw [show 3+(f-1-2)=f by omega]; exact edge) sign eq win

theorem Timer.mark (t : Timer f) : f%7=4 := by
  rcases t with h|h <;> rw [h,timer_phase]

theorem timer (paid : Bool) : Timer (trim paid) := by
  cases paid with
  | false => exact .inl rfl
  | true => exact .inr rfl

theorem minus_rule (mark : f%7=4) (sig : g.Signal (.cycle .split) f (-1) p) :
    Timer f ∧ p=.read .cut 1 := by
  obtain ⟨_,⟨j,rule,_⟩|⟨_,clock,op⟩⟩ := sig
  · rw [show (f:Int)%7=4 by omega] at rule
    contradiction
  · exact ⟨clock,by simpa using op⟩

theorem plus_rule (mark : f%7=4) (sig : g.Signal (.cycle .split) f 1 p) :
    p=.gate .load := by
  obtain ⟨_,⟨j,rule,_⟩|⟨_,_,op⟩⟩ := sig
  · rw [show (f:Int)%7=4 by omega] at rule
    contradiction
  · simpa using op

end
end Planar.Shuttle.Scale
