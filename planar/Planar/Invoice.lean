import Planar.Knife

/-!
# Payment and translation

A length operation has total cost c, including the pulse deletion.
It advances c−1 further positions, subtracts the undivided numerator
from the denominator and adds a delayed copy of the new numerator.
-/

namespace Planar.Shuttle.Scale
open Mortality Compiler Tape Sieve Calendar
noncomputable section
variable {g : Scale} {z n k : Nat} {j : Gate} {v b d : Int}

theorem adjust (g : Scale) (j : Gate) (ne : j≠.split) (b x : Int) :
    b+g.radix*g.weight j*x=b-g.radix^(g.skip j+1)*x+g.radix^g.shift*x := by
  have delay : g.radix*g.radix^(g.shift-1)=g.radix^g.shift := by
    rw [← pow_succ',Nat.sub_add_cancel (by have := g.delay_high; omega)]
  rw [weight,if_neg ne,mul_sub,delay,pow_succ']
  ring

theorem Run.change (unit : ¬P ∣ b) (op : j≠.stop) (ne : j≠.split)
    (room : g.skip j≤k) (run : g.Run z n (.gate j) (g.radix^k*v) b) :
    ∃ l<n, g.Run z l (land j) (g.radix^(k-g.skip j)*v)
      (b-g.radix^(k+1)*v+g.radix^g.shift*(g.radix^(k-g.skip j)*v)) := by
  let x := g.radix^(k-g.skip j)*v
  have eq : g.radix^k*v=g.radix^(g.skip j)*x := by
    unfold x
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le room]
  obtain ⟨l,lt,next⟩ := run.openGate unit op eq
  rw [adjust _ _ ne,pow_succ',mul_assoc,← eq,← mul_assoc,← pow_succ'] at next
  exact ⟨l,lt,next⟩

theorem Run.entry {paid : Bool} (den : g.Tone b 1) (pulse : g.Pulse v d)
    (run : g.Run z n (.read (.entry paid) 0) (g.radix^k*v) b) : g.Admit paid k := by
  obtain ⟨_,eq⟩ := pulse.tone.relative den
  rcases run.seek (by simp) den pulse eq with ⟨_,⟨_,test,_⟩,_⟩|⟨_,_,ask,_⟩
  · rwa [Nat.zero_add] at test
  · simp [Delay] at ask

theorem Run.receipt (den : g.Tone b 1) (pulse : g.Pulse v d)
    (run : g.Run z n (.gate .pay) (g.radix^k*v) b) : (k+1)%7=2 := by
  have room := run.room den.one (by decide) (pulse.clear den _) pulse.unit
  obtain ⟨l,_,next⟩ := run.change den.one (by decide) (by decide) room
  have good := (den.minus v (Nat.succ_pos k)).plus (g.radix^(k-g.skip .pay)*v)
    (k := g.shift) (by have := g.delay_high; omega)
  have test := ((next.entry good pulse).2.2 rfl).2
  have high := g.fee_high
  rw [skip] at test room
  omega

end
end Planar.Shuttle.Scale
