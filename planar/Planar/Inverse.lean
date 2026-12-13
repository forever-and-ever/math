import Planar.Opening

/-! # From an arbitrary successful word back to a numerical walk -/

namespace Planar.Shuttle.Scale
open Mortality OneCounter Compiler Tape Sieve
noncomputable section
variable {g : Scale} {z n m : Nat} {long : Bool}

theorem Run.contract (valid : Legal m) (pos : 0<m) (test : g.addr m%82=12)
    (run : g.Run z n (.read (.arm long) 1)
      (g.radix^(g.addr m-1)*sign long) (g.echo (g.addr m))) :
    ∃ p, g.Jump p m ∧ ∃ l<n, g.RegisterRun z l p := by
  have high := g.addr_pos m
  have pulse := g.sign_pulse long
  rcases run.scan high (echo_low high) pulse (g.echo_digit high (sign long))
      (by rw [← mul_assoc,g.restored high]) with
    ⟨_,bad,_⟩|⟨i,a,delay,dist,_,l,less,hit⟩
  · exact False.elim bad.2
  rcases delay with ⟨bad,_⟩|⟨bad,_⟩|⟨bad,_⟩|⟨start,room,tint⟩
  · cases bad
  · cases bad
  · cases bad
  let b := i-(beat+1)
  change (b:Int)%82=phase long at tint
  change 4*beat<b at room
  have size := hit.space (echo_low high) pulse
  have total : g.addr m=a+b := by unfold span at dist; unfold b; omega
  have kind : (a%82=8 ∧ b%82=4 ∧ sign long=1) ∨
      (a%82=50 ∧ b%82=44 ∧ sign long= -1) := by
    have clock : a+b ≡ 12 [MOD 82] := by rw [← total]; exact test
    cases long with
    | false =>
      change (b:Int)%82=4 at tint
      have hb : b%82=4 := by omega
      exact .inl ⟨Nat.ModEq.add_right_cancel (show b ≡ 4 [MOD 82] from hb)
        (show a+b ≡ 8+4 [MOD 82] from clock),hb,rfl⟩
    | true =>
      change (b:Int)%82=44 at tint
      have hb : b%82=44 := by omega
      exact .inr ⟨Nat.ModEq.add_right_cancel (show b ≡ 44 [MOD 82] from hb)
        (show a+b ≡ 50+44 [MOD 82] from clock),hb,rfl⟩
  rw [total] at hit
  obtain ⟨rates,leave⟩ := hit.divide _ size room kind
  have amount : a=b*rate long := by
    cases long <;> simp only [rate,sign,Bool.false_eq_true,if_true,if_false] at kind ⊢ <;> omega
  have phaseFee : a%41=(12+fee long)%41 := by
    cases long <;> simp only [sign,Bool.false_eq_true,if_true,if_false] at kind <;>
      rw [Nat.add_mod,timer_phase] <;> simp only [Bool.false_eq_true,if_true,if_false] <;> omega
  obtain ⟨space,t,paid,tag,j,low,out⟩ := leave.pay (by omega) phaseFee
  obtain ⟨p,rfl⟩ := settle space paid tag
  have tally : g.Trade m p long a b := ⟨total,amount,tint,paid,space⟩
  exact ⟨p,⟨valid,pos,.inr tally.action⟩,j,low.trans less,out⟩

theorem inverse (run : g.RegisterRun z n m) : Reaches g.Jump z m := by
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    obtain ⟨valid,pos,done|⟨l,lt,next⟩|⟨test,_,l,lt,tail⟩⟩ := run.open
    · rw [done]; exact .refl _
    · exact .tail (ih l lt next) ⟨valid,pos,.inl rfl⟩
    · obtain ⟨_,step,j,low,next⟩ := tail.contract valid pos test
      exact .tail (ih j (low.trans lt) next) step

end
end Planar.Shuttle.Scale
