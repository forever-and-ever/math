import Planar.LiftOff

/-!
# The payment timer

A pulse at distance u is repeated with denominator 1+Z^u. Reflect
with f still to go. A negative and a positive pulse, each immediately
followed by a reflection, erase the old denominator and load the new one.
-/

namespace Planar.Shuttle.Scale
open Mortality Compiler Tape Sieve Calendar
noncomputable section
variable {g : Scale} {z n k f u t : Nat} {long : Bool}

theorem timer (long : Bool) : Timer (fee long) := by
  cases long with
  | true => exact .inr rfl
  | false => exact .inl rfl

theorem addr_tag (g : Scale) (m : Nat) : g.addr m%41=12 := by unfold addr; omega

theorem Primed.strip (clock : Timer f) (high : 4*beat<f)
    (tag : t%41=12) (run : g.Primed z n (g.radix^f*1) (g.echo (t+f))) :
    ∃ l<n, g.Run z l front (g.radix^(t-1)*(-1)) (g.echo t) := by
  obtain ⟨_,_,_,r,_,l,first⟩ :=
    run.burst (echo_low (by omega : 0<t+f)) (Pulse.positive g)
  obtain ⟨rfl,rfl⟩ := first.once clock
  obtain ⟨rfl,rfl,line,_⟩ := first.single
  have head : g.Pulse (-1+g.radix^t*1) (-1) := by
    refine ⟨?_,by decide,by decide⟩
    simpa only [Int.cast_neg,Int.cast_one] using
      (Tone.from_tail (g := g) (d := -1) (by omega : 0<t)
        (cap_one.trans (by norm_num : (1:R)≤10000)))
  have den : g.Tone (g.echo (t+f)-g.radix^f*1) 1 := by
    rw [show g.echo (t+f)-g.radix^f*1=↑(1:Int)+g.radix^f*(-1+g.radix^t*1) by
      rw [echo,pow_add,Int.cast_one]; ring]
    exact Tone.from_tail (by omega) (head.light.trans (by norm_num))
  have amount : g.radix*r=g.radix^f*(-1+g.radix^t*1) := by
    rw [echo,pow_add] at line
    push_cast at line
    linear_combination -line
  obtain ⟨i,lt,next⟩ := first.tail.cut (by omega : 0<f) den head amount
  obtain ⟨_,_,_,s,_,_,second⟩ := next.burst den head
  obtain ⟨rfl,rfl⟩ := second.once clock
  obtain ⟨rfl,rfl,bill,_⟩ := second.single
  have plain : g.echo (t+f)-g.radix^f*1-g.radix^f*(-1+g.radix^t*1)=1 := by
    rw [echo,pow_add]; ring
  rw [plain] at bill second
  have pure : g.radix*s=g.radix^t*(-1) := by push_cast at bill; linear_combination -bill
  obtain ⟨_,low,tail⟩ := second.tail.cut (by omega : 0<t) g.first (Pulse.negative g) pure
  obtain ⟨_,less,out⟩ := tail.load tag
  exact ⟨_,less.trans (low.trans (second.less.trans (lt.trans first.less))),out⟩

theorem Primed.bill (far : 4*beat<t) (tag : t%41=12)
    (phase : k%41=fee long%41)
    (run : g.Primed z n (g.radix^k*1) (g.echo (t+k))) :
    k=fee long ∧ ∃ l<n, g.Run z l front (g.radix^(t-1)*(-1)) (g.echo t) := by
  obtain ⟨j,f,y,r,p,l,out⟩ := run.burst (echo_low (by omega : 0<t+k)) (Pulse.positive g)
  obtain ⟨eq,rfl⟩ := out.timer phase
  have quiet : g.Tail (f+beat+1) (g.echo (t+k)-1) 1 := by
    rw [echo,add_sub_cancel_left]
    have := out.distance
    exact Tail.power (by omega)
  obtain rfl := out.lone (.inl rfl) (.inr (.inr ⟨eq.symm ▸ timer long,rfl⟩)) quiet
  have same : k=f := out.single.1
  have high := out.high
  exact ⟨same.trans eq,run.strip ((same.trans eq).symm ▸ timer long) (by omega) tag⟩

theorem Run.pay (pos : 0<u) (phase : u%41=(12+fee long)%41)
    (run : g.Run z n (.read (.cycle .pay) 1) (g.radix^(u-1)) (g.echo u)) :
    g.floor<u ∧ ∃ t, u=t+fee long ∧ t%41=12 ∧
      ∃ l<n, g.Run z l front (g.radix^(t-1)*(-1)) (g.echo t) := by
  have den := echo_low (g := g) pos
  rcases run.scan pos den (Pulse.positive g) (g.echo_digit pos 1)
      (by rw [g.restored pos,mul_one]) with ⟨w,sig,_,lt,tail⟩|⟨_,_,ask,_⟩
  · have ok : g.floor<u ∧ w=.read .invoice 1 := by simpa [Signal,plain] using sig.2
    obtain ⟨high,rfl⟩ := ok
    rcases tail.scan pos den (Pulse.negative g) (g.echo_digit pos (-1))
        (by rw [← mul_assoc,g.restored pos]) with ⟨_,⟨_,_,rfl⟩,_,lt',next⟩|⟨_,_,ask,_⟩
    · rw [neg_neg,mul_one] at next
      rcases next.scan pos den (Pulse.positive g) (g.echo_digit pos 1)
          (by rw [g.restored pos,mul_one]) with ⟨_,bad,_⟩|⟨i,f,delay,dist,_,_,low,hit⟩
      · exact False.elim bad.2
      · rcases delay with ⟨bad,_⟩|⟨bad,_⟩|⟨bad,_⟩|⟨start,room,tint⟩
        · cases bad
        · cases bad
        · cases bad
        change (i-(beat+1))%41=12 at tint
        unfold span at dist
        have eq : u=i-(beat+1)+f := by omega
        have mark : f%41=fee long%41 := by omega
        rw [eq] at hit
        obtain ⟨paid,l,less,finish⟩ := hit.bill room tint mark
        exact ⟨high,_,by rw [← paid]; exact eq,tint,l,less.trans (low.trans (lt'.trans lt)),finish⟩
    · simp [Delay,Wait] at ask
  · rcases ask with ⟨bad,_⟩|⟨bad,_⟩|⟨bad,_⟩|⟨_,_,bad⟩
    · contradiction
    · contradiction
    · contradiction
    · have eq : (none : Option Int)=some _ := bad
      cases eq

end
end Planar.Shuttle.Scale
