import Planar.Timer

/-! # Recovering the required trim despite the reset at a split -/

namespace Planar.Shuttle.Scale
open Mortality Compiler Tape Sieve
noncomputable section
variable {g : Scale} {z n t f y : Nat} {paid : Bool}

private theorem aim_delay (paid : Bool) {t : Nat} (pos : 4<t) :
    Delay (aim paid (t+trim paid)) t := by
  refine ⟨pos,?_⟩
  change t%49=(t+trim paid+49-trim paid%49)%49
  omega

private theorem lock (ask : Delay (aim paid (t+f)) t) : f%49=trim paid%49 := by
  have h : t%49=(t+f+49-trim paid%49)%49 := ask.2
  omega

private theorem pick (test : Timer f) (key : f%49=trim paid%49) : f=trim paid := by
  rcases test with rfl|rfl <;> cases paid <;> first | rfl | exact False.elim ((by decide : ¬_) key)

theorem Run.aimed (pos : 0<y)
    (run : g.Run z n (.read (aim paid y) 1) (g.radix^(y-1)*(-1)) (g.echo y)) :
    ∃ t, y=t+trim paid ∧ ∃ l<n, g.Run z l (.gate .load) (g.radix^(t-1)) 1 := by
  have den := g.echo_low pos
  obtain ⟨_,eq⟩ := (Pulse.negative g).tone.relative den
  rcases run.seek (by simp [aim]) den (Pulse.negative g) eq with
    ⟨_,signal,_⟩|⟨t,f,ask,dist,i,lt,tail⟩
  · exact False.elim signal
  have h : y=t+(f+1) := by omega
  rw [h] at ask tail
  have key := lock ask
  have phase := timer_phase paid
  have same : (f+1)%7=4 := by omega
  obtain ⟨clock,l,less,out⟩ := tail.stripEcho (by have := ask.1; omega) (by omega) same
  exact ⟨t,by rw [h,pick clock key],l,less.trans lt,out⟩

theorem Can.aimed (paid : Bool) (pos : 4<t) (eq : y=t+trim paid)
    (win : g.Can z (.gate .load) (g.radix^(t-1)) 1) :
    g.Can z (.read (aim paid y) 1) (g.radix^(y-1)*(-1)) (g.echo y) := by
  subst y
  have more := trim_pos paid
  have tail := win.stripEcho (by omega : 0<t) (timer paid)
  have algebra : g.radix^(t+trim paid-1)*(-1) =
      g.radix^(t-1)*(0*g.echo (t+trim paid)+g.radix*(g.radix^(trim paid-1)*(-1))) := by
    rw [zero_mul,zero_add,← mul_assoc g.radix,g.restored (by omega),← mul_assoc,← pow_add,
      show t-1+trim paid=t+trim paid-1 by omega]
  rw [algebra]
  refine wait (by simp [aim]) _ ?_
  rw [Nat.add_sub_of_le (by omega : 1≤t)]
  exact step (.inl ⟨rfl,.inr (.inl ⟨aim_delay paid pos,rfl⟩)⟩) (by omega) rfl tail

theorem letter (g : Scale) (pos : 0<y) :
    1=1*g.echo y+g.radix*(g.radix^(y-1)*(-1)) := by
  rw [← mul_assoc g.radix,g.restored pos,echo]
  ring

theorem Run.issue (pos : 0<y)
    (run : g.Run z n (.read (.issue paid) 1) (g.radix^(y-1)) (g.echo y)) :
    g.Charge paid y ∧ ∃ t, y=t+trim paid ∧ ∃ l<n, g.Run z l (.gate .load) (g.radix^(t-1)) 1 := by
  have hit : g.Run z n (.read (.issue paid) 1) (g.radix^(y-1)*1) (g.echo y) := by rwa [mul_one]
  rcases hit.seek (by simp) (g.echo_low pos) (Pulse.positive g) (g.letter pos) with
    ⟨_,⟨_,ok,rfl⟩,i,lt,tail⟩|⟨_,_,ask,_⟩
  · rw [Nat.add_sub_of_le pos] at tail ok
    obtain ⟨t,eq,l,less,out⟩ := tail.aimed pos
    exact ⟨ok,t,eq,l,less.trans lt,out⟩
  · simp [Delay] at ask

theorem Can.issue (ok : g.Charge paid y) (eq : y=t+trim paid)
    (win : g.Can z (.gate .load) (g.radix^(t-1)) 1) :
    g.Can z (.read (.issue paid) 1) (g.radix^(y-1)) (g.echo y) := by
  have high := ok.1
  have pos : 0<y := by omega
  have edge : g.Signal (.issue paid) (1+(y-1)) 1 (.read (aim paid y) 1) := by
    rw [Nat.add_sub_of_le pos]
    exact ⟨rfl,ok,rfl⟩
  simpa only [mul_one] using seek (by simp) edge (.inl rfl) (g.letter pos)
    (win.aimed paid (by omega) eq)

end
end Planar.Shuttle.Scale
