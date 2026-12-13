import Planar.Noise

/-! # A single reflection loads, two translate -/

namespace Planar.Shuttle.Scale
open Mortality Compiler Tape Sieve
noncomputable section
variable {g : Scale} {z n k f j l : Nat} {y r : R} {p : Place}

theorem ExitAt.home (out : g.ExitAt z n k (-1) (-1) (g.echo (k-beat)) j f y r p l)
    (room : 4*beat<k-beat) (tag : (k-beat)%41=12) : j=1 := by
  have phase : f%41=12 := by
    have same := timing out
    have off := Nat.sub_add_cancel (show beat≤k by omega)
    have mod : k%41=(k-beat)%41 := by
      conv => lhs; rw [← off,Nat.add_mod,show beat%41=0 by decide]
      simp
    omega
  have low := beat_pos
  have pulse := out.pulse
  have sum := out.sum
  have dist := out.distance
  have alternate : j=0 ∨ j=1 ∨ j=2 ∨ 3≤j := by omega
  rcases alternate with rfl|hit|rfl|more
  · obtain ⟨_,eq,line,_⟩ := out.single
    apply False.elim
    apply out.noise (.inr rfl) (.of_home phase out.rule _) room (by omega : 0<beat)
      (by omega) (Speck.negative g)
    rw [eq,echo] at line
    push_cast at line
    have same : g.radix^(k-beat)*g.radix^beat=g.radix^k := by
      rw [← pow_add,Nat.sub_add_cancel (by omega)]
    linear_combination -line+same
  · exact hit
  · apply False.elim
    apply out.noise (.inr rfl) (.of_home phase out.rule _) out.high
      (by omega : 0<2*beat) (by omega) (Speck.negative g)
    rw [show k-beat=f+beat by omega,show k+beat=f+3*beat by omega,
      show flip 2= -1 by rfl,echo,echo,pow_add,pow_add,pow_mul] at sum
    rw [show flip 2= -1 by rfl] at pulse
    push_cast at pulse sum
    apply mul_left_cancel₀ g.echo_ne
    rw [echo,pow_mul]
    linear_combination -(1+g.radix^beat)*pulse-sum
  · have quiet : g.Tail (f+beat+1) (g.echo (k-beat)-1) 1 := by
      rw [echo,add_sub_cancel_left]
      have := Nat.mul_le_mul_right beat more
      exact Tail.power (by omega)
    have := out.lone (.inr rfl) (.of_home phase out.rule _) quiet
    omega

/-- A constant sign and a distant echo give the next constant sign. -/
theorem echo_digit (g : Scale) (pos : 0<k) (d : R) :
    d=d*g.echo k+g.radix*(g.radix^(k-1)*(-d)) := by
  rw [← mul_assoc g.radix,g.restored pos,echo]; ring

theorem Primed.load (tag : k%41=12)
    (run : g.Primed z n (g.radix^k*(-1)) 1) :
    ∃ l<n, g.Run z l front (g.radix^(k-1)*(-1)) (g.echo k) := by
  obtain ⟨j,f,y,r,p,l,out⟩ := run.burst g.first (Pulse.negative g)
  have phase : f%41=12 := by have := timing out; omega
  have none := out.lone (.inr rfl) (.of_home phase out.rule _) ⟨0,by simp,by norm_num⟩
  subst j
  obtain ⟨rfl,rfl,eq,rule⟩ := out.single
  rcases rule.home tag with ⟨_,rfl⟩|⟨bad,_⟩
  · have den : 1-g.radix^k*(-1)=g.echo k := by rw [echo]; ring
    rw [den] at eq
    refine ⟨l,out.less,?_⟩
    have same : r=g.radix^(k-1)*(-1) := by
      apply mul_left_cancel₀ g.radix_ne
      have digit := g.echo_digit (by have := out.high; omega : 0<k) 1
      push_cast at eq
      linear_combination digit-eq
    rw [← den,← same]
    exact out.tail
  · contradiction

theorem Run.rise (room : 4*beat<k) (tag : k%41=12)
    (run : g.Run z n (.read .rise 1) (g.radix^(k-1)*(-1)) (g.echo k)) :
    ∃ l<n, g.Run z l front (g.radix^(k+beat-1)*(-1)) (g.echo (k+beat)) := by
  have pos : 0<k := by omega
  rcases run.scan pos (echo_low pos) (Pulse.negative g) (g.echo_digit pos (-1))
    (by rw [← mul_assoc,g.restored pos]) with ⟨_,sig,_⟩|⟨i,m,ask,eq,_,j,lt,hit⟩
  · exact False.elim sig.2
  have time : i=1 := by simpa [Delay,Wait] using ask
  unfold span at eq
  obtain rfl : m=k+beat := by omega
  obtain ⟨c,f,y,r,p,l,out⟩ := hit.burst (echo_low pos) (Pulse.negative g)
  have chosen : c=1 := by
    have e : g.ExitAt z j (k+beat) (-1) (-1) (g.echo (k+beat-beat)) c f y r p l := by
      rwa [Nat.add_sub_cancel]
    exact e.home (by simpa using room) (by simpa using tag)
  subst c
  have dist := out.distance
  have len : f=k := by omega
  subst f
  have sig := out.rule.home tag
  rw [show flip 1=1 by rfl,one_mul] at sig
  have atHome : p=.read .home 1 := by simpa using sig
  subst p
  have same : y=g.echo (k+beat) := by
    apply mul_left_cancel₀ g.echo_ne
    rw [out.sum,show flip 1=1 by rfl,echo,echo,echo,pow_add,pow_add]; push_cast; ring
  subst y
  have line : g.radix*r=g.radix^(k+beat)*1 := by
    have := out.pulse
    rw [show flip 1=1 by rfl,echo] at this
    push_cast at this
    linear_combination -this
  have later : 0<k+beat := by omega
  rcases out.tail.scan later (echo_low later) (Pulse.positive g) (g.echo_digit later 1) line with
    ⟨_,⟨_,_,rfl⟩,s,less,next⟩|⟨_,_,delay,_⟩
  · exact ⟨s,less.trans (out.less.trans lt),next⟩
  · simp [Delay,Wait] at delay

end
end Planar.Shuttle.Scale
