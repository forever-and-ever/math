import Planar.Invoice

/-! # Checking the register and choosing a move -/

namespace Planar.Shuttle.Scale
open Mortality Compiler Tape Sieve
noncomputable section
variable {g : Scale} {z n m : Nat}

/-- Each reading of a register starts before a negative pulse. -/
def RegisterRun (g : Scale) (z n m : Nat) :=
  g.Run z n front (g.radix^(g.addr m-1)*(-1)) (g.echo (g.addr m))

theorem Run.stopped
    (run : g.Run z n (.gate .stop) (g.radix^(g.addr m-1)) (g.echo (g.addr m))) :
    m=z := by
  have pos := g.addr_pos m
  have later := g.addr_pos z
  have den := echo_low (g := g) pos
  have clear : g.Clear (g.radix^(g.addr m-1)) (g.echo (g.addr m)) := by
    simpa only [mul_one] using (Pulse.positive g).clear den.room (g.addr m-1)
  rcases run.atGate den.room clear with ⟨_,eq⟩|⟨bad,_⟩
  · have same : g.radix^(g.addr m-1)=g.radix^(g.addr z-1) := by
      unfold echo at eq
      rw [← g.restored pos,← g.restored later] at eq
      linear_combination eq
    have lt := (pow_right_strictAnti₀ g.positive g.light).injective same
    unfold addr at lt pos later
    omega
  · contradiction

theorem RegisterRun.open (run : g.RegisterRun z n m) :
    Legal m ∧ 0<m ∧
    (m=z ∨ (∃ l<n, g.RegisterRun z l (m+stepSize)) ∨
      g.addr m%82=12 ∧ ∃ long, ∃ l<n, g.Run z l (.read (.arm long) 1)
        (g.radix^(g.addr m-1)*sign long) (g.echo (g.addr m))) := by
  have pos := g.addr_pos m
  have den := echo_low (g := g) pos
  unfold RegisterRun front at run
  rcases run.scan pos den (Pulse.negative g) (g.echo_digit pos (-1))
    (by rw [← mul_assoc,g.restored pos]) with ⟨_,⟨_,_,⟨i,eq,low,legal⟩,rfl⟩,_,lt,tail⟩|⟨_,_,bad,_⟩
  · have same : i=m := by unfold addr at eq; omega
    subst i
    refine ⟨legal,low,?_⟩
    rw [neg_neg,mul_one] at tail
    rcases tail.scan pos den (Pulse.positive g) (g.echo_digit pos 1)
      (by rw [g.restored pos,mul_one]) with
      ⟨_,⟨_,_,rfl|rfl|⟨test,rfl⟩⟩,l,less,next⟩|⟨_,_,bad,_⟩
    · obtain ⟨s,ll,out⟩ := next.rise (g.deep m) (g.addr_tag m)
      have add : g.addr m+beat=g.addr (m+stepSize) := by unfold addr beat; omega
      rw [add] at out
      exact .inr (.inl ⟨s,ll.trans (less.trans lt),out⟩)
    · rcases next.scan pos den (Pulse.negative g) (g.echo_digit pos (-1))
        (by rw [← mul_assoc,g.restored pos]) with
        ⟨_,⟨_,_,rfl|⟨test,rfl⟩⟩,s,ll,out⟩|⟨_,_,bad,_⟩
      · rw [neg_neg,mul_one] at out
        exact .inl out.stopped
      · rw [neg_neg] at out
        exact .inr (.inr ⟨test,false,s,ll.trans (less.trans lt),out⟩)
      · simp [Delay,Wait] at bad
    · exact .inr (.inr ⟨test,true,l,less.trans lt,next⟩)
    · simp [Delay,Wait] at bad
  · simp [Delay,Wait] at bad

end
end Planar.Shuttle.Scale
