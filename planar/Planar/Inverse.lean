import Planar.Opening

/-! # From arbitrary successful words back to counter runs -/

namespace Planar.Shuttle.Scale
open Mortality OneCounter Compiler Tape Sieve
noncomputable section
variable {g : Scale} {z n m : Nat} {long : Bool}

theorem Run.contract (ok : Admit m) (phaseTest : (m+g.shift)%7=2+phase long)
    (run : g.Run z n (.read (.arm long) 1) (g.radix^(m+g.shift-1)) (g.backing m)) :
    ∃ p, g.Jump p m ∧ ∃ l<n, g.Run z l front (g.radix^p) (g.backing p) := by
  have den := g.constant m
  obtain ⟨r,eq⟩ := g.first.relative den
  have hit : g.Run z n (.read (.arm long) 1) (g.radix^(m+g.shift-1)*1) (g.backing m) :=
    by rwa [mul_one]
  rcases hit.seek (by simp) den (Pulse.positive g) eq with
    ⟨_,signal,_⟩|⟨t,f,⟨room,color⟩,dist,k,lt,next⟩
  · exact False.elim signal
  have space := next.space den (Pulse.positive g)
  have big := g.delay_pos m
  have total : f+1+t=m+g.shift := by omega
  change t%7=phase long at color
  have mark : (f+1)%7=2 := by omega
  have branch : t%7=1 ∨ t%7=3 := by rw [color]; cases long <;> decide
  rw [mul_one] at next
  have entry : g.Run z k (.read .cut 1) (g.radix^(f+1-1)) (g.echo (f+1+t)) := by
    rw [total,Nat.add_sub_cancel]; exact next
  obtain ⟨y,pos,action,leave⟩ := entry.outcomes space mark room branch
  obtain ⟨test,p,count,l,less,out⟩ := leave.reload pos
  rw [fee] at count
  have space := (test.2 rfl).1
  rw [total,count] at action
  exact ⟨p,⟨ok.2,ok.1,.inr ⟨by omega,action⟩⟩,l,less.trans lt,out⟩

theorem Run.inverse (run : g.Run z n front (g.radix^m) (g.backing m)) :
    Reaches g.Jump z m := by
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    obtain ⟨ok,p,⟨_,rfl|rfl|⟨long,test,rfl⟩⟩,k,lt,tail⟩ := run.opening
    · rw [tail.stopped]; exact .refl _
    · obtain ⟨l,less,next⟩ := tail.rise
      exact .tail (ih l (less.trans lt) next) ⟨ok.2,ok.1,.inl rfl⟩
    · obtain ⟨_,step,l,less,next⟩ := tail.contract ok test
      exact .tail (ih l (less.trans lt) next) step

end
end Planar.Shuttle.Scale
