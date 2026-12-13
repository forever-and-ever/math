import Planar.Output

/-! # Validating a length and exposing its three continuations -/

namespace Planar.Shuttle.Scale
open Mortality Compiler Tape Sieve
noncomputable section
variable {g : Scale} {z n m : Nat} {paid long : Bool} {p : Place}

theorem delay_pos (g : Scale) (m : Nat) : 1<m+g.shift := by have := g.delay_high; omega

theorem read_pos (g : Scale) (m : Nat) :
    1=1*g.backing m+g.radix*(g.radix^(m+g.shift-1)*(-1)) := by
  rw [← mul_assoc (g.radix),g.restored (by have := g.delay_pos m; omega),backing]
  ring

theorem read_neg (g : Scale) (m : Nat) :
    -1= -1*g.backing m+g.radix*g.radix^(m+g.shift-1) := by
  rw [g.restored (by have := g.delay_pos m; omega),backing]
  ring

theorem Run.opening (run : g.Run z n (front paid) (g.radix^m) (g.backing m)) :
    g.Admit paid m ∧ ∃ p, g.Signal .check (m+g.shift) (-1) p ∧ ∃ l<n,
      g.Run z l p (g.radix^(m+g.shift-1)) (g.backing m) := by
  have hit : g.Run z n (front paid) (g.radix^m*1) (g.backing m) := by rwa [mul_one]
  rcases hit.seek (by simp) (g.constant m) (Pulse.positive g) (g.read_pos m) with
    ⟨_,⟨_,ok,rfl⟩,k,lt,tail⟩|⟨_,_,ask,_⟩
  · rw [Nat.zero_add] at ok
    rcases tail.seek (by simp) (g.constant m) (Pulse.negative g) (g.read_neg m) with
      ⟨p,edge,l,low,out⟩|⟨_,_,ask,_⟩
    · rw [Nat.add_sub_of_le (by have := g.delay_pos m; omega : 1≤m+g.shift)] at edge
      exact ⟨ok,p,edge,l,low.trans lt,out⟩
    · simp [Delay] at ask
  · simp [Delay] at ask

theorem Can.opening (ok : g.Admit paid m) (edge : g.Signal .check (m+g.shift) (-1) p)
    (tail : g.Can z p (g.radix^(m+g.shift-1)) (g.backing m)) :
    g.Can z (front paid) (g.radix^m) (g.backing m) := by
  have test : g.Signal .check (1+(m+g.shift-1)) (-1) p := by
    rw [Nat.add_sub_of_le (by have := g.delay_pos m; omega : 1≤m+g.shift)]
    exact edge
  have next := seek (by simp) test (.inr rfl) (g.read_neg m) tail
  have start : g.Signal (.entry paid) (0+m) 1 (.read .check 1) :=
    ⟨rfl,by rwa [Nat.zero_add],rfl⟩
  simpa only [mul_one,front] using seek (by simp) start (.inl rfl) (g.read_pos m) next

theorem Run.stopped (run : g.Run z n (.gate .stop) (g.radix^(m+g.shift-1)) (g.backing m)) :
    m=z := by
  have more := g.delay_pos m
  have later := g.delay_pos z
  have clear : g.Clear (g.radix^(m+g.shift-1)) (g.backing m) := by
    simpa only [mul_one] using (Pulse.positive g).clear (g.constant m) (m+g.shift-1)
  rcases run.atGate (g.constant m).one clear with ⟨_,eq⟩|⟨bad,_⟩
  · have same : g.radix^(m+g.shift-1)=g.radix^(z+g.shift-1) := by
      unfold backing at eq
      rw [← g.restored (by omega : 0<m+g.shift),← g.restored (by omega : 0<z+g.shift)] at eq
      linear_combination eq
    have lt := (pow_right_strictMono₀ g.radix_big).injective same
    omega
  · exact (bad rfl).elim

theorem rise_fit (g : Scale) (m : Nat) :
    g.radix^(m+g.shift-1)=g.radix^(g.skip .rise)*g.radix^(m+stepSize) := by
  have := g.delay_high
  rw [← pow_add,skip,show m+g.shift-1=g.shift-stepSize-1+(m+stepSize) by omega]

theorem rise_den (g : Scale) (m : Nat) :
    g.backing m+g.radix*g.weight .rise*g.radix^(m+stepSize)=g.backing (m+stepSize) := by
  rw [adjust _ _ (by decide),pow_succ',mul_assoc,← rise_fit,g.restored (by have := g.delay_pos m; omega),
    backing,backing,mul_comm (g.radix^g.shift),← pow_add]
  ring

theorem Run.rise (run : g.Run z n (.gate .rise) (g.radix^(m+g.shift-1)) (g.backing m)) :
    ∃ l<n, g.Run z l (front false) (g.radix^(m+stepSize)) (g.backing (m+stepSize)) := by
  obtain ⟨l,lt,out⟩ := run.openGate (g.constant m).one (by decide) (g.rise_fit m)
  rw [rise_den] at out
  exact ⟨l,lt,out⟩

end
end Planar.Shuttle.Scale
