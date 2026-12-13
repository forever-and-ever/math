import Planar.Pulse

/-!
# Crossing a gap

Wait through zero digits up to the first pulse. Either the pulse
itself is read, or the reflection occurs in a run of blanks. Distances refer to the
logical pulse clock, not to the physical index at the reflection.
-/

namespace Planar.Shuttle.Scale
open Mortality Compiler Tape Sieve
noncomputable section

variable {g : Scale} {z n i k : Nat} {q : Mode} {v b r : R} {d : Int}

/-- A successful word after one reflection, in coordinates just before it. -/
def Primed (g : Scale) (z n : Nat) (a b : R) :=
  ∃ u, a=g.radix^span*u ∧ g.Run z n (.read .after span) (-u) (b-a)

theorem Run.ignite (den : g.Tone b 1 20000) (pulse : g.Pulse v d)
    (run : g.Run z n (.gate .reflection) (g.radix^k*v) b) :
    ∃ t, k=t+1 ∧ ∃ l<n, g.Primed z l (g.radix^(span+t)*v) b := by
  rcases run.atGate den (pulse.clear den k) with ⟨bad,_⟩|⟨_,ready⟩
  · contradiction
  have pos : 1≤k := by
    cases k with
    | zero => exact (of_unit pulse.unit (by simpa using ready.fit)).elim
    | succ k => omega
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
  obtain ⟨l,lt,next⟩ := ready.next (g.radix^t*v) (by
    change _=g.radix*_; rw [pow_succ',mul_assoc])
  refine ⟨t,rfl,l,lt,g.radix^t*v,by rw [pow_add,mul_assoc],reset,?_⟩
  rw [pow_add,mul_assoc]
  exact next

/-- Scan k blanks starting at i. The gate and the reflection use one blank each. -/
theorem Run.seek (den : g.Tone b 1 20000) (pulse : g.Pulse v d)
    (eq : v=d*b+g.radix*r) (run : g.Run z n (.read q i) (g.radix^k*v) b) :
    (∃ p, g.Signal q (i+k) d p ∧ ∃ l<n, g.Run z l p r b) ∨
    ∃ j f, Delay q j ∧ j+2+f=i+k+span ∧ span≤f ∧ ∃ l<n, g.Primed z l (g.radix^f*v) b := by
  induction k generalizing n i with
  | zero =>
    rw [pow_zero,one_mul] at run
    have := abs_lt.mp pulse.small
    obtain ⟨p,edge,tail⟩ := run.next den (pulse.price den eq) (by omega) eq
    rcases edge with ⟨bad,_⟩|⟨_,signal⟩
    · exact (pulse.nz bad).elim
    · exact .inl ⟨p,signal,tail⟩
  | succ k ih =>
    have eq0 : g.radix^(k+1)*v=0*b+g.radix*(g.radix^k*v) := by
      rw [pow_succ',zero_mul,zero_add,mul_assoc]
    obtain ⟨p,edge,l,lt,tail⟩ := run.next den (d := 0) (cap_mul (g.power k) pulse.light (by norm_num))
      (by decide) (by simpa only [Int.cast_zero] using eq0)
    rcases edge with ⟨_,rfl|⟨ask,rfl⟩⟩|⟨bad,_⟩
    · rcases ih tail with ⟨p,event,j,low,next⟩|⟨t,f,ask,dist,hi,j,low,next⟩
      · exact .inl ⟨p,by rw [show i+(k+1)=i+1+k by omega]; exact event,j,low.trans lt,next⟩
      · exact .inr ⟨t,f,ask,by omega,hi,j,low.trans lt,next⟩
    · obtain ⟨t,rfl,j,low,next⟩ := tail.ignite den pulse
      exact .inr ⟨i,span+t,ask,by omega,by omega,j,low.trans lt,next⟩
    · exact (bad rfl).elim

theorem Can.wait (k : Nat)
    (win : g.Can z (.read q (i+k)) v b) : g.Can z (.read q i) (g.radix^k*v) b := by
  induction k generalizing i with
  | zero => simpa using win
  | succ k ih =>
    rw [show i+(k+1)=i+1+k by omega] at win
    exact step (d := 0) (.inl ⟨rfl,.inl rfl⟩) (by omega)
      (by rw [pow_succ',Int.cast_zero,zero_mul,zero_add,mul_assoc]) (ih win)

theorem Can.seek {p : Place} (edge : g.Signal q (i+k) d p) (ok : d=1 ∨ d= -1)
    (eq : v=d*b+g.radix*r) (win : g.Can z p r b) : g.Can z (.read q i) (g.radix^k*v) b :=
  wait k (step (.inr ⟨by omega,edge⟩) (by omega) eq win)

end
end Planar.Shuttle.Scale
