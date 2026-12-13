import Planar.Gap

/-!
# The split

The first blank exposes the port, the second is drained by the port.
Thus the next clock starts at three. The denominator loses exactly
the numerator at the split position, before either blank was read.
-/

namespace Planar.Shuttle.Scale
open Mortality Compiler Tape Sieve Calendar
noncomputable section
variable {g : Scale} {z n k : Nat} {a v d b r : Int}

theorem Tone.minus (h : g.Tone b 1) (x : Int) (pos : 0<k) :
    g.Tone (b-g.radix^k*x) 1 := by
  rw [sub_eq_add_neg,← mul_neg]
  exact h.plus _ pos

theorem Run.split (den : g.Tone b 1) (pulse : g.Pulse v d)
    (run : g.Run z n (.read .cut 1) (g.radix^k*v) b) :
    ∃ t, k=t+2 ∧ ∃ l<n,
      g.Run z l (.read (.cycle .split) 3) (g.radix^t*v) (b-g.radix^(k+1)*v) := by
  cases k with
  | zero =>
    rw [pow_zero,one_mul] at run
    obtain ⟨u,eq⟩ := pulse.tone.relative den
    have := abs_lt.mp pulse.small
    obtain ⟨_,edge,_⟩ := run.next den.one (d := d) (by omega) eq
    exact False.elim (edge.elim (fun h => pulse.nz h.1) (fun h => h.2))
  | succ k =>
    have eq : g.radix^(k+1)*v=0*b+g.radix*(g.radix^k*v) := by rw [pow_succ',zero_mul,zero_add,mul_assoc]
    obtain ⟨p,edge,l,lt,tail⟩ := run.next den.one (by omega) eq
    have force : p=.gate .split := by simpa [Feed,Delay] using edge
    subst p
    have pos : 1≤k := tail.room den.one (by decide) (pulse.clear den _) pulse.unit
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
    have fit : g.radix^(t+1)*v=g.radix^(g.skip .split)*(g.radix^t*v) := by
      rw [skip,pow_one,pow_succ',mul_assoc]
    obtain ⟨j,less,out⟩ := tail.openGate den.one (by decide) fit
    refine ⟨t,rfl,j,less.trans lt,?_⟩
    rw [land,weight,if_pos rfl,show b+g.radix*(-(g.radix^2))*(g.radix^t*v) =
      b-g.radix^(t+1+1+1)*v by ring] at out
    exact out

theorem Run.space (den : g.Tone b 1) (pulse : g.Pulse v d)
    (run : g.Run z n (.read .cut 1) (g.radix^k*v) b) : 4<k+1 := by
  obtain ⟨t,eq,_,_,out⟩ := run.split den pulse
  have low := den.minus v (Nat.succ_pos k)
  obtain ⟨_,next⟩ := pulse.tone.relative low
  rcases out.seek (by decide) low pulse next with ⟨_,⟨hi,_⟩,_⟩|⟨_,_,ask,_⟩
  · have := hi rfl
    omega
  · simp [Delay,Band.wait] at ask

theorem Can.split (space : 2≤k)
    (win : g.Can z (.read (.cycle .split) 3) (g.radix^(k-2)*v) (b-g.radix^(k+1)*v)) :
    g.Can z (.read .cut 1) (g.radix^k*v) b := by
  obtain ⟨t,eq⟩ := Nat.exists_eq_add_of_le space
  rw [show k=t+2 by omega] at win ⊢
  rw [Nat.add_sub_cancel] at win
  have first : g.radix^(t+2)*v=0*b+g.radix*(g.radix^(t+1)*v) := by ring
  refine step (.inl ⟨rfl,.inr (.inr ⟨rfl,rfl⟩)⟩) (by omega) first ?_
  refine gate (r := g.radix^t*v) (by decide) (by rw [skip]; ring) ?_
  rw [land,weight,if_pos rfl,show b+g.radix*(-(g.radix^2))*(g.radix^t*v) =
      b-g.radix^(t+2+1)*v by ring]
  exact win

end
end Planar.Shuttle.Scale
