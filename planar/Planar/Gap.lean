import Planar.Link

/-!
# Crossing a gap

Wait through zero digits up to the first pulse. Either the pulse
itself is read, or a delayed split has been selected at an earlier
distance. The remainder then starts one digit after that choice.
-/

namespace Planar.Shuttle.Scale
open Mortality Compiler Tape Sieve
noncomputable section

/-- A nonzero, carry-free leading coefficient. -/
structure Pulse (g : Scale) (v d : Int) : Prop where
  tone : g.Tone v d
  nz : d≠0
  small : |d|<100

variable {g : Scale} {z n i k : Nat} {q : Mode} {v d b r : Int}

theorem Pulse.unit (h : g.Pulse v d) : ¬P ∣ v := by
  refine h.tone.unit ?_
  rintro ⟨m,e⟩
  have : d=51859*m := e
  have := abs_lt.mp h.small
  have := h.nz
  omega

theorem Pulse.clear (h : g.Pulse v d) (den : g.Tone b 1) (k : Nat) :
    g.Clear (g.radix^k*v) b := by
  cases k with
  | zero =>
    obtain ⟨r,eq⟩ := h.tone.relative den
    have := abs_lt.mp h.small
    exact ⟨d,r,by omega,by omega,by rw [pow_zero,one_mul,eq]⟩
  | succ k => exact ⟨0,g.radix^k*v,by decide,by decide,by rw [pow_succ',mul_assoc,zero_mul,zero_add]⟩

theorem Pulse.positive (g : Scale) : g.Pulse 1 1 := ⟨g.first,by decide,by decide⟩

theorem Pulse.negative (g : Scale) : g.Pulse (-1) (-1) :=
  ⟨by simp [Tone],by decide,by decide⟩

/-- Scan k zeros, starting with the clock already at i. -/
theorem Run.seek (ordinary : q≠.cut) (den : g.Tone b 1) (pulse : g.Pulse v d)
    (eq : v=d*b+g.radix*r) (run : g.Run z n (.read q i) (g.radix^k*v) b) :
    (∃ p, g.Signal q (i+k) d p ∧ ∃ l<n, g.Run z l p r b) ∨
    ∃ t f, Delay q t ∧ t+(f+1)=i+k ∧ ∃ l<n, g.Run z l (.read .cut 1) (g.radix^f*v) b := by
  induction k generalizing n i with
  | zero =>
    rw [pow_zero,one_mul] at run
    have := abs_lt.mp pulse.small
    obtain ⟨p,edge,tail⟩ := run.next den.one (d := d) (by omega) eq
    rcases edge with ⟨bad,_⟩|⟨_,signal⟩
    · exact (pulse.nz bad).elim
    · exact .inl ⟨p,signal,tail⟩
  | succ k ih =>
    have eq0 : g.radix^(k+1)*v=0*b+g.radix*(g.radix^k*v) := by
      rw [pow_succ',zero_mul,zero_add,mul_assoc]
    obtain ⟨p,edge,l,lt,tail⟩ := run.next den.one (by omega) eq0
    rcases edge with ⟨_,⟨_,rfl⟩|⟨ask,rfl⟩|⟨bad,_⟩⟩|⟨bad,_⟩
    · rcases ih tail with ⟨p,event,j,low,next⟩|⟨t,f,ask,dist,j,low,next⟩
      · exact .inl ⟨p,by rw [show i+(k+1)=i+1+k by omega]; exact event,j,low.trans lt,next⟩
      · exact .inr ⟨t,f,ask,by omega,j,low.trans lt,next⟩
    · exact .inr ⟨i,k,ask,rfl,l,lt,tail⟩
    · exact (ordinary bad).elim
    · exact (bad rfl).elim

theorem Can.wait (ordinary : q≠.cut) (k : Nat)
    (win : g.Can z (.read q (i+k)) v b) : g.Can z (.read q i) (g.radix^k*v) b := by
  induction k generalizing i with
  | zero => simpa using win
  | succ k ih =>
    rw [show i+(k+1)=i+1+k by omega] at win
    exact step (.inl ⟨rfl,.inl ⟨ordinary,rfl⟩⟩) (by omega)
      (by rw [pow_succ',zero_mul,zero_add,mul_assoc]) (ih win)

theorem Can.seek {p : Place} (ordinary : q≠.cut) (edge : g.Signal q (i+k) d p) (ok : d=1 ∨ d= -1)
    (eq : v=d*b+g.radix*r) (win : g.Can z p r b) : g.Can z (.read q i) (g.radix^k*v) b :=
  wait ordinary k (step (.inr ⟨by omega,edge⟩) (by omega) eq win)

end
end Planar.Shuttle.Scale
