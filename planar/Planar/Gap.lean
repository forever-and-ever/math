import Planar.Link

/-!
# Crossing a gap

Wait through zero digits up to the first pulse. Either the pulse
itself is read, or the blade fires in a run of blanks. Distances refer to the
logical pulse clock, not to the physical index at the blade.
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

/-- A successful word after one blade, in coordinates just before it. -/
def Primed (g : Scale) (z n : Nat) (a b : Int) :=
  ∃ u, a=g.radix^span*u ∧ g.Run z n (.read .after span) (-u) (b-a)

theorem Run.ignite (den : g.Tone b 1) (pulse : g.Pulse v d)
    (run : g.Run z n (.gate .blade) (g.radix^k*v) b) :
    ∃ t, k=t+1 ∧ ∃ l<n, g.Primed z l (g.radix^(span+t)*v) b := by
  rcases run.atGate den.one (pulse.clear den k) with ⟨bad,_⟩|⟨_,fire⟩
  · contradiction
  have pos : 1≤k := clearance pulse.unit fire.fit
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
  obtain ⟨l,lt,next⟩ := fire.next (g.radix^t*v) (by
    change _=g.radix^1*_; rw [pow_one,pow_succ',mul_assoc])
  refine ⟨t,rfl,l,lt,g.radix^t*v,by rw [pow_add,mul_assoc],reset,?_⟩
  rw [pow_add,mul_assoc]
  simpa only [valve,span,radix,neg_mul,mul_neg,← pow_succ',← sub_eq_add_neg] using next

/-- Scan k blanks starting at i. The gate and the blade use one blank each. -/
theorem Run.seek (den : g.Tone b 1) (pulse : g.Pulse v d)
    (eq : v=d*b+g.radix*r) (run : g.Run z n (.read q i) (g.radix^k*v) b) :
    (∃ p, g.Signal q (i+k) d p ∧ ∃ l<n, g.Run z l p r b) ∨
    ∃ j f, Delay q j ∧ j+2+f=i+k+span ∧ span≤f ∧ ∃ l<n, g.Primed z l (g.radix^f*v) b := by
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
    exact step (.inl ⟨rfl,.inl rfl⟩) (by omega)
      (by rw [pow_succ',zero_mul,zero_add,mul_assoc]) (ih win)

theorem Can.seek {p : Place} (edge : g.Signal q (i+k) d p) (ok : d=1 ∨ d= -1)
    (eq : v=d*b+g.radix*r) (win : g.Can z p r b) : g.Can z (.read q i) (g.radix^k*v) b :=
  wait k (step (.inr ⟨by omega,edge⟩) (by omega) eq win)

end
end Planar.Shuttle.Scale
