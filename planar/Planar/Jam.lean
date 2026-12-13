import Planar.Reader

/-!
# A close pair of pulses rules out a word

The second pulse is at most two beats behind the first. Even a rise
can move it back only one beat, while every accepted gap exceeds four.
-/

namespace Planar.Shuttle.Scale
open Mortality Compiler Tape Sieve Calendar
noncomputable section

variable {g : Scale} {z n k a f j l : Nat} {q : Mode} {v d b r t y : Int} {p : Place}

theorem echo_cancel {x : Int} (div : g.radix^a ∣ g.echo beat*x) : g.radix^a ∣ x := by
  have unit := (echo_low (g := g) (k := beat) (by have := beat_pos; omega)).one
  unfold radix Prism.Graph.Z at div ⊢
  rw [← pow_mul] at div ⊢
  exact cancel_unit unit div

theorem unshift (g : Scale) (pos : 0<k) (eq : g.radix*r=g.radix^k*v) :
    r=g.radix^(k-1)*v := by
  apply mul_left_cancel₀ g.radix_ne
  rw [eq,← mul_assoc,g.restored pos]

theorem Run.scan (pos : 0<k) (den : g.Tone b 1) (pulse : g.Pulse v d)
    (eq : v=d*b+g.radix*t) (head : g.radix*r=g.radix^k*v)
    (run : g.Run z n (.read q 1) r b) :
    (∃ p, g.Signal q k d p ∧ ∃ l<n, g.Run z l p t b) ∨
    ∃ i f, Delay q i ∧ i+2+f=k+span ∧ span≤f ∧ ∃ l<n, g.Primed z l (g.radix^f*v) b := by
  rw [g.unshift pos head] at run
  have := run.seek den pulse eq
  rwa [Nat.add_sub_of_le pos] at this

theorem Run.cut (pos : 0<k) (den : g.Tone b 1) (pulse : g.Pulse v d)
    (eq : g.radix*r=g.radix^k*v)
    (run : g.Run z n (.read (.cycle .blade) 1) r b) :
    ∃ l<n, g.Primed z l (g.radix^k*v) b := by
  obtain ⟨_,read⟩ := pulse.tone.relative den
  rcases run.scan pos den pulse read eq with ⟨_,signal,_⟩|⟨i,f,delay,dist,_,tail⟩
  · simp [Signal,plain] at signal
  · have time : i=beat+1 := by
      rcases delay with ⟨bad,_⟩|⟨bad,_⟩|⟨_,time⟩|⟨_,_,bad⟩
      · contradiction
      · contradiction
      · exact time
      · have eq : (none : Option Int)=some _ := bad
        cases eq
    unfold span at dist
    rwa [show f=k by omega] at tail

theorem Run.far (pos : 0<k) (den : g.Tone b 1) (pulse : g.Pulse v d)
    (eq : g.radix*r=g.radix^k*v) (run : g.Run z n (.read q 1) r b) : 2*beat<k := by
  obtain ⟨_,read⟩ := pulse.tone.relative den
  rcases run.scan pos den pulse read eq with ⟨_,⟨high,_⟩,_⟩|⟨i,f,_,dist,_,_,_,tail⟩
  · omega
  · have := tail.space den pulse
    have := beat_pos
    unfold span at dist; omega

/-- A pulse and its close follower cannot precede another scan. -/
theorem Run.jam (low : 0<k) (high : k≤2*beat) (pulse : g.Pulse t d) (den : g.Tone b 1)
    (eq : g.radix*r=g.radix^k*t+g.radix^(k+1)*v)
    (run : g.Run z n (.read q 1) r b) : False := by
  have head : g.Pulse (t+g.radix^1*v) d :=
    ⟨pulse.tone.plus v (by decide),pulse.nz,pulse.small⟩
  have := run.far low den head (by rw [eq,pow_add,mul_assoc,mul_add])
  omega

theorem timer_phase (long : Bool) : fee long%41=if long then 38 else 37 := by
  cases long <;> decide

theorem Exit.timer (e : Exit k d p) {long : Bool} (eq : k%41=fee long%41) :
    k=fee long ∧ p=.read (.cycle .blade) 1 := by
  rcases e with ⟨_,i,rule,_⟩|⟨bad,_⟩|⟨hit,rfl⟩
  · rw [show (k:Int)%41=↑(fee long%41) by omega] at rule
    cases long <;> rw [timer_phase] at rule <;> simp [struck] at rule
  · cases long <;> rw [timer_phase] at eq <;> simp at eq <;> omega
  · refine ⟨?_,rfl⟩
    rcases hit with rfl|rfl <;> cases long <;> first | rfl | exact ((by decide : ¬_) eq).elim

theorem Exit.home (e : Exit k d p) (tag : k%41=12) :
    (d=1 ∧ p=front) ∨ (d= -1 ∧ p=.read .home 1) := by
  rcases e with ⟨_,i,rule,_⟩|⟨_,ret⟩|⟨hit,_⟩
  · rw [show (k:Int)%41=12 by omega] at rule
    simp [struck] at rule
  · exact ret
  · rcases hit with rfl|rfl <;> rw [timer_phase] at tag <;> contradiction

end
end Planar.Shuttle.Scale
