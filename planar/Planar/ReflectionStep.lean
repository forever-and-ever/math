import Planar.GeometricSum

/-!
# Repeated reflections satisfy the symbolic pulse rule

The extra factor 1+Z^beat does not change a projective continuation.
Both coordinates remain integral and the denominator stays a unit.
-/

namespace Planar.Shuttle.Scale
open Mortality Compiler Tape Sieve Calendar
noncomputable section

/-- Coordinates just after a pulse or at a delayed reflection, with a successful tail. -/
def active (g : Scale) (z n : Nat) : Calendar.Live := fun s x y =>
  ∃ a b : R, x=↑a ∧ y=↑b ∧ g.radix ∣ b-1 ∧
    ((∃ r, a=g.radix*r ∧ g.Run z n (.read (.cycle s) 1) r b) ∨
      s=.reflection ∧ g.Primed z n a b)

variable {g : Scale} {z n k j f l : Nat} {v b y r : R} {d : Int} {p : Place}

theorem tone_echo (low : g.Tone y 1 20000) : g.radix ∣ g.echo beat*y-1 := by
  rw [echo,add_mul,one_mul,add_sub_right_comm]
  exact dvd_add (by simpa only [Int.cast_one] using low.div)
    (dvd_mul_of_dvd_left (dvd_pow_self _ (by have := beat_pos; omega)) _)

theorem timing (out : g.ExitAt z n k v d b j f y r p l) :
    (k:Int)%41=(f:Int)%41 := by
  have eq : k%41=f%41 := by
    rw [out.distance,Nat.add_mod,Nat.mul_mod,show beat%41=0 by decide]
    simp
  omega

private theorem spare (e : Exit f (flip j*d) p) (no : ¬reserved ((f:Int)%41)) :
    (f:Int)%2=0 ∧ ∃ i, burstExit ((f:Int)%41) (flip j*d)=some i ∧ p=.read (.cycle i) 1 := by
  rcases e with hit|⟨ret,_⟩|⟨clock,_⟩
  · exact hit
  · exact (no (by rw [show (f:Int)%41=12 by omega]; rfl)).elim
  · rcases clock with rfl|rfl <;> exact (no (by decide)).elim

theorem Primed.law (den : g.Tone b 1) (head : g.Pulse v d)
    (run : g.Primed z n (g.radix^k*v) b) :
    event g.radix beat (g.active z n) .reflection k d v b := by
  obtain ⟨j,f,y,r,p,l,out⟩ := run.burst den head
  have high := out.high
  have dist := out.distance
  refine ⟨by omega,.inr (.inr (.inl ⟨rfl,?_⟩))⟩
  by_cases other : reserved ((k:Int)%41)
  · exact .inl other
  have same := timing out
  rw [same] at other
  obtain ⟨even,i,rule,rfl⟩ := spare out.rule other
  have par : (k:Int)%2=j%2 := by
    have eq : k%2=j%2 := by
      rw [dist,Nat.add_mod,Nat.mul_mod,show beat%2=1 by decide,show f%2=0 by omega]
      simp
    omega
  have sign : polarity k=flip j := by
    unfold polarity flip
    rw [if_congr (show (k:Int)%2=0 ↔ j%2=0 by omega) rfl rfl]
  refine .inr ⟨i,by rw [same,sign]; exact rule,?_⟩
  by_cases none : j=0
  · subst j
    obtain ⟨rfl,rfl,pulse,_⟩ := out.single
    refine .inl ⟨even,g.radix*r,b-g.radix^k*v,?_,?_,by simpa only [Int.cast_one] using out.low.div,.inl ⟨r,rfl,out.tail.relax out.less.le⟩⟩
    · rw [zpow_natCast]
      push_cast
      have a : -(v:Rat)= -d*(b-(g.radix:Rat)^k*v)+g.radix*r := by exact_mod_cast pulse
      linear_combination a
    · rw [zpow_natCast]; push_cast; rfl
  · refine .inr ⟨f,by omega,by unfold tint; omega,?_,?_⟩
    · split
      · have := Nat.mul_le_mul_right beat (show 2≤j by omega)
        omega
      · have := Nat.mul_le_mul_right beat (show 1≤j by omega)
        omega
    · let u := g.echo beat
      have power : (1+(g.radix:Rat)^beat)=(u:Rat) := by unfold u echo; push_cast; rfl
      have amount :
          (1+(g.radix:Rat)^(beat:Int))*b+
            ((polarity k:Rat)*(g.radix:Rat)^(f:Int)-(g.radix:Rat)^((k:Int)+beat))*v=↑(u*y) := by
        rw [sign,← Int.natCast_add,zpow_natCast,zpow_natCast,zpow_natCast,power]
        exact_mod_cast out.sum.symm
      refine ⟨g.radix*(u*r),u*y,?_,amount,tone_echo out.low,.inl
        ⟨u*r,rfl,(out.tail.scale (echo_low (g := g) (by have := beat_pos; omega : 0<beat)).one).relax out.less.le⟩⟩
      rw [amount,sign,zpow_natCast,power]
      push_cast
      have q : (flip j:Rat)*v=flip j*d*(y:Rat)+(g.radix:Rat)*r := by exact_mod_cast out.pulse
      linear_combination (u:Rat)*q

end
end Planar.Shuttle.Scale
