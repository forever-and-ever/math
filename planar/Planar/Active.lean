import Planar.Transfer

/-! # Realizing the event lanes as projective reachability -/

namespace Planar.Sieve
open Mortality Compiler Tape Calendar

/-- The next block after i positions on the cycle. -/
def cycleAt (i : Int) : Chart := .q ⟨(i%9).toNat,by omega⟩

/-- Integer signals that a successful matrix word can continue from each band. -/
def Physical (t : Test) (n : Nat) : Band → Int → Int → Prop
  | .initial => Entered t n .c ink
  | .bare => Along t n .c ink
  | .armed => Entered t n (.q 0) ink
  | .scan i => Along t n (cycleAt i) ink
  | .echo => Entered t n .c H
  | .pay third => Paid t n third

/-- The certificate refers to rational expressions; the actual
representatives have integral numerator and unit denominator. -/
def active (t : Test) (n : Nat) : Live := fun lane x y =>
  ∃ u b : Int, x=u ∧ y=b ∧ Steady b ∧ Physical t n lane u b

variable {v b d : Int} {lane : Band} {t : Test} {n k : Nat}

theorem active_cast (a : Steady b) (h : Physical t n lane v b) : active t n lane v b :=
  ⟨v,b,rfl,rfl,a,h⟩

theorem active_drop (h : active t n lane v b) : Physical t n lane v b := by
  obtain ⟨u,y,eq₁,eq₂,_,use⟩ := h
  rwa [Int.cast_injective (α := Rat) eq₁,Int.cast_injective (α := Rat) eq₂]

theorem active_empty (e : active t n lane (v : Rat) 1) : Physical t n lane v 1 := by
  exact active_drop (by simpa using e)

theorem Tone.sees {q : Chart} (sig : Tone v d) (den : Steady b) (small : |d|<100) :
    Reads (crest q ink v b) ((if q.bit then 1 else 0)+d) := by
  have := abs_lt.mp small
  refine crest_head den.unit ?_ (by omega) (by omega)
  rw [mul_assoc ink d,← mul_sub]
  exact dvd_mul_of_dvd_right (block_low (sig.relative den)) _

theorem Tone.scales (sig : Tone v d) (den : Steady b)
    {s : Int} (scale : P ∣ s-ink) :
    P ∣ s*v-ink*d*b := by
  rw [show s*v-ink*d*b=(s-ink)*v+ink*(v-d*b) by ring]
  exact dvd_add (dvd_mul_of_dvd_left scale _) (dvd_mul_of_dvd_right (block_low (sig.relative den)) _)

theorem Tone.sameMark (sig : Tone v d) (den : Steady b) (s : Int) : Z ∣ s*v-(s*d)*b := by
  rw [mul_assoc,← mul_sub]
  exact dvd_mul_of_dvd_right (sig.relative den) _

theorem Tone.first (sig : Tone v d) (nz : d≠0) (small : |d|<100) : ¬P ∣ v :=
  sig.from_unit (small_unit nz (by omega))

/-- Testing a negative pulse first drains seven zeros. The three
remaining blocks ensure that the updated denominator is still controlled. -/
theorem Firing.negative (run : Firing t n .test (crest .r G v b))
    (sig : Tone v (-1)) (den : Steady b) :
    active t n .initial ((v : Rat)+b) (b-((v : Rat)+b)-(Z : Rat)^(-1 : Int)*(v+b)) := by
  obtain ⟨u,eq⟩ : Z ∣ v+b := by simpa using sig.relative den
  have low : P ∣ u := by
    have sharp := run.sharp (by decide) den.unit
    have tag : Key.test.tag=Chart.r.tag-G := rfl
    rw [tag,show Chart.r.tag*b+G*v-(Chart.r.tag-G)*b=G*(v+b) by ring,eq] at sharp
    have deep := discard_unit (by decide : ¬P ∣ G) sharp
    rw [show P^8=Z*P by rfl] at deep
    exact (mul_dvd_mul_iff_left (by decide : Z≠0)).mp deep
  have use : Entered t n .c ink (v+b) (b-(v+b)-u) :=
    run.transfer (test_action t.board v b eq)
  have unit : ¬P ∣ b-(v+b)-u := by
    intro bad
    exact den.unit ((dvd_sub_left (eq.symm ▸ dvd_mul_of_dvd_right low Z)).mp
      ((dvd_sub_left low).mp bad))
  have height := Pipe.layers unit (by decide : ¬P ∣ ink) (use.localDrain unit)
  have tall : Z^2 ∣ u := by
    rw [eq] at height
    have high : Z^3 ∣ Z*u := (show Z^3 ∣ P^(28+1) by decide).trans height
    rw [show Z^3=Z*Z^2 by ring] at high
    exact (mul_dvd_mul_iff_left (by decide : Z≠0)).mp high
  have steady : Steady (b-(v+b)-u) := by
    refine den.shift ?_
    rw [show b-(v+b)-u-b= -(Z+1)*u by rw [eq]; ring]
    exact dvd_mul_of_dvd_right tall _
  refine ⟨_,_,by push_cast; rfl,?_,steady,use⟩
  have cast : (v : Rat)+b=Z*(u : Rat) := by exact_mod_cast eq
  rw [Int.cast_sub,Int.cast_sub,Int.cast_add,zpow_neg_one,cast,inv_mul_cancel_left₀ zz_ne]

end Planar.Sieve
