import Planar.Guard

/-! # Two-digit pulses on the seven-block backgrounds -/

namespace Planar.Sieve
open Mortality Compiler Tape

theorem block_low {z : Int} (h : Z ∣ z) : P ∣ z :=
  (show P ∣ Z by decide).trans h

/-- Before a block the signal over the background is gain·A/(P²B). -/
def signal (q : Chart) (A B : Int) := integerVector (gain*A+P^2*q.base*B) (P^2*B)

/-- After the header the signal is at the pair of payload digits. -/
def crest (q : Chart) (A B : Int) := integerVector (q.tag*B+gain*A) B

/-- Digit in unscaled units. -/
def mark (b : Bool) : Int := if b then 1 else 0

theorem painted (b : Bool) : dye b=ink*mark b := by cases b <;> simp [mark,dye]

namespace Chart

theorem begin (q : Chart) : q.advance 0=q := by
  rcases q with ⟨q,i⟩
  exact congrArg (mk q) (Fin.ext (by simp))

theorem add (q : Chart) (m n : Nat) : (q.advance m).advance n=q.advance (m+n) := by
  exact congrArg (mk q.q) (Fin.ext (by dsimp [advance]; omega))

theorem size (c : Chart) : c.flag.bits.length=9 := by
  have all : ∀ b : Bool, ∀ i : Fin 7, (mk b i).flag.bits.length=9 := by decide
  exact all _ _

theorem enters (c : Chart) : c.base=digits (c.flag.bits.map dye)+P^9*c.tag := by
  have all : ∀ b : Bool, ∀ i : Fin 7, (mk b i).base=
      digits ((mk b i).flag.bits.map dye)+P^9*(mk b i).tag := by decide +kernel
  exact all _ _

theorem locks (c : Chart) :
    c.flag≠.seal ∧ (c.flag=.split → c=⟨true,3⟩) ∧ (c.flag=.arm → c=⟨false,2⟩) ∧
    (c.flag=.bend → c=⟨false,3⟩) ∧ (c.flag=.veer → c=⟨true,4⟩) ∧
    (c.flag=.exit → c=⟨false,4⟩) := by
  have all : ∀ b : Bool, ∀ i : Fin 7, let q := mk b i
      q.flag≠.seal ∧ (q.flag=.split → q=⟨true,3⟩) ∧ (q.flag=.arm → q=⟨false,2⟩) ∧
      (q.flag=.bend → q=⟨false,3⟩) ∧ (q.flag=.veer → q=⟨true,4⟩) ∧
      (q.flag=.exit → q=⟨false,4⟩) := by decide
  exact all _ _

end Chart

variable {A B U d : Int} {q : Chart} {a b : Bool}

theorem header_line (q : Chart) (A B : Int) :
    SameLine (signal q (Z*A) B) (wrap (q.flag.bits.map dye) (q.tag*B+gain*A) B) := by
  rw [signal,wrap,List.length_map,q.size,q.enters,Z]
  exact scaled (s := P^2) (by decide) (by ring) rfl

theorem header (q : Chart) (A : Int) (unit : ¬P ∣ B) :
    Spells (signal q (Z*A) B) (q.flag.bits.map dye) (crest q A B) :=
  (Spells.nil (header_line _ _ _)).append (wrapped _ _ unit)

theorem crest_cut {g : Int} (eq : q.tag*B+gain*A=g*B+gain*U) :
    SameLine ((Pipe.cut g).act (crest q A B)) (ray gain U B) := by
  rw [crest,Pipe.cut_act,eq,add_sub_cancel_left,ray]
  exact .refl _

private theorem low {a : Bool} (small : |d|<100) : -2500≤mark a+d ∧ mark a+d≤30000 := by
  have := abs_lt.mp small
  unfold mark; split <;> omega

theorem crest_head (q : Chart) (unit : ¬P ∣ B) (diff : Z ∣ A-d*B) (small : |d|<100) :
    Reads (crest q A B) (mark q.bit+d) := by
  obtain ⟨x,e⟩ := block_low diff
  refine ⟨⟨_,_,unit,?_,.refl _⟩,(low small).1,(low small).2⟩
  refine ⟨dye q.tail*B+P*(q.advance 1).base*B+ink*(x+A),?_⟩
  rw [Chart.tag,painted q.bit,gain]
  linear_combination ink*e

theorem crest_tail (unit : ¬P ∣ B) (diff : Z ∣ A-d*B) (small : |d|<100)
    (first : mark q.bit+d=mark a) :
    Reads ((Pipe.cut (dye a)).act (crest q A B)) (mark q.tail+d) := by
  obtain ⟨x,e⟩ := (show P^2 ∣ Z by decide).trans diff
  let u := (q.advance 1).base*B+gain*x
  let y := ink*(mark q.tail+d)*B+P*u
  refine ⟨⟨y,B,unit,?_,?_⟩,(low small).1,(low small).2⟩
  · rw [show y-ink*(mark q.tail+d)*B=P*u by unfold y; ring]
    exact dvd_mul_right _ _
  · rw [crest,Pipe.cut_act]
    refine scaled (s := P) (by decide) ?_ rfl
    unfold y u
    rw [Chart.tag,painted,painted,painted,← first]
    unfold gain
    linear_combination ink*(1+P)*e

/-- After two ordinary digits the residual numerator is A−dB. -/
theorem crest_pass (first : mark q.bit+d=mark a) (second : mark q.tail+d=mark b)
    (eq : U=A-d*B) :
    SameLine ((Pipe.cut (dye b)).act ((Pipe.cut (dye a)).act (crest q A B)))
      (signal (q.advance 1) U B) := by
  rw [crest,Pipe.cut_act,Pipe.cut_act,signal,eq,Chart.tag,painted,painted,painted,painted,
    ← first,← second,gain]
  simp only [show P*(P*B)=P^2*B by ring]
  exact scaled (s := 1) (by decide) (by ring) (by ring)

end Planar.Sieve
