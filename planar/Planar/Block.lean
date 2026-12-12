import Planar.Guard

/-! # The seven-bit rotation and its exceptional last digit -/

namespace Planar.Sieve
open Mortality Compiler Tape

theorem block_hit {n : Nat} (h : 0<n) : P ∣ Z^n := by
  rw [Z,← pow_mul]
  exact power_hit (by omega)

theorem block_low {z : Int} (h : Z ∣ z) : P ∣ z :=
  (show P ∣ Z by decide).trans h

/-- The numerator is at the beginning of a seven-bit block. -/
abbrev signal (q : Chart) := wire q.base

/-- A line at the pulse position, after the six header bits. -/
def crest (q : Chart) (s u b : Int) := integerVector (q.tag*b+s*u) b

namespace Chart

theorem begin (q : Chart) : q.advance 0=q := by
  cases q with
  | q i => exact congrArg Chart.q (Fin.ext (by simp))
  | r | c => rfl

theorem add (q : Chart) (m n : Nat) : (q.advance m).advance n=q.advance (m+n) := by
  cases q with
  | q i => exact congrArg Chart.q (Fin.ext (by dsimp; omega))
  | r | c => rfl

theorem same (q : Chart) (n : Nat) : (q.advance n).flag=.zero ↔ q.flag=.zero := by
  cases q with
  | q i =>
    have clear : ∀ j : Fin 9, (Chart.q j).flag≠.zero := by decide
    exact iff_of_false (clear _) (clear _)
  | r | c => rfl

theorem digit (q : Chart) : q.tag=dye q.bit+P*(q.advance 1).base := rfl

theorem enters (q : Chart) : q.base=digits (q.flag.bits.map dye)+P^6*q.tag := by
  cases q with
  | q i =>
    have all : ∀ j : Fin 9, (Chart.q j).base=digits ((Chart.q j).flag.bits.map dye)+P^6*(Chart.q j).tag := by
      decide +kernel
    exact all i
  | r | c => decide +kernel

theorem mod_tag (q : Chart) : P ∣ q.tag-ink*(if q.bit then 1 else 0) := by
  rw [digit,dye,mul_ite,mul_one,mul_zero,add_sub_cancel_left]
  exact dvd_mul_right _ _

end Chart

variable {s A B U d u r : Int} {q : Chart}

theorem header (q : Chart) (s A : Int) (unit : ¬ P ∣ B) :
    Spells (signal q s (Z*A) B) (q.flag.bits.map dye) (crest q s A B) := by
  let w := wrap (q.flag.bits.map dye) (q.tag*B+s*A) B
  have move : SameLine (signal q s (Z*A) B) w := by
    unfold w signal
    rw [wire,wrap,List.length_map,Flag.size,q.enters,Z]
    exact scaled (s := P) (by decide) (by ring) rfl
  have step := wrapped (q.flag.bits.map dye) (q.tag*B+s*A) unit
  exact (Spells.nil move).append step

theorem coated (unit : ¬ P ∣ B) (eq : P ∣ q.tag*B+s*A-ink*d*B)
    (lo : -2500≤d) (hi : d≤30000) : Reads (crest q s A B) d :=
  ⟨⟨_,_,unit,eq,.refl _⟩,lo,hi⟩

theorem crest_head (unit : ¬ P ∣ B) (eq : P ∣ s*A-ink*d*B)
    (lo : -1500≤d) (hi : d≤2000) :
    Reads (crest q s A B) ((if q.bit then 1 else 0)+d) := by
  refine coated unit ?_ (by split <;> omega) (by split <;> omega)
  rw [show q.tag*B+s*A-ink*((if q.bit then 1 else 0)+d)*B=
      (q.tag-ink*(if q.bit then 1 else 0))*B+(s*A-ink*d*B) by ring]
  exact dvd_add (dvd_mul_of_dvd_left q.mod_tag _) eq

theorem crest_blank (q : Chart) (s : Int) (unit : ¬ P ∣ B) (low : P ∣ A) :
    Reads (crest q s A B) (if q.bit then 1 else 0) := by
  have eq : P ∣ s*A-ink*0*B := by simpa using dvd_mul_of_dvd_right low s
  simpa only [add_zero] using crest_head (q := q) unit eq (by decide) (by decide)

theorem crest_cut {g : Int} (eq : q.tag*B+s*A=g*B+r*U) :
    SameLine ((Pipe.cut g).act (crest q s A B)) (ray r U B) := by
  rw [crest,Pipe.cut_act,eq,add_sub_cancel_left,ray,wire]
  simp only [mul_zero,zero_mul,add_zero]
  exact .refl _

theorem crest_pass {b : Bool} (eq : s*A+dye q.bit*B=dye b*B+r*U) :
    SameLine ((Pipe.cut (dye b)).act (crest q s A B)) (signal (q.advance 1) r U B) := by
  rw [crest,Pipe.cut_act,signal,wire,q.digit]
  refine scaled (s := 1) (by decide) ?_ (by ring)
  linear_combination eq

theorem crest_same (q : Chart) (s A B : Int) :
    SameLine ((Pipe.cut (dye q.bit)).act (crest q s A B)) (signal (q.advance 1) s A B) :=
  crest_pass (by ring)

theorem readable (q : Chart) (s : Int) (unit : ¬P ∣ B) (low : P ∣ A) :
    Spells (crest q s A B) [dye q.bit] (signal (q.advance 1) s A B) := by
  have bit := (crest_blank q s unit low).sees
  simp only [mul_ite,mul_zero,mul_one] at bit
  exact .cons bit (crest_same _ _ _ _) (.nil (.refl _))

end Planar.Sieve
