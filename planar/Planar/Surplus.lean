import Planar.Corrupt

/-!
# Why a positive pulse cannot start another computation

Splitting again multiplies a positive pulse by G, not by the
amplitude of the first command. The two agree through one block.
The following block detects the difference even after an ordinary
reading in place of the mirror.
-/

namespace Planar.Sieve
open Mortality Compiler Tape Chart

variable {t : Test} {n : Nat} {h : List Bool} {b E i v : Int}

private theorem overink (lo : |i|≤800) (low : Z ∣ E-(spill+amplitude*i))
    (den : Steady b) (run : Hit t n h (signal (.q 1) 1 (Z*E) b))
    (ready : (q 1).flag.Ready h) : False := by
  have step := run.sweep ready.quietBits (header _ 1 E den.unit)
  have endAt := List.suffix_append h (q 1).flag.bits
  have first : P ∣ 1*E-ink*(1+i)*b := by
    rw [show 1*E-ink*(1+i)*b=E-ink*(1+i)-ink*(1+i)*(b-1) by ring]
    exact dvd_sub (spill_first low) (dvd_mul_of_dvd_right den.small _)
  have near : Z ∣ 1*E-(spill+amplitude*i)*b := by
    rw [show 1*E-(spill+amplitude*i)*b=E-(spill+amplitude*i)-(spill+amplitude*i)*(b-1) by ring]
    exact dvd_sub low (dvd_mul_of_dvd_right den.low _)
  have bounds := abs_le.mp lo
  have seen := crest_head (q := .q 1) den.unit first (by omega) (by omega)
  rw [show (q 1).bit=false by decide,if_neg (by decide),zero_add] at seen
  have take : Reading t n _ _ _ .pair := step.reading endAt seen
  cases take with
  | bit bit eq go =>
    cases bit with
    | false =>
      obtain rfl : i= -1 := by simp at eq; omega
      exact go.overrun endAt (by decide) den.unit (d := 2) (by decide) near (by decide)
    | true =>
      obtain rfl : i=0 := by simp at eq; omega
      exact go.overrun endAt (by decide) den.unit (d := 3) (by decide) near (by decide)
  | pair eq fire =>
    obtain rfl : i= -2 := by omega
    exact fire.reject (by decide) den.unit near (by decide)

private theorem surplus (sig : Steady v) (den : Steady b) :
    ∃ i E, |i|≤800 ∧ Z ∣ E-(spill+amplitude*i) ∧ G*v-amplitude*b=Z*E := by
  obtain ⟨x,y,bx,rfl⟩ := sig
  obtain ⟨u,w,bu,rfl⟩ := den
  let r := amplitude*(y-w)+spill*(x+Z*y)
  refine ⟨x-u,spill+amplitude*(x-u)+Z*r,?_,?_,?_⟩
  · have := abs_le.mp bx
    have := abs_le.mp bu
    rw [abs_le]; omega
  · rw [add_sub_cancel_left]; exact dvd_mul_right _ _
  · unfold r
    linear_combination (1+Z*(x+Z*y))*spilled

private theorem positive (sig : Steady v) (den : Steady b) (last : Flag.ray.bits <:+ h)
    (go : Hit t n h (crest .r G v b)) : False := by
  have read : Reads (crest .r G v b) 1 := by
    simpa [Chart.bit] using crest_head (q := .r) den.unit (sig.scales den (s := G) (by decide))
      (by decide) (by decide)
  obtain ⟨i,E,lo,low,eq⟩ := surplus sig den
  cases go.reading last read with
  | test neg _ => contradiction
  | reflect _ fire =>
    have sharp : Z^2 ∣ r.tag*b+G*v-Key.mirror.tag*b := fire.sharp (by decide) den.unit
    have change : r.tag*b+G*v-Key.mirror.tag*b=Z*E := by
      rw [Key.tag,← eq,amplitude]; ring
    rw [change,sq,mul_dvd_mul_iff_left (by decide : Z≠0)] at sharp
    exact spill_nonzero lo low sharp
  | bit bit e more =>
    obtain rfl : bit=true := by cases bit <;> first | rfl | contradiction
    have cross : SameLine ((Pipe.cut (dye true)).act (crest .r G v b))
        (signal (.q 1) 1 (Z*E) b) := by
      rw [crest,Pipe.cut_act,signal,wire,dye,if_pos rfl,← eq,amplitude]
      rw [show (q 0).tag=P*(q 1).base by decide]
      exact scaled (s := 1) (by decide) (by ring) (by ring)
    exact overink lo low den (more.transfer cross) (Flag.Ready.next last (by decide))

/-- Reading the gain after a fresh split. -/
theorem follow_test {d : Int} (sig : Tone v d) (den : Steady b)
    (nz : d≠0) (small : |d|<100)
    (last : Flag.ray.bits <:+ h) (go : Hit t n h (crest .r G v b)) :
    d= -1 ∧ Firing t n .test (crest .r G v b) := by
  have size := abs_lt.mp small
  have read : Reads (crest .r G v b) d := by
    simpa [Chart.bit] using crest_head (q := .r) den.unit (sig.scales den (s := G) (by decide))
      (by omega) (by omega)
  cases go.reading last read with
  | test neg run => exact ⟨neg,run⟩
  | reflect one _ =>
    subst d
    exact (positive sig den last go).elim
  | bit bit e _ =>
    have one : d=1 := by split at e <;> omega
    rw [one] at sig
    exact (positive sig den last go).elim

end Planar.Sieve
