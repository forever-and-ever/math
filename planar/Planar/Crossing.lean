import Planar.Reader

/-!
# The ordinary reading at a mirror

Both before the first split and just after it, an ordinary one
can leave the computation on the second block of Q. Its next
negative pulse has amplitude m, not one.
-/

namespace Planar.Sieve
open Mortality Compiler Tape Chart

variable {t : Test} {n a : Nat} {v b : Int}

theorem mod_amplitude (low : Z ∣ ink*v+amplitude*b) :
    P ∣ v+b := by
  refine (codingPrime_isPrime.int_dvd_mul ?_).resolve_left (by decide : ¬P ∣ ink)
  rw [show ink*(v+b)=ink*v+amplitude*b+(ink-amplitude)*b by ring]
  exact dvd_add (block_low low) (dvd_mul_of_dvd_left (by decide) _)

theorem wrong_amplitude (unit : ¬P ∣ b) (low : Z ∣ ink*v+amplitude*b) : ¬Z ∣ v+b := by
  intro bad
  have hit : Z ∣ b*(amplitude-ink) := by
    rw [show b*(amplitude-ink)=ink*v+amplitude*b-ink*(v+b) by ring]
    exact dvd_sub low (dvd_mul_of_dvd_right bad _)
  exact (by decide : ¬Z ∣ amplitude-ink) (discard_unit unit hit)

private theorem ink_neg (low : P ∣ v+b) (s : Int) (eq : P ∣ s-ink) :
    P ∣ s*v-ink*(-1)*b := by
  rw [show s*v-ink*(-1)*b=s*(v+b)-(s-ink)*b by ring]
  exact dvd_sub (dvd_mul_of_dvd_right low _) (dvd_mul_of_dvd_left eq _)

theorem no_cross (ra : a%9=1) (unit : ¬P ∣ b) (low : Z ∣ ink*v+amplitude*b)
    (live : Along t n (.q 1) ink (Z^a*v) b) : False := by
  have head := mod_amplitude low
  rcases scan live (by omega) unit with ⟨h,code,_,run⟩|⟨f,_,pos,_,fire⟩
  · have same : (q 1).advance (a-1)=q 1 := congrArg q (Fin.ext (by dsimp; omega))
    rw [same] at code run
    have seen : Reads (crest (.q 1) ink v b) (-1) := by
      simpa [Chart.bit] using crest_head (q := .q 1) unit
        (ink_neg head ink (by simp)) (by decide) (by decide)
    have turn : Reading t n _ _ _ .pair := run.reading code seen
    cases turn with
    | bit bit eq => split at eq <;> contradiction
    | pair _ go =>
      have hit := go.exact (by decide) unit
      rw [Key.tag,show (q 1).tag*b+ink*v-((q 1).tag-ink)*b=ink*(v+b) by ring] at hit
      exact wrong_amplitude unit low (discard_unit (by decide) hit)
  · let w := b+Z^f*v
    have high : Z ∣ Z^f*v := dvd_mul_of_dvd_left (dvd_pow_self _ pos.ne') _
    have safe : ¬P ∣ w := by unfold w; rwa [dvd_add_left (block_low high)]
    have first : ¬P ∣ v := fun bad => unit ((dvd_add_right bad).mp head)
    have here : Entered t n .r G (Z^f*v) w := fire.transfer (split_action _ _ _)
    obtain ⟨_,reach⟩ := Reserved.seek (initial := true) here safe (by decide) first pos
    rcases reach with ⟨l,ok,_,use⟩|⟨_,_,_,bad,_⟩
    · have link : Z ∣ ink*v+amplitude*w := by
        unfold w
        rw [mul_add,← add_assoc]
        exact dvd_add low (dvd_mul_of_dvd_right high _)
      have seen : Reads (crest .r G v w) (-1) := by
        simpa [Chart.bit] using crest_head (q := .r) safe
          (ink_neg (mod_amplitude link) G (by decide)) (by decide) (by decide)
      have turn : Reading t n l (crest .r G v w) (-1) .ray := use.reading ok seen
      cases turn with
      | bit bit eq => split at eq <;> contradiction
      | reflect eq => contradiction
      | test _ go =>
        have hit := go.exact (by decide) safe
        rw [Key.tag,show r.tag*w+G*v-(r.tag-G)*w=G*(v+w) by ring] at hit
        exact wrong_amplitude safe link (discard_unit (by decide) hit)
    · contradiction

end Planar.Sieve
