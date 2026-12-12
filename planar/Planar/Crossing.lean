import Planar.Launch

/-!
# Reading an ordinary one in place of the mirror

This crosses from the split pattern back to the guessing pattern.
In units of ink the next pulse would be minus one half. Splitting
first changes it to minus one at the wrong position.
-/

namespace Planar.Sieve.Test
open Mortality Compiler Tape Flow

/-- Gain at the first pulse of the split pattern. -/
def amplitude := Chart.guess.atBit 0+ink-Chart.split.atBit 1

theorem crossing (h : List Bool) (read : Chart.split.Seen 1 h) :
    Chart.cross.Seen 1 (h++[true]) := by
  have pass {i : Phase} {l : List Bool} (seen : Chart.split.fits false (ahead i 1) l) :
      Chart.cross.fits false i l := by
    induction l generalizing i with
    | nil => rfl
    | cons d l ih =>
      have shift : prev (ahead i 1)=ahead (prev i) 1 := by
        rw [prev_next]; ext; change i.val=((i.val+12)%13+1)%13; omega
      rw [Chart.fits,shift] at seen
      have hit : ∀ j : Phase, ∀ b : Bool, Chart.split.allows (ahead j 1) b →
          Chart.cross.allows j b := by decide
      simp only [Bool.false_eq_true,if_false,Bool.and_eq_true] at seen
      simp only [Chart.fits,Bool.false_eq_true,if_false,Bool.and_eq_true]
      exact ⟨hit _ _ seen.1,ih seen.2⟩
  have carried : Chart.cross.Seen 0 h := pass (i := 0) read
  exact carried.push (by decide)

variable (t : Test) {a b f : Nat} {B D : Int}

private theorem shifted (rf : f%13=2) (u : ¬P ∣ B)
    (lo : P ∣ B-T) (ld : P ∣ D-L) : t.leave (-amplitude) D B f ⤳ dead := by
  let E := -amplitude*D
  let V := ink*B+P^f*E
  have pf : 0<f := by omega
  have first : SameLine (ray (-amplitude) (P^f*D) B) (ray ink (P^f*E) (ink*B)) := by
    apply SameLine.symm
    rw [ray,wire]
    exact scaled (s := ink) (by decide) (by unfold E; ring) (by ring)
  have port := Pipe.port_act (c := ink) (q := Chart.split.atBit 0) (s := G) (h := 1)
    (by decide) (by decide) (P^f*E) (ink*B)
  rw [one_mul] at port
  have go := (Key.action t.board .split).congruent first
  refine (t.same [] (go.trans port)).thenDo ((t.start_here _ _ _ _ _).thenDo ?_)
  have fresh : ¬P ∣ V := by
    unfold V
    rw [dvd_add_left (dvd_mul_of_dvd_left (power_hit pf) _)]
    exact fun q => u ((codingPrime_isPrime.int_dvd_mul q).resolve_left (by decide))
  have eq : P ∣ G*E-ink*(-1)*V := by
    have offset : P ∣ -G*amplitude*L+ink*ink*T := by decide
    rw [show G*E-ink*(-1)*V= -G*amplitude*L+ink*ink*T+
      (-G*amplitude)*(D-L)+ink*ink*(B-T)+ink*(P^f*E) by unfold E V; ring]
    exact dvd_add (dvd_add (dvd_add offset (dvd_mul_of_dvd_right ld _))
      (dvd_mul_of_dvd_right lo _))
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (power_hit pf) _) _)
  exact t.mute (j := 1) (by decide) pf fresh rfl
    (advance_phase (by change (0+_)%13=1; omega)) eq (by decide) (by decide) (by decide)

theorem cross_dead (ra : a%13=2) (rb : b%13=3) :
    t.start .cross 1 (-amplitude) (L*(P^a*(1+P^b))) (T+L*(P^a*(1+P^b))) ⤳ dead := by
  let D := L*(1+P^b)
  let B := T+L*(P^a*(1+P^b))
  have pa : 0<a := by omega
  have lo : P ∣ B-T := by
    unfold B; rw [add_sub_cancel_left]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (power_hit pa) _) _
  have ld : P ∣ D-L := by
    unfold D; rw [mul_add,mul_one,add_sub_cancel_left]
    exact dvd_mul_of_dvd_right (power_hit (by omega)) _
  have good : ¬P ∣ B := not_dvd_digit lo (by decide)
  have eq : L*(P^a*(1+P^b))=P^a*D := by unfold D; ring
  have scan := t.unfold_scan .cross (-amplitude) pa good eq (i := 1) (j := 2)
    (advance_phase (by change (1+_)%13=2; omega))
  refine scan.thenDo ⟨?_,False.elim⟩
  rintro n (endAt | ⟨k,early,slot,hit⟩)
  · have digit : P ∣ -amplitude*D-ink*25929*B := by
      have offset : P ∣ -amplitude*L-ink*25929*T := by decide
      rw [show -amplitude*D-ink*25929*B= -amplitude*L-ink*25929*T+
        -amplitude*(D-L)-ink*25929*(B-T) by ring]
      exact dvd_sub (dvd_add offset (dvd_mul_of_dvd_right ld _)) (dvd_mul_of_dvd_right lo _)
    have see := signal_head Chart.cross 2 good digit (by decide) (by decide)
    exact (t.blocked _ see (by decide)).1 n endAt
  · have j : (1+k)%13=0 := congrArg Fin.val (Chart.slots slot).2
    exact (t.shifted (by omega : (a-1-k)%13=2) good lo ld).1 n hit

end Planar.Sieve.Test
