import Planar.Isolated

/-!
# The complete output of the pulse train

The isolated marker is at the second position modulo thirteen. Before
the first repetition it can trigger either fifths exit. Once a repetition
has been read, its residue rules out that option. The only remaining
success is the exact collision on repetition five.
-/

namespace Planar.Sieve.Test
open Mortality Compiler Tape Flow
variable (t : Test) {a b k : Nat} {i : Phase}

private theorem tail (safe : t.Secure) (pa : 0<a) (rb : b%13=3) (pos : (i.val+a)%13=2)
    (pk : 0<k) (cap : k≤4) (aligned : i.val+3*k=15) :
    t.start .guess i ink (echo i a b) (1+P^b) ⤳ check (a=k*b) (t.paid .six b) := by
  induction k generalizing a i with
  | zero => omega
  | succ k ih =>
    rcases lt_trichotomy a b with lt|eq|gt
    · have off : a≠2*(b-a) := by omega
      have late := t.isolated safe pa rb pos (by unfold Orbit; omega) lt
      rw [failed off] at late
      have high := Nat.le_mul_of_pos_left b pk
      rw [failed (show a≠(k+1)*b by omega)]
      exact late
    · subst a
      have last : k=0 := by omega
      subst k
      rw [passed (by omega : b=(0+1)*b)]
      obtain rfl : i=12 := Fin.ext (by change i.val=12; omega)
      exact t.stop_two rb
    · by_cases last : k=0
      · subst k
        rw [failed (show a≠(0+1)*b by omega)]
        obtain rfl : i=12 := Fin.ext (by change i.val=12; omega)
        exact t.stop_one rb gt
      · have next : (ahead i 3).val=i.val+3 := by change (i.val+3)%13=_; omega
        have step := t.pass_one (i := i) rb (by unfold Orbit; omega) (by omega) gt
        have go := ih (a := a-b) (i := ahead i 3) (by omega) (by omega) (by omega)
          (by omega) (by omega)
        rw [show (a=(k+1)*b)=(a-b=k*b) by rw [Nat.succ_mul]; exact propext (by omega)]
        exact step.thenDo go

/-- Outcomes in terms of the two distances of the first split. -/
def offer (t : Test) (a b : Nat) :=
  if a<b then check (a=2*(b-a)) (t.fifths (b-a)) else check (a=5*b) (t.paid .six b)

theorem offer_big {t : Test} (win : (t.offer a b).succeeds) :
    14≤a ∧ 19≤b ∧ (a=5*b ∨ a<b ∧ a=2*(b-a)) := by
  unfold offer at win
  split at win
  · have := fifths_big win.2
    have eq := win.1
    omega
  · have := big win.2
    have eq := win.1
    omega

theorem evaluate (safe : t.Secure) (pa : 0<a) (ra : a%13=2) (rb : b%13=3) :
    t.start .guess 0 ink (echo 0 a b) (1+P^b) ⤳ t.offer a b := by
  have pos : ((0 : Phase).val+a)%13=2 := by simpa using ra
  unfold offer
  split
  · exact t.isolated safe pa rb pos (by unfold Orbit; decide) (by assumption)
  · have lt : b<a := by omega
    have first := t.pass_one rb (i := 0) (by decide) (by decide) lt
    have phase : (ahead 0 3).val=3 := rfl
    rw [show (a=5*b)=(a-b=4*b) by exact propext (by omega)]
    exact first.thenDo (t.tail (i := ahead 0 3) safe (by omega : 0<a-b) rb (by omega)
      (by decide) le_rfl (by omega))

end Planar.Sieve.Test
