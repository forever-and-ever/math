import Planar.Fifths

/-!
# Alternating train of pulses

At positions 3, 6, 9 and 12 of the pattern, changing a bit is allowed.
The next pulse is positive and falls on a one at position 2. It cannot
pass unless the isolated negative pulse cancels it. In that case the
sixth pulse is the one that performs the division.
-/

namespace Planar.Sieve.Test
open Mortality Compiler Tape Flow

/-- Origins just before each of the first five repetitions. -/
def Orbit (i : Phase) := i.val=0 ∨ i.val=3 ∨ i.val=6 ∨ i.val=9 ∨ i.val=12

instance (i : Phase) : Decidable (Orbit i) := by unfold Orbit; infer_instance

/-- Leading coefficient of the next term of the alternating series. -/
def tone (i : Phase) : Int := if i.val=3 ∨ i.val=9 then -1 else 1

/-- Numerator of the isolated pulse superimposed on the train. -/
def echo (i : Phase) (a b : Nat) := -P^a*(1+P^b)+tone i*P^b

variable (t : Test) {a b k : Nat} {i l : Phase} {A X : Int}

theorem train_unit (rb : b%13=3) : Fresh (1+P^b) :=
  Fresh.add (B := 1) (by simp [Fresh]) (power_hit (by omega))

private theorem transfer (rb : b%13=3) (place : Orbit i) (short : i.val<12)
    (pk : 0<k) (eq : A=P^k*(-X*(1+P^b)+tone i)) (low : P ∣ X)
    (phase : ahead l (k-1)=ahead i 2) :
    t.start .guess l ink A (1+P^b) ⤳
      t.start .guess (ahead i 3) ink (-X*(1+P^b)+tone (ahead i 3)*P^b) (1+P^b) := by
  have finite : ∀ j : Phase, Orbit j → j.val<12 →
      Pass .guess (ahead j 2) (tone j) (decide (tone j=1)) ∧
      tone (ahead j 3)= -tone j := by decide
  obtain ⟨legal,next⟩ := finite i place short
  have pulse : P ∣ -X*(1+P^b)+tone i-tone i := by
    rw [add_sub_cancel_right]
    exact dvd_mul_of_dvd_left (dvd_neg.mpr low) _
  have step := t.pass pk (train_unit rb) eq phase pulse legal
    (E := -X*(1+P^b)+tone (ahead i 3)*P^b) (by rw [next]; ring)
  rwa [ahead_add] at step

theorem pass_one (rb : b%13=3) (place : Orbit i) (short : i.val<12) (gt : b<a) :
    t.start .guess i ink (echo i a b) (1+P^b) ⤳
      t.start .guess (ahead i 3) ink (echo (ahead i 3) (a-b) b) (1+P^b) := by
  refine t.transfer (X := P^(a-b)) rb place short (by omega : 0<b) ?_
    (power_hit (by omega)) (advance_phase (by change (i.val+_)%13=(i.val+2)%13; omega))
  unfold echo; rw [factor gt.le]; ring

theorem stop_one (rb : b%13=3) (gt : b<a) :
    t.start .guess 12 ink (echo 12 a b) (1+P^b) ⤳ dead := by
  let D := -P^(a-b)*(1+P^b)+1
  refine t.block (d := 1) (D := D) (j := 1) (by omega : 0<b) (train_unit rb) ?_
    (advance_phase (by change (12+_)%13=1; omega)) ?_ (by decide)
  · unfold echo D; rw [factor gt.le,show tone 12=1 by decide]; ring
  · unfold D
    rw [add_sub_cancel_right]
    exact dvd_mul_of_dvd_left (dvd_neg.mpr (power_hit (by omega))) _

/-- A train with no isolated pulse left cannot finish. -/
theorem unpaired (rb : b%13=3) (pk : 0<k) (place : Orbit i)
    (phase : (l.val+k)%13=(i.val+3)%13) :
    t.start .guess l ink (P^k*tone i) (1+P^b) ⤳ dead := by
  suffices ∀ h : Nat, i.val+3*h=12 → t.start .guess l ink (P^k*tone i) (1+P^b) ⤳ dead by
    apply this ((12-i.val)/3)
    unfold Orbit at place; omega
  intro h
  induction h generalizing k i l with
  | zero =>
    intro eq
    obtain rfl : i=12 := Fin.ext (by change i.val=12; omega)
    exact t.block (j := 1) (d := 1) pk (train_unit rb) rfl
      (advance_phase (by change (l.val+_)%13=1; change _=(12+3)%13 at phase; omega))
      (by decide) (by decide)
  | succ h ih =>
    intro eq
    have step := t.transfer (X := 0) (A := P^k*tone i) rb place (by omega) pk
      (by ring) (dvd_zero _) (l := l)
      (advance_phase (by change (l.val+_)%13=(i.val+2)%13; omega))
    rw [neg_zero,zero_mul,zero_add,mul_comm (tone _)] at step
    have next : (ahead i 3).val=i.val+3 := by change (i.val+3)%13=_; omega
    refine step.thenDo (ih (k := b) (by omega) ?_ ?_ ?_)
    · unfold Orbit at place ⊢; omega
    · omega
    · omega

theorem stop_two (rb : b%13=3) :
    t.start .guess 12 ink (echo 12 b b) (1+P^b) ⤳ t.paid .six b := by
  have u := train_unit rb
  have low : P ∣ (-1:Int)- -1 := by simp
  have scan := t.uninterrupted (q := .guess) (i := 12) (j := 4)
    (by omega : 0<2*b) u low (advance_phase (by change (12+_)%13=4; omega)) (by decide)
  rw [show P^(2*b)*(-1)=echo 12 b b by
    unfold echo; rw [pow_mul',show tone 12=1 by decide]; ring] at scan
  have see := signal_head Chart.guess 4 u.unit (unit_digit u low) (by decide) (by decide)
  refine scan.thenDo (fire (a := .six) see (by decide) (by decide) (by intro; rfl)
    ?_ (t.charge .six b) (fun h => by change 13≤2*b-1; have := big h; omega))
  have cut := cut_pulse (q := .guess) (i := 4) (s := ink) (d := -ink)
    (D := -1) (B := 1+P^b) (t := ink) (U := P^b) (by ring)
  rw [← sub_eq_add_neg] at cut
  have port := Pipe.port_act (c := ink) (q := 0) (s := 1) (h := -1)
    (by decide) (by decide) (P^b) (1+P^b)
  rw [show 1+P^b+ -1*P^b=1 by ring] at port
  exact Pipe.follow cut (Pipe.follow port (.refl _))

end Planar.Sieve.Test
