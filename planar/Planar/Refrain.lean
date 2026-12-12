import Planar.Isolated

/-!
# Four harmless pulses, then a collision

The first four occurrences of the periodic marker can be read as
ordinary zeroes. The fifth has a different background. Even the last
possible split before that fifth occurrence cannot escape the test.
-/

namespace Planar.Sieve.Test
open Mortality Compiler Tape Flow
variable (t : Test) {i : Phase} {a b e f : Nat}

private theorem fifth_bid (rf : f%13=1) (re : e%13=0) (pe : 0<e) (lt : f<b) :
    t.leave ink (-1-P^e*(1-P^b)) (1-P^b) f ⤳ dead := by
  let D := -1-P^e*(1-P^b)
  let V := 1-P^b-P^f*D
  let K := 1+P^e*(1-P^b)-P^(b-f)
  let E := P^b-1
  let U := P^f*K+P^e*E
  have pf : 0<f := by omega
  have good : Fresh (1-P^b) := by simp [Fresh,power_hit (by omega : 0<b)]
  have lead : P ∣ D- -1 := by simp (disch := omega) [D,mod_zero,zero_pow]
  have low : P ∣ K-1 := by simp (disch := omega) [K,mod_zero,zero_pow]
  have neg : P ∣ E- -1 := by simp [E,power_hit (by omega : 0<b)]
  have vanish : P ∣ U := dvd_add (dvd_mul_of_dvd_left (power_hit pf) K)
    (dvd_mul_of_dvd_left (power_hit pe) E)
  have fresh : Fresh (V-2*U) :=
    (good.sub (dvd_mul_of_dvd_left (power_hit pf) D)).sub (dvd_mul_of_dvd_right vanish _)
  refine t.test_split pf rf good lead (V := V) (U := U) rfl ?_ ?_ False.elim
  · unfold U V K E D
    have eq : P^f*P^(b-f)=P^b := (factor lt.le).symm
    linear_combination eq
  · rcases lt_or_gt_of_ne (show f≠e by omega) with before|after
    · exact t.race_left pf before fresh low rfl 0
        (advance_phase (by change (0+_)%13=0; omega)) (by decide) (by decide) (by decide)
    · exact t.race_left pe after fresh neg (E := K) (add_comm _ _) 12
        (advance_phase (by change (0+_)%13=12; omega)) (by decide) (by decide) (by decide)

private theorem periodic (rb : b%13=3) (pos : (i.val+a)%13=2) (lt : b<a) :
    t.start .guess i ink (echo a b) (1-P^b) ⤳
      t.atPulse .guess (ahead i (b-1)) ink (-1-P^(a-b)*(1-P^b)) (1-P^b) b := by
  let D := -1-P^(a-b)*(1-P^b)
  have u : Fresh (1-P^b) := by simp [Fresh,power_hit (by omega : 0<b)]
  have low : P ∣ D- -1 := by simp (disch := omega) [D,mod_zero,zero_pow]
  have scan := t.unfold_scan .guess ink (by omega : 0<b) u.unit (i := i)
    (D := D) (A := echo a b) (by unfold D echo; rw [factor lt.le]; ring) rfl
  refine scan.thenDo ⟨?_,Or.inl⟩
  rintro n (hit|⟨k,early,slot,hit⟩)
  · exact hit
  have offset : (i.val+k)%13=0 := congrArg Fin.val (Chart.slots slot).2
  by_cases rf : (b-1-k)%13=1
  · exact False.elim ((t.fifth_bid rf (e := a-b) (by omega) (by omega) (by omega)).1 n hit)
  · exact False.elim ((t.bad_split (f := b-1-k) (by omega) u low
      (.inr (.inr ⟨rfl,rf⟩))).1 n hit)

theorem pass_one (rb : b%13=3) (pos : (i.val+a)%13=2)
    (phase : i.val=0 ∨ i.val=3 ∨ i.val=6 ∨ i.val=9) (lt : b<a) :
    t.start .guess i ink (echo a b) (1-P^b) ⤳
      t.start .guess (ahead i b) ink (echo (a-b) b) (1-P^b) := by
  let m := ahead i (b-1)
  have allowed : m.val=2 ∨ m.val=5 ∨ m.val=8 ∨ m.val=11 := by
    unfold m ahead; dsimp; omega
  have legal : ∀ j : Phase, j.val=2 ∨ j.val=5 ∨ j.val=8 ∨ j.val=11 →
      Chart.guess.Only j (Chart.guess.val j + -1) [Key.bit false] ∧
      Chart.guess.allows j false=true ∧ Chart.guess.bit j=true := by decide
  obtain ⟨ops,ok,one⟩ := legal m allowed
  let D := -1-P^(a-b)*(1-P^b)
  have low : P ∣ D- -1 := by simp (disch := omega) [D,mod_zero,zero_pow]
  have u : Fresh (1-P^b) := by simp [Fresh,power_hit (by omega : 0<b)]
  have seen := signal_head Chart.guess m u.unit (unit_digit u low)
    (by unfold Chart.val; split <;> decide) (by unfold Chart.val; split <;> decide)
  have step := cut_change (q := .guess) (i := m) (b := false) (d := -ink)
    (s := ink) (D := D) (B := 1-P^b) (t := ink) (U := echo (a-b) b)
    (by rw [Chart.turns,one]; simp [dye]) (by unfold D echo; ring)
  have next : ahead m 1=ahead i b := by unfold m; rw [ahead_add,show b-1+1=b by omega]
  have path := t.erase (b := false) (b-1) seen ops ok step
  rw [next] at path
  exact (t.periodic rb pos lt).thenDo path

theorem stop_one (rb : b%13=3) (pos : (i.val+a)%13=2)
    (phase : i.val=12) (lt : b<a) :
    t.start .guess i ink (echo a b) (1-P^b) ⤳ dead := by
  let D := -1-P^(a-b)*(1-P^b)
  have low : P ∣ D- -1 := by simp (disch := omega) [D,mod_zero,zero_pow]
  have u : Fresh (1-P^b) := by simp [Fresh,power_hit (by omega : 0<b)]
  have seen := signal_head Chart.guess 1 u.unit (unit_digit u low) (by decide) (by decide)
  have path := t.periodic rb pos lt
  rw [advance_phase (i := i) (k := b-1) (j := 1) (by change (i.val+_)%13=1; omega)] at path
  exact path.thenDo (t.blocked _ seen (by decide))

theorem stop_two (rb : b%13=3) (pos : (i.val+b)%13=2) :
    t.start .guess i ink (echo b b) (1-P^b) ⤳ t.paid .six b := by
  let D := -2+P^b
  let B := 1-P^b
  have u : Fresh B := by simp [Fresh,B,power_hit (by omega : 0<b)]
  have low : P ∣ D- -2 := by simp [D,power_hit (by omega : 0<b)]
  have seen := signal_head Chart.guess 1 u.unit (unit_digit u low) (by decide) (by decide)
  rw [show echo b b=P^b*D by unfold echo D; ring]
  have path := t.uninterrupted (q := .guess) (i := i) (j := 1) (by omega : 0<b) u low
    (advance_phase (by change (i.val+_)%13=1; omega)) (by decide)
  refine path.thenDo (fire (a := .six) seen (by decide) (by decide) (by intro; rfl)
    ?_ (t.charge .six b) (fun h => by have := big h; omega))
  have first := cut_pulse (q := .guess) (i := 1) (s := ink) (d := -(2*ink))
    (D := D) (B := B) (t := -ink) (U := P^b) (by unfold B D; ring)
  have port := Pipe.port_act (c := -ink) (q := 0) (s := 1) (h := 1)
    (by decide) (by decide) (P^b) B
  rw [show B+1*P^b=1 by unfold B; ring] at port
  exact Pipe.follow first (Pipe.follow port (.refl _))

end Planar.Sieve.Test
