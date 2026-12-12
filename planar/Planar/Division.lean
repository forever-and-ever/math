import Planar.Collision

/-!
# The first periodic marker

If the isolated pulse arrives before the periodic one, the only option
is the second split. Otherwise a collision on the first or second beat is
necessary. An attempt to restart the circuit between the beats is rejected.
-/

namespace Planar.Sieve.Test
open Mortality Compiler Tape Flow
variable (t : Test) {a b j : Nat}

/-- One isolated marker measured against a periodic stream. -/
def probe (a b : Nat) := -9*P^a*period b+27*P^b

/-- All possible continuations after the first split. -/
def bid (a b : Nat) : Flow :=
  fork (check (a=b) (t.paid .half b))
    (fork (check (a=b+b) (t.paid .third b))
      (check (a=2*(b-a) ∧ 7 ≤ b-a) (t.fifths a b)))

private theorem half (pb : 0 < b) :
    t.run (wire Q (-C) (probe b b) (period b)) ⤳ t.paid .half b := by
  have hit := t.pick (s := -C) (A := probe b b) pb (period_unit pb) 18 (-6) .half
    (by decide) (by decide) (by decide) (U := -729*P^b)
    (dvd_mul_of_dvd_right (power_hit pb) _) (by unfold probe period; ring)
  exact hit.thenDo (t.finish (-C) (-729) (-27) (by decide) .half rfl (by unfold period; ring))

/-- The remaining isolated marker and the periodic tail after one beat. -/
def late (j b : Nat) := -9*P^j*period b-729*P^b

private theorem lastThird (pj : 0 < j) (pb : 0 < b) :
    t.run (wire Q (-C) (late j b) (period b)) ⤳ check (j=b) (t.paid .third b) := by
  rcases lt_trichotomy j b with lt | rfl | gt
  · rw [failed lt.ne]
    let D := -9*period b+9*(-81)*P^(b-j)
    have eq : late j b=P^j*D := by
      unfold late D
      conv => lhs; rhs; rw [factor lt.le]
      ring
    have stamp : P ∣ D- -9*period b := by
      simp (disch := omega) [D, mod_zero, zero_pow]
    have see := track_head (s := -C) (period_unit pb) stamp
    have plain : Plain (Q+ -C*(-9)) := by decide
    have pin : Only (Q+ -C*(-9)) [] := by decide
    have miss := Reader.wrong (r := t.reader) see pin.1 pin.2.1
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero pj.ne'
    rw [eq,hk]
    refine (t.guess (period_unit pb) stamp plain.1 (plain.shield see) k).thenDo
      ⟨?_,False.elim⟩
    rintro n (endAt | ⟨i,_,lt',rest⟩)
    · exact miss.1 n endAt
    · exact (t.overrun (by omega : 0 < k+1-i) (by omega : 0 < b-j) pb).1 n rest
  · rw [passed rfl]
    have lead := t.pick (s := -C) (A := late j j) pj (period_unit pj) (-738) 246 .third
      (by decide) (by decide) (by decide) (U := 19683*P^j)
      (dvd_mul_of_dvd_right (power_hit pj) _) (by unfold late period; ring)
    exact lead.thenDo (t.finish (-C) 19683 (-27) (by decide) .third rfl (by unfold period; ring))
  · rw [failed gt.ne']
    refine t.drop pb (period_unit pb) (-729) 243 (by decide) (by decide) (by decide)
      (D := -9*P^(j-b)*period b-729) ?_ ?_
    · unfold late
      conv => lhs; lhs; lhs; rhs; rw [factor gt.le]
      ring
    · simp (disch := omega) [mod_zero, period, zero_pow]

private theorem lateLit (pj : 0 < j) (pb : 0 < b) :
    Lit (wire Q (-C) (late j b) (period b)) := by
  rcases lt_trichotomy j b with lt | rfl | gt
  · refine Lit.start pj (period_unit pb) (-9) (by decide)
      (D := -9*period b-729*P^(b-j)) ?_ ?_
    · unfold late
      conv => lhs; rhs; rw [factor lt.le]
      ring
    · simp (disch := omega) [mod_zero, zero_pow]
  · refine Lit.start pj (period_unit pj) (-738) (by decide) (D := -9*period j-729)
      (by unfold late; ring) ?_
    simp (disch := omega) [mod_zero, period, zero_pow]
    ring
  · refine Lit.start pb (period_unit pb) (-729) (by decide)
      (D := -9*P^(j-b)*period b-729) ?_ ?_
    · unfold late
      conv => lhs; lhs; lhs; rhs; rw [factor gt.le]
      ring
    · simp (disch := omega) [mod_zero, period, zero_pow]

private theorem long (pj : 0 < j) (pb : 0 < b) :
    t.run (wire Q (-C) (probe (j+b) b) (period b)) ⤳ check (j=b) (t.paid .third b) := by
  have lead := t.turn (s := -C) (A := probe (j+b) b) pb (period_unit pb)
    27 (-9) (Or.inl rfl) (by decide) (U := late j b)
    (by simp (disch := omega) [mod_zero, late, zero_pow])
    (by unfold probe late period; rw [pow_add]; ring) (lateLit pj pb)
  exact lead.thenDo (t.lastThird pj pb)

private theorem early (pa : 0 < a) (pe : 0 < j) :
    t.run (wire Q (-C) (probe a (a+j)) (period (a+j))) ⤳
      check (a=2*j ∧ 7 ≤ j) (t.fifths a (a+j)) := by
  let D := -9*period (a+j)+9*3*P^j
  have eq : probe a (a+j) = P^a*D := by unfold probe D; rw [pow_add]; ring
  have stamp : P ∣ D- -9*period (a+j) := by simp (disch := omega) [D, mod_zero, zero_pow]
  have unit := period_unit (by omega : 0 < a+j)
  have see := track_head (s := -C) unit stamp
  have plain : Plain (Q+ -C*(-9)) := by decide
  have miss := Reader.wrong (r := t.reader) see plain.1
    (by change (Key.all.filter fun a => decide (P ∣ Q+ -C*(-9)-a.guard)) = []; decide)
  have split {i : Nat} (hi : 7 ≤ i) (lt : i < a) :
      t.leave (-C) D (period (a+j)) (a-i) ⤳
        check (a-i=j) (check (a-i=i) (t.fifths a (a+j))) := by
    have test := t.balance (by omega : 0 < a-i) pe hi
    rw [Nat.sub_add_cancel lt.le] at test
    exact test
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero pa.ne'
  have scan : t.run (wire Q (-C) (probe a (a+j)) (period (a+j))) ⤳
      fork (t.run (track (-C) D (period (a+j)) 0)) (t.bids (-C) D (period (a+j)) a) := by
    rw [eq]
    have route := t.guess unit stamp plain.1 (plain.shield see) k
    change a=k+1 at hk
    rw [track, ← hk] at route
    exact route
  refine scan.thenDo ⟨?_,?_⟩
  · rintro n (bad | ⟨i,lo,lt,rest⟩)
    · exact False.elim (miss.1 n bad)
    · obtain ⟨h,g,done⟩ := (split lo lt).1 n rest
      exact ⟨by omega,done⟩
  · rintro ⟨⟨eq',lo⟩,done⟩
    exact .inr ⟨j,lo,by omega,(split lo (by omega)).2 ⟨by omega,by omega,done⟩⟩

theorem decideSplit (pa : 0 < a) (pb : 0 < b) :
    t.run (wire Q (-C) (probe a b) (period b)) ⤳ t.bid a b := by
  unfold bid
  rcases lt_trichotomy a b with lt|rfl|gt
  · have h := t.early pa (by omega : 0 < b-a)
    rw [Nat.add_sub_of_le lt.le] at h
    refine h.thenDo ⟨fun _ x => .inr (.inr x),?_⟩
    rintro (bad | bad | win)
    · have := bad.1; omega
    · have := bad.1; omega
    · exact win
  · refine (t.half pa).thenDo ⟨fun _ x => .inl ⟨rfl,x⟩,?_⟩
    rintro (win | bad | bad)
    · exact win.2
    · have := bad.1; omega
    · have := bad.1; omega
  · have h := t.long (by omega : 0 < a-b) pb
    rw [Nat.sub_add_cancel gt.le] at h
    refine h.thenDo ⟨fun _ x => .inr (.inl ⟨by have := x.1; omega,x.2⟩),?_⟩
    rintro (bad | win | bad)
    · have := bad.1; omega
    · exact ⟨by have := win.1; omega,win.2⟩
    · have := bad.1; omega

end Planar.Sieve.Test
