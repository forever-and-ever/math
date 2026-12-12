import Planar.Triple

/-!
# Rejecting an early confirmation

The three-fifths test expects the two distances to match. If the
positive pulse is early, deleting it can expose a second negative
pulse. A split aimed at that pulse has to be ruled out too.
-/

namespace Planar.Sieve.Test
open Mortality Compiler Tape Flow
variable (t : Test) {e f j k : Nat} {A B D E d : Int}

theorem race_left (pf : 0<f) (lt : f<e) (fresh : Fresh B) (lead : P ∣ D-d)
    (eq : A=P^f*D+P^e*E) (i : Phase) (phase : ahead 0 (f-1)=i)
    (lo : -100 ≤ Chart.fork.val i+d) (hi : Chart.fork.val i+d≤30000)
    (off : Chart.fork.Only i (Chart.fork.val i+d) []) :
    t.start .fork 0 ink A B ⤳ dead := by
  refine t.mute (q := .fork) (by decide) pf fresh.unit (D := D+P^(e-f)*E) ?_
    phase (unit_digit fresh ?_) lo hi off
  · rw [eq,factor lt.le]; ring
  · rw [add_sub_right_comm]
    exact dvd_add lead (dvd_mul_of_dvd_left (power_hit (by omega)) E)

theorem contradiction_scan (pos : 0<k) (u : Fresh B) (lead : P ∣ D-d)
    {i m : Phase} (eq : A=P^k*D) (phase : ahead i (k-1)=m)
    (no : d=1 ∨ d = -2 ∨ (d = -1 ∧ m≠1))
    (lo : -100≤Chart.confirm.val m+d) (hi : Chart.confirm.val m+d≤30000)
    (off : Chart.confirm.Only m (Chart.confirm.val m+d) []) :
    t.start .confirm i ink A B ⤳ dead := by
  rw [eq]
  exact (t.uninterrupted pos u lead phase no).thenDo
    (t.blocked _ (signal_head _ _ u.unit (unit_digit u lead) lo hi) off)

private theorem late (pf : 0<f) (rf : f%13=1) (lt : f<j) :
    t.start .confirm 0 ink (confirm (P^f) (P^j)) (joint (P^f) (P^j)) ⤳ dead := by
  let D := -2+P^f+P^(j-f)-P^j+2*P^f*P^j-(P^f)^2*P^j
  have fresh : Fresh (joint (P^f) (P^j)) := by
    simp (disch := omega) [Fresh,joint,mod_zero,zero_pow]
  have lo : P ∣ D- -2 := by simp (disch := omega) [D,mod_zero,zero_pow]
  refine t.contradiction_scan pf fresh lo (m := 0) ?_
    (advance_phase (by change (0+_)%13=0; omega)) (by decide) (by decide) (by decide) (by decide)
  unfold D confirm; rw [factor lt.le]; ring

/-- After the premature positive pulse, in units of the squared distance. -/
def decoy (x w a : Int) := -1-2*a+x*a*(1+2*w-x*w)+x-x^2

private theorem trap (rj : j%13=1) (rf : f%13=1) (long : 2*j<f)
    (pk : 0<k) (rk : k%13=1) (short : k<j) :
    t.leave ink (decoy (P^f) (P^j) (P^(f-2*j))) (joint (P^f) (P^j)) k ⤳ dead := by
  let x := P^f
  let w := P^j
  let a := P^(f-2*j)
  let D := decoy x w a
  let B := joint x w
  let V := B-P^k*D
  let L := D+V
  let K := -2+x*(1+2*w-x*w)-w^2*(x+w-x*w)
  let Y := P^(j-k)-D
  have good : Fresh B := by simp (disch := omega) [B,joint,x,w,Fresh,mod_zero,zero_pow]
  have neg : P ∣ D- -1 := by simp (disch := omega) [D,decoy,x,w,a,mod_zero,zero_pow]
  refine t.test_split pk rk good neg (V := V) (U := L) rfl rfl ?_ False.elim
  have vanish : P ∣ L := by
    simp (disch := omega) [L,V,D,B,decoy,joint,a,w,x,mod_zero,zero_pow]
  have fresh : Fresh (V-2*L) :=
    (good.sub (dvd_mul_of_dvd_left (power_hit pk) D)).sub (dvd_mul_of_dvd_right vanish _)
  have eq : L=P^(f-2*j)*K+P^k*Y := by
    have split : x=w^2*a := by
      unfold x w a
      rw [← pow_mul',← pow_add,Nat.add_sub_of_le long.le]
    unfold L V B K Y D joint
    rw [show P^(f-2*j)=a from rfl,show P^k*(P^(j-k)-decoy x w a)=
      w-P^k*decoy x w a by unfold w; rw [factor short.le]; ring]
    unfold decoy
    rw [split]; ring
  rcases lt_or_gt_of_ne (show f-2*j ≠ k by omega) with before|after
  · have low : P ∣ K- -2 := by simp (disch := omega) [K,x,w,mod_zero,zero_pow]
    exact t.race_left (by omega) before fresh low eq 11
      (advance_phase (by change (0+_)%13=11; omega)) (by decide) (by decide) (by decide)
  · have low : P ∣ Y-1 := by simp (disch := omega) [Y,D,decoy,x,w,a,mod_zero,zero_pow]
    rw [add_comm] at eq
    exact t.race_left pk after fresh low eq 0
      (advance_phase (by change (0+_)%13=0; omega)) (by decide) (by decide) (by decide)

private theorem decoy_dead (rj : j%13=1) (rf : f%13=1) (long : 2*j<f) :
    t.start .confirm 1 ink (P^j*decoy (P^f) (P^j) (P^(f-2*j))) (joint (P^f) (P^j)) ⤳ dead := by
  let D := decoy (P^f) (P^j) (P^(f-2*j))
  have pj : 0<j := by omega
  have u : Fresh (joint (P^f) (P^j)) := by
    simp (disch := omega) [Fresh,joint,mod_zero,zero_pow]
  have neg : P ∣ D- -1 := by simp (disch := omega) [D,decoy,mod_zero,zero_pow]
  have scan := t.unfold_scan .confirm ink pj u.unit (A := P^j*D) rfl
    (i := 1) (j := 1) (advance_phase (by change (1+_)%13=1; omega))
  refine scan.thenDo ⟨?_,False.elim⟩
  rintro n (endAt|⟨i,early,slot,hit⟩)
  · have see := signal_head Chart.confirm 1 u.unit (unit_digit u neg) (by decide) (by decide)
    exact (t.blocked _ see (by decide)).1 n endAt
  · have eq : (1+i)%13=0 := congrArg Fin.val (Chart.slots slot).2
    exact (t.trap rj rf long (k := j-1-i) (by omega) (by omega) (by omega)).1 n hit

private theorem early (rf : f%13=1) (rj : j%13=1) (lt : j<f) :
    t.start .confirm 0 ink (confirm (P^f) (P^j)) (joint (P^f) (P^j)) ⤳ dead := by
  let x := P^f
  let w := P^j
  let D := -2*P^(f-j)+x*P^(f-j)+1-x+2*x^2-x^3
  let B := joint x w
  have fresh : Fresh B := by simp (disch := omega) [Fresh,B,joint,x,w,mod_zero,zero_pow]
  have low : P ∣ D-1 := by simp (disch := omega) [D,x,mod_zero,zero_pow]
  have phase : ahead 0 (j-1)=0 := advance_phase (by change (0+_)%13=0; omega)
  rw [show confirm (P^f) (P^j)=P^j*D by unfold confirm D x; rw [factor lt.le]; ring]
  have path := t.uninterrupted (q := .confirm) (by omega) fresh low phase (by decide)
  have see := signal_head Chart.confirm 0 fresh.unit (unit_digit fresh low) (by decide) (by decide)
  have move := cut_change (q := .confirm) (i := 0) (b := true) (d := ink)
    (s := ink) (D := D) (B := B) (t := ink) (U := D-B) (by decide) (by ring)
  refine path.thenDo ((t.erase (b := true) _ see (by decide) (by decide) move).thenDo ?_)
  change t.start .confirm 1 ink (D-B) B ⤳ dead
  rcases lt_or_gt_of_ne (show f≠2*j by omega) with fast|slow
  · let E := -2+x+2*x*w-x^2*w-P^(2*j-f)*(1-x+x^2)
    have neg : P ∣ E- -2 := by simp (disch := omega) [E,x,w,mod_zero,zero_pow]
    refine t.contradiction_scan (by omega : 0<f-j) fresh neg (m := 0) ?_
      (advance_phase (by change (1+_)%13=0; omega)) (by decide) (by decide) (by decide) (by decide)
    have gap : P^j=P^(f-j)*P^(2*j-f) := by rw [← pow_add,show f-j+(2*j-f)=j by omega]
    unfold B D E joint x w
    rw [factor lt.le,gap]; ring
  · rw [show D-B=P^j*decoy (P^f) (P^j) (P^(f-2*j)) by
      have gap : P^(f-j)=P^j*P^(f-2*j) := by rw [← pow_add,show j+(f-2*j)=f-j by omega]
      unfold B D joint x w decoy
      rw [factor lt.le,gap]; ring]
    exact t.decoy_dead rj rf slow

theorem confirmation (rf : f%13=1) (rj : j%13=1) :
    t.start .confirm 0 ink (confirm (P^f) (P^j)) (joint (P^f) (P^j)) ⤳
      check (f=j) (t.paid .three (3*f)) := by
  rcases lt_trichotomy f j with lt|eq|gt
  · rw [failed lt.ne]; exact t.late (by omega) rf lt
  · subst j
    rw [passed rfl]
    exact t.confirm_close (by omega) rf
  · rw [failed gt.ne']; exact t.early rf rj gt

end Planar.Sieve.Test
