import Planar.Stripes

/-!
# Two fifths on the alternating chart

At an even position the first marker changes a zero into a one. At an
odd position it changes a one into a two, which no instruction can read.
A premature three can start the arm instruction, but its very next
digit is wrong.
-/

namespace Planar.Sieve.Test
open Mortality Compiler Tape Flow
variable (t : Test) {f j n : Nat} {B : Int}

private theorem lastTwo (pf : 0 < f) (even : 2 ∣ f) :
    t.run (wire stripe ink (-27*P^(f+f+f)) (1-9*P^(f+f))) ⤳ t.paid .two (f+f) := by
  let V := 1-9*P^(f+f)
  let U := -243*P^(f+f)
  let D := -27*V+U
  have unit : ¬P ∣ V := by simp (disch := omega) [V,mod_zero,zero_pow,one_live]
  have hit : P ∣ U := dvd_mul_of_dvd_right (power_hit (by omega)) _
  have stamp : P ∣ D- -27*V := by simpa [D] using hit
  have see := wire_sees gap ink unit (A := P*D) rfl stamp
  have scan := t.evenScan unit (.cons see (.refl _) (.nil _)) (by decide)
    (by omega : 0 < f+f+f) (by omega)
  have mark : Only (gap+ink*(-27)) [.pair] := by decide
  have lead : t.run (wire gap ink (P*D) V) ⤳
      t.run ((Key.pair.rest t.board).act (ray ink U V)) := by
    refine Reader.single (a := .pair) see mark.1 mark.2.1 ?_
    have head : Key.pair.guard=gap+ink*(-27) := by decide
    change SameLine (((Pipe.cut Key.pair.guard).chain (Key.pair.rest t.board)).act _) _
    rw [Pipe.chain_act,head]
    exact Pipe.congruent _ (cut_wire (s := ink) (q := gap) (d := -27) (U := U) (B := V) rfl)
  rw [show -27*P^(f+f+f)=P^(f+f+f)*D by unfold D V U; ring]
  exact scan.thenDo (lead.thenDo (t.finish ink (-243) 9 (by decide) .two rfl (by unfold V; ring)))

/-- The only wrong leading coefficient shared with an instruction is 3.
Following the marker, the stripe supplies a one or a one minus three. -/
private theorem wrongArm {v : Vec2} {u z : Int} (seen : Sees v u)
    (eq : P ∣ -C*u-3*ink*(z-Q)) (off : Only z []) :
    t.run ((Key.arm.rest t.board).act v) ⤳ dead := by
  have next := portDigit (h := 1) (by decide) (by decide) seen eq
  exact Reader.wrong next off.1 off.2.1

private theorem shortPair (pf : 0 < f) (even : 2 ∣ f) (lt : f<j) :
    t.run (wire stripe ink (x f-x j-y f j) (1-x f*x j)) ⤳ dead := by
  let V := 1-x f*x j
  let U := -3*P^(j-f)
  have unit : ¬P ∣ V := by
    simp (disch := omega) [V,x,mod_zero,zero_pow,one_live]
  have low : P ∣ U := dvd_mul_of_dvd_right (power_hit (by omega)) _
  have eq : x f-x j-y f j=P^f*(3*V+U) := by
    unfold V U y x
    conv => lhs; lhs; rhs; rw [factor lt.le]
    ring
  have step := crossDigit (s := ink) (d := 3) (q := gap) (r := stripe)
    (z := 3*ink) unit low (by decide)
  have mark : Only (3*ink) [.arm] := by decide
  rw [eq]
  refine (t.evenScan unit step.initial (by rfl) pf even).thenDo ?_
  refine Routes.thenDo (b := t.run ((Key.arm.rest t.board).act (wire stripe ink U V))) ?_ ?_
  · cases step with
    | cons seen send tail =>
      cases tail with
      | nil endAt =>
        refine Reader.single (a := .arm) seen mark.1 mark.2.1 ?_
        change SameLine (((Pipe.cut (3*ink)).chain (Key.arm.rest t.board)).act _) _
        rw [Pipe.chain_act]
        exact Pipe.congruent _ (send.trans endAt)
  · by_cases near : j=f+1
    · refine t.wrongArm (u := stripe+ink*(-3)) (z := 9296) ?_ (by decide) (by decide)
      exact wire_sees _ _ unit (x := -3)
        (by unfold U; rw [show j-f=1 by omega,pow_one]; ring)
        (by simp (disch := omega) [V,x,mod_zero,zero_pow])
    · refine t.wrongArm (u := stripe) (z := 8960) ?_ (by decide) (by decide)
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show j-f ≠ 0 by omega)
      rw [show U = P*(-3*P^k) by unfold U; rw [hk,pow_succ']; ring]
      exact wire_zero _ _ unit (dvd_mul_of_dvd_right (power_hit (by omega)) _)

private theorem longPair (pj : 0 < j) (lt : j<f) :
    t.run (wire stripe ink (x f-x j-y f j) (1-x f*x j)) ⤳ dead := by
  let D := 3*P^(f-j)-3-3*x f*x f
  have unit : ¬P ∣ 1-x f*x j := by
    simp (disch := omega) [x,mod_zero,zero_pow,one_live]
  have stamp : P ∣ D- -3*(1-x f*x j) := by
    simp (disch := omega) [D,x,mod_zero,zero_pow]
  have eq : x f-x j-y f j=P^j*D := by
    unfold y D x
    conv => lhs; lhs; lhs; rw [factor lt.le]
    ring
  rw [eq]
  by_cases even : 2 ∣ j
  · exact t.evenMiss unit stamp (by decide) (by decide) pj even
  · exact t.oddMiss unit stamp (by decide) (by decide) (by omega)

private theorem pairTest (pf : 0 < f) (pj : 0 < j) (even : 2 ∣ f) :
    t.run (wire stripe ink (x f-x j-y f j) (1-x f*x j)) ⤳
      check (f=j) (check (4 ∣ f+j) (t.paid .two (f+j))) := by
  rcases lt_trichotomy f j with lt | rfl | gt
  · rw [failed lt.ne]; exact t.shortPair pf even lt
  · rw [passed rfl,passed (by omega : 4 ∣ f+f)]
    rw [show x f-x f-y f f= -27*P^(f+f+f) by unfold y x; simp only [pow_add]; ring,
      show x f*x f=9*P^(f+f) by unfold x; rw [pow_add]; ring]
    exact t.lastTwo pf even
  · rw [failed gt.ne']; exact t.longPair pj gt

/-- A live zero guard must end before the next three. -/
private theorem enough {D : Int} {k : Nat} {endAt : Pipe} (unit : ¬P ∣ B)
    (stamp : P ∣ D-3*B) (pos : 0 < f)
    (hit : t.reader.Hit n ((Pipe.read (List.replicate k 0) endAt).act
      (ray ink (P^f*D) B))) : k<f := by
  induction k generalizing f with
  | zero => exact pos
  | succ k ih =>
    rw [List.replicate_succ,Pipe.read,Pipe.chain_act] at hit
    obtain ⟨g,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    cases g with
    | zero =>
      rw [pow_one] at hit
      have see := wire_sees 0 ink unit (A := P*D) rfl stamp
      have nz := (Pipe.cut 0).nz see.live.1
      let rest := Pipe.read (List.replicate k 0) endAt
      have bad := see.cut.mp (rest.back nz (hit.live (rest.nz nz)))
      exact False.elim ((by decide : ¬P ∣ 0+ink*3-0) bad)
    | succ g =>
      rw [pow_succ',mul_assoc] at hit
      exact Nat.succ_lt_succ (ih (Nat.succ_pos _) (hit.transfer (Pipe.congruent _ (cut_zero _ _ _ _))))

private theorem zeros {D : Int} (k : Nat) (endAt : Pipe) :
    SameLine ((Pipe.read (List.replicate k 0) endAt).act (ray ink (P^k*D) B))
      (endAt.act (ray ink D B)) := by
  induction k with
  | zero => simp only [List.replicate_zero,Pipe.read,pow_zero,one_mul]; exact .refl _
  | succ k ih =>
    rw [List.replicate_succ,Pipe.read,pow_succ',mul_assoc]
    exact Pipe.follow (cut_zero _ _ _ _) ih

private theorem nextStripe (pf : 4<f) (pj : 7≤j) (unit : ¬P ∣ B) :
    Window (wire stripe ink (x f-x j-y f j) B) [ink,0] := by
  have h : P^3 ∣ x f-x j-y f j := by
    have a : P^3 ∣ x f := dvd_mul_of_dvd_right (pow_dvd_pow P (by omega : 3≤f)) _
    have b : P^3 ∣ x j := dvd_mul_of_dvd_right (pow_dvd_pow P (by omega : 3≤j)) _
    exact dvd_sub (dvd_sub a b) (dvd_mul_of_dvd_right b _)
  obtain ⟨a,eq⟩ := h
  rw [eq, show P^3*a=P*(P*(P*a)) by ring]
  exact (stripes unit ink (dvd_mul_right _ _)).initial

theorem projectTwo (pf : 0 < f) (pj : 7 ≤ j) :
    t.run ((Key.twins.rest t.board).act (ray ink (pivot f j) (baseThree f j))) ⤳
      check (f=j) (check (4 ∣ f+j) (t.paid .two (f+j))) := by
  have pos : 0 < j := by omega
  let W := x f-x j-y f j
  let B := 1-x f*x j
  let D := 3*B+3*W
  have unit : ¬P ∣ baseThree f j := by
    simp (disch := omega) [baseThree, mod_zero, x, y, zero_pow, one_live]
  have clear : ¬P ∣ B := by simp (disch := omega) [B,x,mod_zero,zero_pow,one_live]
  have eq : pivot f j=P^f*D := by unfold pivot D B W y x; ring
  have stamp : P ∣ D-3*baseThree f j := by
    simp (disch := omega) [D,B,W,baseThree,x,y,mod_zero,zero_pow]
  by_cases long : 4 < f
  · have ff : P^4*(P^(f-4)*D)=pivot f j := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le long.le, eq]
    have scan : SameLine ((Key.twins.rest t.board).act (ray ink (pivot f j) (baseThree f j)))
        (wire stripe (9*C) (P^(f-4)*D) B) := by
      rw [← ff]
      refine (zeros (D := P^(f-4)*D) 4 (Key.twins.action t.board)).trans ?_
      have cost : baseThree f j + P^4*(P^(f-4)*D) = B := by
        rw [ff]; unfold baseThree pivot B; ring
      rw [← cost]
      exact Pipe.port_act (by decide) (by decide) _ _
    refine (t.reader.same scan).thenDo ?_
    have low : P ∣ 3*W := by simp (disch := omega) [mod_zero,W,x,y,zero_pow]
    by_cases even : 2 ∣ f
    · have step := crossDigit (s := 9*C) (q := gap) (d := 3)
        (z := ink) (r := stripe) clear low (by decide)
      have gain : wire stripe (9*C) (3*W) B=wire stripe ink W B := by
        unfold wire ink; congr 1; ring
      have next := nextStripe long pj clear
      have trail : Window (wire gap (9*C) (P*D) B) [ink,ink,0] := step.window (gain.symm ▸ next)
      have line := t.evenScan clear trail (by rfl) (by omega : 0<f-4) (by omega)
      rw [gain] at step
      exact line.thenDo ((t.onlySpin _ _ (by rfl) step next).thenDo (t.pairTest pf pos even))
    · have miss := t.oddMiss (s := 9*C) (D := D) (d := 3) clear
        (by simpa [D] using low) (by decide) (by decide) (by omega : (f-4)%2=1)
      exact miss.reject fun h => by have := h.1; have := h.2.1; omega
  · rw [failed (by omega : f ≠ j)]
    refine ⟨fun _ h => long ?_,False.elim⟩
    rw [eq] at h
    exact t.enough (k := 4) (endAt := Key.twins.action t.board) unit stamp pf h

end Planar.Sieve.Test
