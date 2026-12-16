import MatrixMortality.ReturnReset

/-!
# The two equations at a gate

Double the entire gate window before the integer comparison. The last
coefficient then detects a quarter in the reflection parameter.
-/

namespace MatrixMortality.ReturnHinge

open ReturnSpelling

variable {q x y : ℚ} {s : Place q} {g : Dial q} {n m B N : ℕ} {p : Jet} {e h j : ℤ}

/-- Twice the gate word. -/
def gateJet (e h j : ℤ) : Jet := fun i =>
  turn e * match i with
    | 2 | 4 | 6 => -2
    | 8 => 2*(-1-h-e)
    | 9 => 2*(1-e)-j
    | _ => 2

theorem gateJet.bound (a : Dial.Face s x h j) (he : e.natAbs ≤ N) (i : ℕ) :
    (gateJet e h j i).natAbs ≤ 2*N+10 := by
  have one := a.high
  have two := a.low
  unfold gateJet
  rw [Int.natAbs_mul,turn_abs,one_mul]
  split <;> omega

theorem Dial.Face.print (f : g.Fit s) (a : g.Armed s) (d : Dial.Face s x h j) (e : ℤ) :
    Reads s 10 (2*(g.v^e*g.device.jump (g.t+g.d*x))) (ink q 10 (gateJet e h j)) := by
  let z := g.device.jump (g.t+g.d*x)
  let t := turn e*e
  have face := d.jump f a
  have two : Reads s 10 2 2 := Reads.exact_of (by simp)
  have lead : Reads s 2 z (1+q) := by
    let low := series q [-1,1,-1,1,-1,1]
    have digits : low ∈ s.ring := (series_signs (s := s)
      (xs := [-1,1,-1,1,-1,1]) (by simp [Sign])).integral
    have half : (j:ℚ)/2 ∈ s.ring := by
      rw [div_eq_mul_inv]; exact s.ring.mul_mem (s.cast _) s.half
    have y := s.ring.sub_mem (s.ring.neg_mem s.ring.one_mem) (s.cast h)
    have u := s.ring.mul_mem (s.ring.pow_mem s.small 6) y
    have v := s.ring.mul_mem (s.ring.pow_mem s.small 7) (s.ring.sub_mem s.ring.one_mem half)
    refine face.coarsen (by decide)
      ⟨s.ring.add_mem s.ring.one_mem s.small,_,s.ring.add_mem (s.ring.add_mem digits u) v,?_⟩
    simp only [low,series]
    ring
  have l := (Reads.exact_of (s.cast (turn e))).mul face
  have r := ((Reads.exact_of (s.cast t)).mul lead).shift 8
  have row := ((a.power f e).mul (Reads.exact_of face.integral))
  have eq : swing q e*z = turn e*z-q^8*(t*z) := by rw [swing]; ring
  have line := two.mul (row.trans (by rw [eq]; exact l.sub r))
  refine line.alter ?_
  norm_num [ink,skip,gateJet,series,t]
  ring

/-- Agreement on the forced initial signs and the degree-eight equation. -/
structure Seen (p : Jet) (e h : ℤ) : Prop where
  /-- Parity of the exponent. -/
  parity : p 0 = turn e
  /-- The exceptional prefix is not an arbitrary eight-sign word. -/
  signs : p 1 = p 0 ∧ p 2 = -p 0 ∧ p 3 = p 0 ∧ p 4 = -p 0 ∧
    p 5 = p 0 ∧ p 6 = -p 0 ∧ p 7 = p 0
  /-- The constant term determines the exponent. -/
  equation : e = -1-h-p 0*p 8

private theorem seen_of_eq (agree : ∀ i < 9, 2*p i = gateJet e h j i) : Seen p e h := by
  have par : p 0 = turn e := by
    have eq : 2*p 0 = turn e*2 := agree 0 (by decide)
    omega
  have pos {i : ℕ} (u : 2*p i = turn e*2) : p i = p 0 := by omega
  have neg {i : ℕ} (u : 2*p i = turn e*(-2)) : p i = -p 0 := by omega
  refine ⟨par,⟨pos (agree 1 (by decide)),neg (agree 2 (by decide)),
    pos (agree 3 (by decide)),neg (agree 4 (by decide)),pos (agree 5 (by decide)),
    neg (agree 6 (by decide)),pos (agree 7 (by decide))⟩,?_⟩
  have eq : 2*p 8 = turn e*(2*(-1-h-e)) := agree 8 (by decide)
  rw [par]
  refine mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide) ?_
  linear_combination turn e*eq - 2*(1+h+e)*turn_sq e

theorem Credit.gate (c : Credit g s N B) (f : g.Fit s) (a : g.Gate s n x)
    (film : Film s B m (g.v^e*g.device.jump (g.t+g.d*x)) p) (depth : 9 ≤ m)
    (floor : -34 ≤ e) (size : 1/2 ≤ |g.v^e*g.device.jump (g.t+g.d*x)|) :
    ∃ h j, Dial.Face s x h j ∧ Seen p e h ∧ (10 ≤ m → 2*(1-e-p 0*p 9) = j) := by
  obtain ⟨h,j,face⟩ := a.face f
  have lim := c.bound f (.gate a) floor size
  have test := face.print f c.armed e
  have doubled := film.scale (show (2:ℤ).natAbs ≤ 2 by decide)
  rw [Int.cast_ofNat] at doubled
  have cap (i : ℕ) (hi : i < m) : (2*p i-gateJet e h j i).natAbs < 4*(N+B+10) := by
    have l := doubled.bound i hi
    have u := gateJet.bound face lim i
    omega
  have nine : Reads s 9 (2*(g.v^e*g.device.jump (g.t+g.d*x))) (ink q 9 (gateJet e h j)) := by
    have mem := s.cast (gateJet e h j 9)
    refine test.coarsen (by decide) ⟨ink_mem s _ _,_,mem,?_⟩
    norm_num [ink,skip]
    ring
  have line := seen_of_eq (doubled.identify f.sign.ne depth nine
    (fun i hi => cap _ (hi.trans_le depth)) c.exact)
  refine ⟨h,j,face,line,?_⟩
  intro ten
  have eq : 2*p 9 = turn e*(2*(1-e)-j) := doubled.identify f.sign.ne ten test
    (fun i hi => cap _ (hi.trans_le ten)) c.exact 9 (by decide)
  rw [line.parity]
  linear_combination -(turn e)*eq - (2*(1-e)-j)*turn_sq e

end MatrixMortality.ReturnHinge
