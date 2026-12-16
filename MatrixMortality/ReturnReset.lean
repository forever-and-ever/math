import MatrixMortality.ReturnInk

/-!
# The reset equation

Eight signs in the next suffix determine the first eight places after
the constant term, apart from the perturbation in place eight.
-/

namespace MatrixMortality.ReturnHinge

open ReturnSpelling

variable {q x y : ℚ} {s : Place q} {g : Dial q} {n B N : ℕ} {p : Jet} {e : ℤ}

/-- Prefix obtained by prepending a reset. -/
def resetJet (e : ℤ) (r : Jet) : Jet := fun i =>
  if i = 0 then turn e else if i = 8 then r 7-turn e*e else r (i-1)

theorem dial_reset (f : g.Fit s) (a : g.Armed s) (h : g.Trail s n y) (e : ℤ) :
    ∃ r : Jet, (∀ j < 8, (r j).natAbs = 1) ∧
      Reads s 9 (g.v^e*(1+g.device.u*y)) (ink q 9 (resetJet e r)) := by
  have sig := a.signs f (e-1) (h.inside f.window).2
  obtain ⟨r,hr,k⟩ := sig.print
  have read := (a.power f e).lower (show 9 ≤ 10 by decide)
  have eval : ink q 9 (resetJet e r) = swing q e+q*ink q 8 r := by
    norm_num [ink,resetJet,skip,swing]
    ring
  have eq : g.v^e*(1+g.device.u*y) = g.v^e+q*(g.v^(e-1)*y) := by
    rw [f.slope,zpow_sub₀ f.vneg.ne,zpow_one,Dial.u]
    ring
  refine ⟨r,hr,?_⟩
  rw [eval,eq]
  simpa only [pow_one] using read.add (k.shift 1)

theorem resetJet.bound {r : Jet} (hr : ∀ j < 8, (r j).natAbs = 1)
    (he : e.natAbs ≤ N) (j : ℕ) (hj : j < 9) :
    (resetJet e r j).natAbs ≤ N+1 := by
  have c : (turn e*e).natAbs ≤ N := by rw [Int.natAbs_mul,turn_abs,one_mul]; exact he
  unfold resetJet
  split
  · rw [turn_abs]
    omega
  · split
    · have := hr 7 (by decide)
      omega
    · rw [hr _ (by omega)]
      omega

theorem Credit.reset (c : Credit g s N B) (f : g.Fit s) (h : g.Trail s n y)
    {m : ℕ} (film : Film s B m (g.v^e*(1+g.device.u*y)) p) (depth : 9 ≤ m)
    (floor : -34 ≤ e) (size : 1/2 ≤ |g.v^e*(1+g.device.u*y)|) :
    p 0 = turn e ∧ (e+p 0*p 8 = -1 ∨ e+p 0*p 8 = 1) := by
  have lim := c.bound f (.reset h) floor size
  obtain ⟨r,hr,eq⟩ := dial_reset f c.armed h e
  have cap (i : ℕ) (hi : i < 9) : (p i-resetJet e r i).natAbs < 4*(N+B+10) := by
    have l := film.bound i (hi.trans_le depth)
    have u := resetJet.bound hr lim i hi
    omega
  have agree := film.identify f.sign.ne depth eq cap c.exact
  have a : p 0 = turn e := agree 0 (by decide)
  have b : p 8 = r 7-turn e*e := agree 8 (by decide)
  have abs : (turn e*r 7).natAbs = 1 := by rw [Int.natAbs_mul,turn_abs,hr 7 (by decide)]
  have line : e+p 0*p 8 = turn e*r 7 := by
    rw [a,b,mul_sub,← mul_assoc,turn_sq,one_mul]
    ring
  exact ⟨a,by omega⟩

end MatrixMortality.ReturnHinge
