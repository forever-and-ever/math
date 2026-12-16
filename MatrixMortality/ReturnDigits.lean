import MatrixMortality.ReturnStripe

/-!
# The five inspected digits

The remaining data are unrestricted except for a real bound and local
integrality. No finite alphabet for the complete expansion is assumed.
-/

namespace MatrixMortality.ReturnHinge

open ReturnSpelling

/-- A finite list of digits followed by an arbitrary quotient. -/
def pack (q : ℚ) : List ℤ → ℚ → ℚ
  | [], y => y
  | d::ds, y => d+q^7*pack q ds y

/-- Size conditions on the inspected part and its first uninspected quotient. -/
structure Bounded {q : ℚ} (s : Place q) (D : ℕ) (ds : List ℤ) (y : ℚ) : Prop where
  /-- Digit cap. -/
  digits : ∀ d ∈ ds, d.natAbs ≤ D
  /-- Local tail condition. -/
  integral : y ∈ s.ring
  /-- Real tail condition. -/
  size : |y| ≤ D

variable {q x y : ℚ} {s : Place q} {g : Dial q} {T B D k N : ℕ} {p : Jet}
  {d : ℤ} {ds : List ℤ}

theorem Bounded.tail (a : Bounded s D (d::ds) y) : Bounded s D ds y :=
  ⟨fun e h => a.digits e (List.mem_cons_of_mem _ h),a.integral,a.size⟩

theorem Bounded.pack (a : Bounded s D ds y) : ReturnHinge.pack q ds y ∈ s.ring := by
  induction ds with
  | nil => exact a.integral
  | cons d ds ih =>
    exact s.ring.add_mem (s.cast d) (s.ring.mul_mem (s.ring.pow_mem s.small 7) (ih a.tail))

/-- Increment divided by the sixth power. -/
def contrast (g : Dial q) := g.v^(-5:ℤ)-g.v^(-4:ℤ)

theorem contrast_eq (f : g.Fit s) : g.step = q^6*contrast g := by
  have v := f.vneg.ne
  norm_num [contrast,Dial.step,Dial.u,zpow_neg]
  field_simp

theorem Tape.contrast (a : Tape g s T) (f : g.Fit s) :
    Film s (2*reel T 5) 37 (ReturnHinge.contrast g)
      (fun i => power (-5) i-power (-4) i) := by
  rw [two_mul]
  exact (a.power_film f (show (-5:ℤ).natAbs ≤ 5 by decide)).sub
    (a.power_film f (show (-4:ℤ).natAbs ≤ 5 by decide))

private theorem imprint (f : g.Fit s) (a : Tape g s T) (b : Bounded s D ds y)
    (h : Film s B 37 x p) (len : 37 ≤ k+7*ds.length) :
    Film s (B+ds.length*(2*(D*(2*reel T 5)))+2*(48*D)) 37
      (x+q^k*contrast g*pack q ds y) (paint k p ds) := by
  induction ds generalizing B k p x with
  | nil =>
    have mul : Cap (contrast g) 48 := by
      simp only [contrast,zpow_neg,zpow_ofNat,← inv_pow]
      exact ((f.inverse.pow 5).sub (f.inverse.pow 4)).relax (show (2:ℚ)^5+2^4 ≤ 48 by norm_num)
    have high := Film.error (k := k) (B := 48*D)
      (s.ring.mul_mem (a.contrast f).integral b.integral)
      (by push_cast; exact mul.mul b.size) f.small (show 37 ≤ k by simpa using len)
    rw [mul_assoc]
    simpa [paint,pack] using (h.add high)
  | cons d ds ih =>
    have digit := ((a.contrast f).scale (b.digits d (by simp))).shift
      f.small k (show 37 ≤ k+37 by omega)
    have first : Film s (B+2*(D*(2*reel T 5))) 37 (x+q^k*(d*contrast g))
        (ReturnSpelling.digit p k d) := by
      refine (h.add digit).change ?_
      intro j _
      rfl
    have line := ih b.tail first (show 37 ≤ k+7+7*ds.length by
      rw [List.length_cons] at len
      omega)
    rw [pack,paint,List.length_cons,Nat.succ_mul]
    rw [show x+q^k*contrast g*(d+q^7*pack q ds y) =
      x+q^k*(d*contrast g)+q^(k+7)*contrast g*pack q ds y by rw [pow_add]; ring]
    exact line.relax (by omega)

/-- Joint error budget at the start of a five-digit read. -/
def initial (T D : ℕ) := ground T + 5*(2*(D*(2*reel T 5)))+2*(48*D)

theorem Tape.data (a : Tape g s T) (f : g.Fit s) (b : Bounded s D ds y)
    (len : ds.length = 5) :
    Film s (initial T D) 37 (g.data (pack q ds y)) (paint 6 origin ds) := by
  rw [Dial.data,contrast_eq f]
  have v := imprint (k := 6) f a b (a.zero f) (by omega)
  rw [len] at v
  exact v

/-- The positions in the finite census exhaust unrestricted successful paths. -/
theorem Ready.census (a : Ready g s T N (initial T D) 29)
    (size : Bounded s D (d::ds) y) (len : ds.length = 4) (safe : Safe d ds)
    {n m : ℕ} (start : m ≤ 6) (path : g.Trail s n (g.v^m*g.data (pack q (d::ds) y))) :
    (d = 0 ∨ d = 1) ∧ Verdict g s (n-m) (g.data (pack q (d::ds) y)) (d::ds) := by
  obtain ⟨e,le,tail⟩ := Dial.enter a.fit path
  have run : g.Run s (n-m) (-6) (g.data (pack q (d::ds) y)) := ⟨e,by omega,tail⟩
  exact Route.census len safe
    (a.read (a.tape.data a.fit size (by simp [len])) le_rfl (by decide) run)

end MatrixMortality.ReturnHinge
