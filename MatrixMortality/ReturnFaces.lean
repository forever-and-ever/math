import MatrixMortality.ReturnRuns

/-!
# The exceptional signatures

Use two times the constant term and four times the linear term. A
reflection with constant one half can have a quarter in degree one;
it must not be rounded before comparison with a digit.
-/

namespace MatrixMortality.ReturnHinge.Dial

variable {q x : ℚ} {g : Dial q} {s : Place q} {n : ℕ} {h j : ℤ}

/-- The two low coefficients at a gate. -/
structure Face (s : Place q) (x : ℚ) (h j : ℤ) : Prop where
  /-- Twice the constant. -/
  high : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 4
  /-- Four times the next coefficient. -/
  low : j = 0 ∨ (h = 0 ∨ h = 2) ∧ j = 4 ∨ h = 1 ∧ j = 1
  /-- Simultaneous realization. -/
  read : Reads s 2 x (h/2+q*(j/4))

theorem Face.integral (a : Face s x h j) : x ∈ s.ring := a.read.integral

theorem Face.leading (a : Face s x h j) : Reads s 1 x (h/2) := by
  have half : (h:ℚ)/2 ∈ s.ring := by
    rw [div_eq_mul_inv]; exact s.ring.mul_mem (by simp) s.half
  have fourth : (j:ℚ)/4 ∈ s.ring := by
    have mem := s.ring.mul_mem (show (j:ℚ) ∈ s.ring by simp) (s.ring.mul_mem s.half s.half)
    convert mem using 1
    ring
  exact a.read.coarsen (by decide) ⟨half,_,fourth,by ring⟩

theorem reflect_face (f : g.Fit s) {z : ℚ} (nz : z ≠ 0)
    (tail : g.Trail s n (g.t+g.d*(1-1/z))) :
    ∃ h j, h ≠ 4 ∧ Face s (1+(g.device.delta-z)) h j := by
  have d := f.tuned.offset.lower (show 2 ≤ 8 by decide)
  have near := f.mouth.near f.sign.ne (tail.inside f.window).2
  have loc : Near s z := by
    have eq : g.d/(g.t+g.d-(g.t+g.d*(1-1/z)))=z := by
      rw [div_eq_iff (by
        rw [show g.t+g.d-(g.t+g.d*(1-1/z))=g.d/z by ring]
        exact div_ne_zero f.dpos.ne' nz)]
      field_simp
      ring
    exact eq ▸ near
  rcases loc with e|e|e|e|e|e
  · exact ⟨2,0,by decide,by decide,by decide,(Reads.one.add (d.sub e)).alter (by push_cast; ring)⟩
  · exact ⟨2,4,by decide,by decide,by decide,(Reads.one.add (d.sub e)).alter (by push_cast; ring)⟩
  · exact ⟨0,0,by decide,by decide,by decide,(Reads.one.add (d.sub e)).alter (by push_cast; ring)⟩
  · exact ⟨0,4,by decide,by decide,by decide,(Reads.one.add (d.sub e)).alter (by push_cast; ring)⟩
  · exact ⟨1,0,by decide,by decide,by decide,(Reads.one.add (d.sub e)).alter (by push_cast; ring)⟩
  · exact ⟨1,1,by decide,by decide,by decide,(Reads.one.add (d.sub e)).alter (by push_cast; ring)⟩

theorem Gate.face (f : g.Fit s) (a : g.Gate s n x) : ∃ h j, Face s x h j := by
  cases a with
  | stop =>
    have e := Reads.one.sub (f.tuned.edgeInv.lower (show 2 ≤ 8 by decide))
    rw [one_div]
    exact ⟨4,0,by decide,by decide,e.alter (by norm_num)⟩
  | late _ _ fault _ =>
    have e := Reads.one.add (fault.hidden.lower (show 2 ≤ 6 by decide))
    exact ⟨2,0,by decide,by decide,e.alter (by norm_num)⟩
  | reflect nz tail =>
    obtain ⟨h,j,_,face⟩ := reflect_face f nz tail
    exact ⟨h,j,face⟩

/-- Leading condition on the programmable perturbation. -/
def Armed (g : Dial q) (s : Place q) := Reads s 2 g.mask 1

theorem Armed.toggle (a : g.Armed s) :
    Reads s 10 g.v (-1+q^8) :=
  (Reads.one.neg.add (Reads.shift a 8)).alter (by ring)

theorem Armed.diagonal (a : g.Armed s) :
    Reads s 10 g.h (q+2*q^9) := by
  have u : Reads s 1 (g.v^2) 1 := by
    have w := Reads.one.neg.add ((Reads.tail (s := s) 8).lower (show 1 ≤ 8 by decide))
    exact ((a.toggle.lower (by decide)).trans w).pow 2 |>.alter (by norm_num)
  have p : Reads s 10 (g.v^2*(q+2*q^9)) q := by
    have b := (Reads.scale (s := s) (n := 10)).pow 9
    have term := (a.toggle.pow 2).mul (Reads.scale.add
      ((Reads.one.add Reads.one).mul b))
    have large := s.ring.add_mem (s.ring.mul_mem (show (-3:ℚ) ∈ s.ring by simp)
      (s.ring.pow_mem s.small 7)) (s.ring.mul_mem (show (2:ℚ) ∈ s.ring by simp)
      (s.ring.pow_mem s.small 15))
    rw [show (2:ℚ)=1+1 by norm_num]
    exact term.trans ⟨s.small,_,large,by ring⟩
  have k := p.symm.div (Reads.exact_of u.integral) (by decide) u.unit.1 u.unit.2
  have line : g.h = q/g.v^2 := by unfold h Dial.u; ring
  rw [line]
  simpa only [mul_div_cancel_left₀ _ u.unit.1] using k

/-- The first ten coefficients before the signed power is restored. -/
theorem Face.jump (f : g.Fit s) (a : g.Armed s) (d : Face s x h j) :
    Reads s 10 (g.device.jump (g.t+g.d*x))
      (series q [1,1,-1,1,-1,1,-1,1]+q^8*(-1-h)+q^9*(1-j/2)) := by
  have mult := (f.localD.mul (Reads.exact_of d.read.integral))
  have high : Reads s 8 (g.d*x) (q^6*2*(h/2+q*(j/4))) := by
    have rest := (Reads.exact_of (show (2:ℚ) ∈ s.ring by simp) |>.mul d.read).shift 6
    exact mult.trans (by simpa only [← mul_assoc] using rest)
  have line : g.h^2*g.v = q^2/g.v^3 := by
    have ne := f.vneg.ne
    unfold Dial.h Dial.u
    field_simp

  have own := (f.localV.pow 3).inv (by decide) (by norm_num) (by norm_num)
  have z' := (own.mul (f.localT.add high)).shift 2
  change Reads s 10 (1+g.h+g.h^2*g.v*(g.t+g.d*x)) _
  rw [line,div_eq_mul_inv,mul_assoc]
  exact ((Reads.one.add a.diagonal).add z').alter (by simp only [series]; ring)

end MatrixMortality.ReturnHinge.Dial
