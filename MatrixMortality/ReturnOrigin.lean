import MatrixMortality.ReturnMargin

/-!
# Local coefficients at the digit origin

Only eight places of the origin are inspected to protect the pole.
In particular the unbounded portion of the write circuit is not unfolded.
-/

namespace MatrixMortality.ReturnHinge.Dial.Fit

variable {q : ℚ} {s : Place q} {g : Dial q}

theorem localV (f : g.Fit s) : Reads s 8 g.v (-1) :=
  ⟨by simp,_,f.maskAt,rfl⟩

theorem localH (f : g.Fit s) : Reads s 2 g.h q := by
  have inv := (f.localV.pow 2).inv (by decide) (by norm_num) (by simp)
  have h : g.h=q^1*(g.v^2)⁻¹ := by
    have v := f.vneg.ne
    rw [pow_one,Dial.h,u]
    field_simp
  rw [h]
  exact ((inv.shift 1).lower (by decide)).alter (by ring)

theorem localD (f : g.Fit s) : Reads s 8 g.d (q^6*2) := by
  have v := f.localV.lower (show 2 ≤ 8 by decide)
  have gain := (((v.pow 2).sub v).mul f.gainAt).shift 6
  rw [d,mul_assoc]
  exact gain.alter (by ring)

private theorem periodic (f : g.Fit s) :
    Reads s 8 (g.v^6*g.zero) (series q [1,-1,1,-1,1,-1,1,1]) := by
  have a := f.localV
  have b := Reads.scale (s := s) (n := 8)
  have x := (a.pow 6).add (b.mul (a.pow 5))
  have y := (x.add ((b.pow 2).mul (a.pow 4))).add ((b.pow 3).mul (a.pow 3))
  have z := ((y.add ((b.pow 4).mul (a.pow 2))).add ((b.pow 5).mul a)).add
    ((b.pow 6).mul (a.pow 2))
  have ht : Reads s 1 (1-q^7) 1 := by
    have low := (Reads.tail (s := s) 7).lower (show 1 ≤ 7 by decide)
    exact (Reads.one.sub low).alter (by ring)
  have target := series_signs (s := s)
    (xs := [1,-1,1,-1,1,-1,1,1]) (by simp [Sign])
  have ref := series_signs (s := s) (xs := [-1,1,-1,1,-1,1,1]) (by simp [Sign])
  have product := (Reads.one.sub (b.pow 7)).mul (Reads.exact_of target.integral)
  have eq : Reads s 8 ((1-q^7)*(g.v^6*g.zero))
      ((1-q^7)*series q [1,-1,1,-1,1,-1,1,1]) := by
    rw [f.baseline]
    exact z.trans ⟨product.ref,_,ref.integral,by simp only [series]; ring⟩
  have quot := eq.div (Reads.one.sub (b.pow 7)) (by decide) ht.unit.1 ht.unit.2
  simpa only [mul_div_cancel_left₀ _ ht.unit.1] using quot

theorem localT (f : g.Fit s) :
    Reads s 8 g.t (series q [1,-1,1,-1,1,-1,1,1]) := by
  have term := (Reads.tail (s := s) 6).mul
    (Reads.exact_of ((f.localV.pow 2).sub f.localV).integral)
  have z := (term.alter (zero_mul _)).vanish f.baseAt
  rw [f.center_formula]
  exact (f.periodic.sub z).alter (by ring)

theorem mouth (f : g.Fit s) : Mouth s g.t g.d := ⟨f.localT,f.localD⟩

theorem unitT (f : g.Fit s) : Reads s 1 g.t 1 := by
  have tail := series_signs (s := s) (xs := [-1,1,-1,1,-1,1,1]) (by simp [Sign])
  exact f.localT.coarsen (by decide) ⟨s.ring.one_mem,_,tail.integral,by rw [series,pow_one]⟩

theorem tinyD (f : g.Fit s) : Reads s 1 g.d 0 :=
  f.localD.coarsen (by decide) ⟨s.ring.zero_mem,q^5*2,
    s.ring.mul_mem (s.ring.pow_mem s.small 5) (by simp),by ring⟩

theorem tinyH (f : g.Fit s) : Reads s 1 g.h 0 :=
  f.localH.coarsen (by decide) ⟨s.ring.zero_mem,1,s.ring.one_mem,by ring⟩

end MatrixMortality.ReturnHinge.Dial.Fit
