import MatrixMortality.ReturnSigns

/-!
# Local neighborhoods of the inverse distance

The first five signs agree, or the distance has order at most four.
In the agreement case, scaling out the common prefix reduces the
entire test to three signs.
-/

namespace MatrixMortality.ReturnHinge

variable {q t d z x : ℚ} {s : Place q}

/-- The local input data of the reflection. -/
structure Mouth (s : Place q) (t d : ℚ) : Prop where
  /-- Eight signed coefficients of the center. -/
  origin : Reads s 8 t (series q [1,-1,1,-1,1,-1,1,1])
  /-- The width is twice the sixth power to the indicated precision. -/
  gain : Reads s 8 d (q^6*2)

/-- All allowed inverse distances to the pole. -/
def Near (s : Place q) (x : ℚ) : Prop :=
  Reads s 2 x 0 ∨ Reads s 2 x (-q) ∨ Reads s 2 x 1 ∨ Reads s 2 x (1-q) ∨
    Reads s 2 x (1/2) ∨ Reads s 2 x (1/2-q/4)

theorem Near.integral (h : Near s x) : x ∈ s.ring := by
  rcases h with h|h|h|h|h|h <;> exact h.integral

namespace Mouth

private theorem apart {m : ℕ} {a b : ℚ} (hq : q ≠ 0) (u : Mouth s t d)
    (hm : m ≤ 5) (hb : b = 2 ∨ b = -2)
    (dist : Reads s (m+1) a (q^m*b)) :
    Reads s (6-m+1) (d/a) (q^(6-m)*(2/b)) := by
  have mem : b ∈ s.ring := by rcases hb with rfl|rfl <;> simp
  have inv : b⁻¹ ∈ s.ring := by
    rcases hb with rfl|rfl
    · exact s.half
    · simpa only [inv_neg] using s.ring.neg_mem s.half
  obtain ⟨l,rfl,den⟩ := dist.factor (m := 1) (n := m) mem
  obtain ⟨r,eq,num⟩ := u.gain.factor (m := 2) (n := 6) (by simp)
  have shift : q^6*r/(q^m*l) = q^(6-m)*(r/l) := by
    rw [show q^6=q^(6-m)*q^m by rw [← pow_add,Nat.sub_add_cancel (by omega)],
        mul_assoc,mul_div_assoc]
    rw [mul_div_mul_left _ _ (pow_ne_zero m hq)]
  rw [eq,shift]
  have nz : b ≠ 0 := by rcases hb with rfl|rfl <;> norm_num
  exact ((num.lower (by decide)).div den le_rfl nz inv).shift _

private theorem far (hq : q ≠ 0) (u : Mouth s t d)
    (h : Clash s 5 (series q [1,-1,1,-1,1]-z)) : Reads s 2 (d/(t+d-z)) 0 := by
  obtain ⟨m,hm,b,hb,hz⟩ := h
  have lead : Reads s 5 (t+d) (series q [1,-1,1,-1,1]) := by
    refine (u.origin.add u.gain).coarsen (by decide) ?_
    have w : -1+3*q+q^2 ∈ s.ring := s.ring.add_mem
      (s.ring.add_mem (by simp) (s.ring.mul_mem (by simp) s.small)) (s.ring.pow_mem s.small 2)
    exact ⟨series_mem (by simp),_,w,by simp only [series]; ring⟩
  have zz := s.ring.sub_mem lead.ref hz.integral
  have inz : z ∈ s.ring := by simpa only [sub_sub_cancel] using zz
  have dist := (lead.sub (Reads.exact_of inz)).coarsen hm hz
  have low : Reads s (6-m) (q^(6-m)*(2/b)) 0 := by
    have coef : 2/b ∈ s.ring := by
      rcases hb with rfl|rfl
      · norm_num
      · norm_num
    exact ⟨s.ring.zero_mem,_,coef,by ring⟩
  exact (apart hq u hm.le hb dist).coarsen (by omega) (low.lower (by omega))

private theorem throughSeven (hq : q ≠ 0) (u : Mouth s t d)
    {a b : ℚ} (ha : a ∈ s.ring) (hn : a ≠ 0) (hi : a⁻¹ ∈ s.ring) (hb : b ∈ s.ring)
    (dist : Reads s 8 (t+d-z) (q^6*(a+q*b))) :
    Reads s 2 (d/(t+d-z)) (2*a⁻¹-q*b*(2*a⁻¹^2)) := by
  obtain ⟨l,eq,den⟩ := dist.factor (m := 2) (n := 6)
    (s.ring.add_mem ha (s.ring.mul_mem s.small hb))
  obtain ⟨r,line,num⟩ := u.gain.factor (m := 2) (n := 6) (by simp)
  have base : Reads s 1 l a := den.coarsen (by decide) ⟨ha,b,hb,by ring⟩
  have inv := base.inv le_rfl hn hi
  have nz : l ≠ 0 := left_ne_zero_of_mul
    ((base.mul (Reads.exact_of hi)).alter (mul_inv_cancel₀ hn)).unit.1
  rw [eq,line,mul_div_mul_left _ _ (pow_ne_zero 6 hq)]
  have two : (2 : ℚ) ∈ s.ring := by simp
  have val := s.ring.mul_mem two (s.ring.pow_mem hi 2)
  have ref := s.ring.sub_mem (s.ring.mul_mem two hi)
    (s.ring.mul_mem (s.ring.mul_mem s.small hb) val)
  have prod : Reads s 2 ((2*a⁻¹-q*b*(2*a⁻¹^2))*l) 2 := by
    refine ((Reads.exact_of ref).mul den).trans ⟨two,_,
      s.ring.neg_mem (s.ring.mul_mem (s.ring.pow_mem hb 2) val),?_⟩
    field_simp
    ring
  have quotient := (num.trans prod.symm).div (Reads.exact_of den.integral)
    (by decide) nz inv.integral
  simpa only [mul_div_cancel_right₀ _ nz] using quotient

private theorem close (hq : q ≠ 0) (u : Mouth s t d) (h : Signs s 3 x)
    (hz : z = series q [1,-1,1,-1,1]+q^5*x) : Near s (d/(t+d-z)) := by
  obtain ⟨a,v,sa,hv,rfl⟩ := h.split
  obtain ⟨b,y,sb,hy,rfl⟩ := hv.split
  obtain ⟨c,w,sc,hw,rfl⟩ := hy.split
  have ref : series q [1,-1,1,-1,1]+q^5*(a+q*(b+q*(c+q*w))) ∈ s.ring :=
    s.ring.add_mem (series_mem (by simp)) (s.ring.mul_mem (s.ring.pow_mem s.small 5)
      h.integral)
  have atZero : Reads s 8 z (series q [1,-1,1,-1,1]+q^5*(a+q*(b+q*(c+q*w)))) := by
    rw [hz]
    exact Reads.exact_of ref
  have window := (u.origin.add u.gain).sub atZero
  rcases sa with rfl|rfl
  · have mem := s.ring.sub_mem (show (3:ℚ) ∈ s.ring by simp)
      (s.ring.add_mem sb.mem (s.ring.neg_mem (s.ring.mul_mem s.small
        (s.ring.sub_mem s.ring.one_mem (s.ring.add_mem sc.mem
          (s.ring.mul_mem s.small hw.integral))))))
    have dist : Reads s 6 (t+d-z) (q^5*(-2)) :=
      window.coarsen (by decide) ⟨s.ring.mul_mem (s.ring.pow_mem s.small 5) (by simp),
          _,mem,by simp only [series]; ring⟩
    exact .inr (.inl ((apart hq u (by decide) (.inr rfl) dist).alter (by norm_num)))
  · have mem := s.ring.sub_mem s.ring.one_mem sc.mem
    have dist : Reads s 8 (t+d-z) (q^6*(3-b+q*(1-c))) := by
      refine window.trans ⟨?_,_,s.ring.neg_mem hw.integral,by simp only [series]; ring⟩
      exact s.ring.mul_mem (s.ring.pow_mem s.small 6)
        (s.ring.add_mem (s.ring.sub_mem (by simp) sb.mem) (s.ring.mul_mem s.small mem))
    refine .inr (.inr ?_)
    rcases sb with rfl|rfl
    · have e : (3:ℚ)-1=2 := by norm_num
      have test := throughSeven hq u (by rw [e]; simp) (by norm_num)
        (by rw [e]; exact s.half) mem dist
      rcases sc with rfl|rfl
      · exact .inl (test.alter (by ring))
      · exact .inr (.inl (test.alter (by ring)))
    · have inv : (4:ℚ)⁻¹ ∈ s.ring :=
        (show (2:ℚ)⁻¹*2⁻¹=(4:ℚ)⁻¹ by norm_num) ▸ s.ring.mul_mem s.half s.half
      have e : (3:ℚ)- -1=4 := by norm_num
      have test := throughSeven hq u (by rw [e]; simp) (by norm_num)
        (by rw [e]; exact inv) mem dist
      rcases sc with rfl|rfl
      · exact .inr (.inr (.inl (test.alter (by ring))))
      · exact .inr (.inr (.inr (test.alter (by ring))))

theorem near (hq : q ≠ 0) (u : Mouth s t d) (h : Signs s 8 z) :
    Near s (d/(t+d-z)) := by
  have sig : ∀ v ∈ ([1,-1,1,-1,1] : List ℚ), Sign v := by simp [Sign]
  rcases Signs.compare (m := 3) h sig with clash|⟨x,hx,eq⟩
  · exact .inl (u.far hq clash)
  · exact u.close hq hx eq

end Mouth
end MatrixMortality.ReturnHinge
