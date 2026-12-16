import MatrixMortality.ReturnWords

/-!
# Reading the bit and the following digit

An integral suffix suffices to select the correct spelling. The gate
reads the next digit as well. Its apparent constant one is impossible
when the digit pair one, minus two is followed by zero.
-/

namespace MatrixMortality.ReturnHinge

variable {q x y z w : ℚ} {s : Place q} {g : Dial q} {T D n : ℕ} {h j b d : ℤ}

theorem Dial.Fit.step_mem (f : g.Fit s) : g.step ∈ s.ring := by
  have mem := f.localV.integral
  have small := f.localH.integral
  have reset : g.u ∈ s.ring := f.slope ▸ s.ring.mul_mem small mem
  exact s.ring.mul_mem (s.ring.mul_mem (s.ring.pow_mem reset 6) mem)
    (s.ring.sub_mem s.ring.one_mem mem)

theorem Dial.Fit.contrast_read (f : g.Fit s) : Reads s 1 (contrast g) (-2) := by
  have inv := (f.localV.inv (by decide) (by norm_num) (by norm_num)).lower
    (show 1 ≤ 8 by decide)
  simp only [contrast,zpow_neg,zpow_ofNat,← inv_pow]
  exact ((inv.pow 5).sub (inv.pow 4)).alter (by norm_num)

theorem Dial.Fit.data_eq (f : g.Fit s) (h : g.data x = g.data y) : x = y :=
  mul_left_cancel₀ f.nonzero (add_left_cancel h)

theorem Dial.Fit.match_bit (f : g.Fit s) (zero : g.zero ∈ s.ring)
    (first : d = 0 ∨ d = 1) (chosen : b = 0 ∨ b = 1)
    (tail : x ∈ s.ring) (suffix : z ∈ s.ring) (fee : y ∈ s.ring)
    (eq : g.data (d+q^7*x) = pre g b y z) :
    d = b ∧ z = g.data (x+y) := by
  have diff : contrast g*((d:ℚ)-b) = q*(z-g.zero-g.step*y-g.step*x) := by
    refine mul_left_cancel₀ (pow_ne_zero 6 f.sign.ne) ?_
    rw [← mul_assoc,← contrast_eq f]
    rw [Dial.data,pre] at eq
    linear_combination eq
  have term := s.ring.sub_mem (s.ring.sub_mem (s.ring.sub_mem suffix zero)
    (s.ring.mul_mem f.step_mem fee)) (s.ring.mul_mem f.step_mem tail)
  have low : Reads s 1 (contrast g*((d:ℚ)-b)) 0 :=
    ⟨s.ring.zero_mem,_,term,by rw [diff,pow_one,zero_add]⟩
  have high := f.contrast_read.mul (Reads.exact_of (s.ring.sub_mem (s.cast d) (s.cast b)))
  have same : d = b := by
    by_contra ne
    have dis := high.symm.trans low
    rcases first with rfl|rfl <;> rcases chosen with rfl|rfl
    · contradiction
    · have test := (dis.mul (Reads.exact_of s.half)).symm
      exact (test.alter (by norm_num : -2*((0:ℤ)-(1:ℤ):ℚ)*(2:ℚ)⁻¹=1)).unit.1 (by ring)
    · have test := (dis.mul (Reads.exact_of (s.ring.neg_mem s.half))).symm
      exact (test.alter (by norm_num : -2*((1:ℤ)-(0:ℤ):ℚ)*(-(2:ℚ)⁻¹)=1)).unit.1 (by ring)
    · contradiction
  subst d
  refine ⟨rfl,mul_left_cancel₀ (pow_ne_zero 7 f.sign.ne) ?_⟩
  rw [Dial.data,pre] at eq
  rw [Dial.data]
  linear_combination -eq

theorem mask_line (a : Tape g s T) :
    Reads s 14 g.mask (1+q^7) := by
  have small := (Reads.tail (s := s) 7).lower (show 1 ≤ 7 by decide)
  have unit := ((Reads.one.sub small).alter (by ring : (1:ℚ)-0=1)).unit
  obtain ⟨t,ht,_,eq⟩ := a
  have one : Reads s 14 ((1-q^7)*g.mask) 1 :=
    ⟨s.ring.one_mem,_,s.ring.mul_mem (s.ring.pow_mem s.small 15) ht,by rw [eq]; ring⟩
  have pair : Reads s 14 ((1-q^7)*(1+q^7)) 1 :=
    ⟨s.ring.one_mem,-1,by simp,by ring⟩
  exact one.pull unit.1 unit.2 pair

theorem Glass.digit (a : Glass g s T D) (sig : Dial.Face s z h j) (cap : d.natAbs ≤ D)
    (mem : x ∈ s.ring) (eq : (d+q^7*x)+g.mask=g.base-g.gain*z) :
    h = -2*(1+d) := by
  have first : Reads s 1 (d+q^7*x) d :=
    ⟨s.cast _,_,s.ring.mul_mem (s.ring.pow_mem s.small 6) mem,by ring⟩
  have base := a.fit.baseAt.lower (show 1 ≤ 2 by decide)
  have K := a.fit.gainAt.lower (show 1 ≤ 2 by decide)
  have mask := (a.tape.armed a.fit).lower (show 1 ≤ 2 by decide)
  have lead := base.sub (K.mul sig.leading)
  rw [← eq] at lead
  have left := lead.alter (b := -(h:ℚ)/2) (by ring)
  have rule := sig.high
  have key : -h = 2*(1+d) := by
    refine a.clear.same (x := d+q^7*x+g.mask) (by omega) ?_ ?_
    · exact left.alter (by push_cast; ring)
    · exact (first.add mask).alter (by push_cast; ring)
  omega

theorem Glass.no_middle (a : Glass g s T D) (gate : g.Gate s n z)
    (sig : Dial.Face s z 2 j) (mem : x ∈ s.ring)
    (eq : (-2+q^14*x)+g.mask=g.base-g.gain*z) : False := by
  have head : Reads s 14 (-2+q^14*x) (-2) := ⟨by simp,_,mem,rfl⟩
  obtain ⟨_,hy,_,line⟩ := a.slopes.base
  have center : Reads s 14 g.base (q^7) := ⟨s.ring.pow_mem s.small 7,_,hy,line⟩
  obtain ⟨_,hk,_,gain⟩ := a.slopes.gain
  have scale : Reads s 14 g.gain 1 := ⟨s.ring.one_mem,_,hk,gain⟩
  have pos : Reads s 14 (g.gain*z) 1 := by
    rw [show g.gain*z = g.base-((-2+q^14*x)+g.mask) by linarith]
    exact (center.sub (head.add (mask_line a.tape))).alter (by ring)
  have val := pos.div scale (by decide) one_ne_zero (by simp)
  rw [mul_div_cancel_left₀ _ (by linarith [a.fit.gain.1] : g.gain ≠ 0),div_one] at val
  exact a.off_center gate sig (((val.sub Reads.one).alter (sub_self _)).lower (by decide))

end MatrixMortality.ReturnHinge
