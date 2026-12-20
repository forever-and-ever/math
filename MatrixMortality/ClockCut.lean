import MatrixMortality.ClockAfter

/-!
# Exact pole tests

For a coded register the last block decides whether a reciprocal
must hit its pole. In that orientation every positive gap from the
pole yields a second pass ending in incompatible residues.
-/

namespace MatrixMortality.Crossed

open Place Jet

variable {t h : ℚ} {b : Bool} {w : List Bool} {n i j : ℕ}

/-- Strip the alternating blocks at an endpoint until the marked part. -/
private def Gap (b : Bool) (t : ℚ) : Prop :=
  t = 0 ∨ ∃ (n i j : ℕ) (h : ℚ), i+j = 3*n ∧
    Mark (shade n b) h ∧ t = rate^i/span rate^n*h

private theorem Gap.immediate (a : Mark b t) : Gap b t :=
  .inr ⟨0,0,0,t,rfl,a,by simp⟩

private theorem Gap.left (a : Gap true t) : Gap false (1-ash t) := by
  rcases a with rfl | ⟨n,i,j,h,s,m,rfl⟩
  · exact .inl (by simp [ash])
  · refine .inr ⟨n+1,i+2,j+1,h,by omega,m,?_⟩
    rw [ash,pow_succ (span rate),pow_add rate]
    ring

private theorem Gap.right (a : Gap false (1-t)) : Gap true (birch t) := by
  rcases a with z | ⟨n,i,j,h,s,m,ht⟩
  · exact .inl (by simp [birch,(sub_eq_zero.mp z).symm])
  · refine .inr ⟨n+1,i+1,j+2,h,by omega,m,?_⟩
    rw [birch,pow_succ (span rate),pow_succ rate]
    linear_combination rate/span rate*ht

private theorem Code.gaps (a : Code t) : Gap true t ∧ Gap false (1-t) := by
  induction a with
  | zero =>
    exact ⟨.inl rfl,.immediate (by simpa [Crossed.birch] using Code.one.minus)⟩
  | ash d ih => exact ⟨.immediate d.plus,ih.1.left⟩
  | birch d ih => exact ⟨ih.2.right,.immediate d.minus⟩

private theorem wet_minus : west.Wet (1-(-1/rate)) := by
  convert west.wet_right using 1
  norm_num [west, rate]

private theorem wet_plus : west.Wet (1-(1+rate)) := by
  convert west.wet_left using 1
  norm_num [west, rate]

private theorem cut_minus (a : Return (-1/rate) h false (n+1) (i+4) (j+1) w) : False := by
  have sum := a.sum
  cases n
  · have hj : j = 0 := by omega
    subst j
    have e := (a.first (east.wet_left.clear (by omega)) (wet_minus.clear (by decide))).2
    exact Initial.no_one west.sharp (w := dual w) (by simpa [polarity] using e)
  · exact a.impossible (.inr ⟨by omega,by omega,by omega,east.wet_left,wet_minus⟩)

private theorem cut_plus (a : Return (1+rate) h true (n+1) (i+1) (j+4) w) : False := by
  have sum := a.sum
  cases n
  · have hi : i = 0 := by omega
    subst i
    have e := (a.first (east.wet_right.clear (by decide)) (wet_plus.clear (by omega))).1
    exact Initial.no_one east.sharp (w := w) (by simpa [polarity] using e)
  · exact a.impossible (.inr ⟨by omega,by omega,by omega,east.wet_right,wet_plus⟩)

private theorem lands {y d : ℚ} (hd : d ≠ 0) : Lands w y d ↔ Reads rate w (y/d) := by
  unfold Lands Reads
  field_simp

private theorem nonzero : 0 < span rate := by norm_num [span, tri, rate]

private theorem minus_pole (a : Code t) (hit : Gate false (ash t) w) : t = 0 := by
  rcases a.gaps.1 with ht | ⟨n,i,j,h,s,m,rfl⟩
  · exact ht
  · refine False.elim (cut_minus (i := i) (j := j) (h := h) (w := w)
      ⟨by norm_num [rate],m,by omega,?_⟩)
    have hr := rate_pos
    have hs := nonzero
    have hh := m.range.1
    have hd : 1-ash (rate^i/span rate^n*h) ≠ 0 := by
      rw [ash,sub_sub_cancel]
      positivity
    convert (lands hd).mp hit using 1
    rw [address,ash,polarity]
    simp only [Bool.false_eq_true, ↓reduceIte, sub_sub_cancel]
    field_simp
    ring

private theorem plus_pole (a : Code t) (hit : Gate true (birch t) w) : t = 1 := by
  rcases a.gaps.2 with ht | ⟨n,i,j,h,s,m,ht⟩
  · exact (sub_eq_zero.mp ht).symm
  · refine False.elim (cut_plus (i := i) (j := j) (h := h) (w := w)
      ⟨by norm_num [rate],m,by omega,?_⟩)
    have hr := rate_pos
    have hs := nonzero
    have hh := m.range.1
    have eq : birch t = rate/span rate*(rate^i/span rate^n*h) := by
      rw [← ht,birch]
      ring
    have hd : birch t ≠ 0 := by rw [eq]; positivity
    convert (lands hd).mp hit using 1
    rw [address,eq]
    simp only [polarity, ↓reduceIte]
    field_simp
    ring

theorem minus_source : Gate false 1 w ↔ ∃ p, w = blocks p := by
  rw [← source_language]
  norm_num [Gate, Lands, tri, rate]

theorem plus_source : Gate true 0 w ↔ ∃ p, w = blocks p := by
  rw [← source_language]
  norm_num [Gate, Lands, tri, rate]

/-- After a final 001 block the minus gate accepts exactly the pole. -/
theorem minus_cut (a : Code t) :
    Gate false (ash t) w ↔ t = 0 ∧ ∃ p, w = blocks p := by
  constructor
  · intro hit
    obtain rfl := minus_pole a hit
    exact ⟨rfl,minus_source.mp (by simpa [ash] using hit)⟩
  · rintro ⟨rfl,p,hp⟩
    simpa [ash] using (minus_source (w := w)).mpr ⟨p,hp⟩

/-- After a final 110 block the plus gate accepts exactly the pole. -/
theorem plus_cut (a : Code t) :
    Gate true (birch t) w ↔ t = 1 ∧ ∃ p, w = blocks p := by
  constructor
  · intro hit
    obtain rfl := plus_pole a hit
    exact ⟨rfl,plus_source.mp (by simpa [birch] using hit)⟩
  · rintro ⟨rfl,p,hp⟩
    simpa [birch] using (plus_source (w := w)).mpr ⟨p,hp⟩

/-- The two remaining reciprocal addresses after a third bit, including infinity. -/
def Seam (b : Bool) (t : ℚ) (w : List Bool) : Prop :=
  if b then Lands w (-span rate) (rate*(1-t))
  else Lands w (rate^2*t+span rate) (rate^2*t)

private theorem third_minus : Gate false t (false :: w) ↔ Seam false t w := by
  have hx := orbit_pos rate_pos w
  simp only [Gate, Seam, Bool.false_eq_true, ↓reduceIte, Lands, orbit, lead]
  generalize orbit rate w = x at hx ⊢
  norm_num [tri, span, rate]
  constructor
  · intro e
    field_simp at e ⊢
    linarith only [e]
  · intro e
    field_simp at e ⊢
    linarith only [e]

private theorem third_plus : Gate true t (true :: w) ↔ Seam true t w := by
  have hx := orbit_pos rate_pos w
  simp only [Gate, Seam, ↓reduceIte, Lands, orbit, turn]
  generalize orbit rate w = x at hx ⊢
  norm_num [tri, span, rate]
  constructor
  · intro e
    field_simp at e ⊢
    linarith only [e]
  · intro e
    field_simp at e ⊢
    linarith only [e]

private theorem dry_right (f : Place) : f.Clear 0 (1+f.r) :=
  ⟨1+f.key,by push_cast; rw [pow_zero,one_mul]; rfl⟩

/-- After a final 110 block the minus gate forces a third bit, completing 010. -/
theorem minus_third (a : Code t) :
    Gate false (birch t) w ↔ ∃ v, w = false :: v ∧ Seam false (birch t) v := by
  constructor
  · intro hit
    have hh := a.minus.range.1
    have d : Return (-1/rate) (1-birch t) false 0 2 0 w := by
      refine ⟨by norm_num [rate],a.minus,rfl,?_⟩
      convert (lands hh.ne').mp hit using 1
      simp only [address, polarity, Bool.false_eq_true, ↓reduceIte, one_mul, pow_zero, mul_one]
      have hr := rate_pos
      field_simp
      ring
    have q : west.Clear 0 (1-(-1/rate)) := by
      convert dry_right west using 1
      norm_num [west, rate]
    have e := (d.first (east.wet_left.clear (by decide)) q).2
    obtain ⟨v,hv⟩ := Initial.opens west.sharp (w := dual w) (by simpa [polarity] using e)
    have eq : w = false :: dual v := by rw [← dual_dual w,hv]; rfl
    exact ⟨dual v,eq,third_minus.mp (eq ▸ hit)⟩
  · rintro ⟨v,rfl,hv⟩
    exact third_minus.mpr hv

/-- After a final 001 block the plus gate forces a third bit, completing 101. -/
theorem plus_third (a : Code t) :
    Gate true (ash t) w ↔ ∃ v, w = true :: v ∧ Seam true (ash t) v := by
  constructor
  · intro hit
    have hh := a.plus.range.1
    have d : Return (1+rate) (ash t) true 0 0 2 w := by
      refine ⟨by norm_num [rate],a.plus,rfl,?_⟩
      convert (lands hh.ne').mp hit using 1
      simp only [address, polarity, ↓reduceIte, pow_zero, mul_one]
      have hr := rate_pos
      field_simp
      ring
    have e := (d.first (dry_right east) (wet_plus.clear (by decide))).1
    obtain ⟨v,rfl⟩ := Initial.opens east.sharp (w := w) (by simpa [polarity] using e)
    exact ⟨v,rfl,third_plus.mp hit⟩
  · rintro ⟨v,rfl,hv⟩
    exact third_plus.mpr hv

end MatrixMortality.Crossed
