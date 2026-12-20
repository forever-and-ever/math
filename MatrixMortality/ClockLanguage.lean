import MatrixMortality.ClockParse

/-!
# Two prescribed counts in an unrestricted binary orbit

The block counts are independent. A prescribed displacement from the
bias forces both counts and the next two bits. The remaining word must
hit a reciprocal determined by the order of the blocks.
-/

namespace MatrixMortality.Crossed

open Place

/-- Expand the two blocks, in matrix order. -/
def blocks : List Bool → List Bool
  | [] => []
  | false :: p => false :: false :: true :: blocks p
  | true :: p => true :: true :: false :: blocks p

/-- Update the bias in the order of peeling. -/
def write : List Bool → ℚ → ℚ
  | [], t => t
  | false :: p, t => write p (ash t)
  | true :: p, t => write p (birch t)

/-- The two signed counts. The bit selects subtraction rather than addition. -/
def register (r t : ℚ) (b : Bool) (i j : ℤ) :=
  t+polarity b*(-span r/r^2)^i*(-span r/r)^j

/-- The missing block is replaced by its first and third letters. -/
def Script (t : ℚ) (b : Bool) (i j : ℤ) (w : List Bool) : Prop :=
  ∃ p z : List Bool,
    (p.count false : ℤ) + (if b then 1 else 0) = i ∧
    (p.count true : ℤ) + (if b then 0 else 1) = j ∧
    w = blocks p ++ (!b) :: b :: z ∧ Gate (!b) (write p t) z

variable {i j : ℤ} {b : Bool} {t r : ℚ} {w : List Bool} {n : ℕ}

private theorem expand (hr : 0 < r) (hn : 0 ≤ i+j) (e : Bool)
    (hs : polarity e = polarity b*((-1 : ℚ)^(i+j).toNat)) :
    register r t b i j =
      t+polarity e*span r^(i+j).toNat*r^(-(2*i+j)) := by
  have hp : 0 < span r := by unfold span tri; positivity
  unfold register
  rw [div_zpow, div_zpow, ← zpow_ofNat r (n := 2), ← zpow_mul, hs]
  rw [← zpow_natCast (-1 : ℚ), ← zpow_natCast (span r), Int.toNat_of_nonneg hn,
    zpow_neg, zpow_add₀ hr.ne', mul_assoc (polarity b) ((-1 : ℚ)^(i+j)),
    ← mul_zpow, neg_one_mul, zpow_add₀ (neg_ne_zero.mpr hp.ne')]
  simp only [mul_inv_rev]
  ring

private theorem sign (b : Bool) (n : ℕ) : ∃ e,
    polarity e = polarity b*((-1 : ℚ)^n) ∧ (n = 1 → (!e) = b) := by
  rcases neg_one_pow_eq_or ℚ n with h | h
  · refine ⟨b,by rw [h,mul_one],?_⟩
    rintro rfl
    norm_num at h
  · exact ⟨!b,by rw [flip,h]; ring,by simp⟩

private theorem observe (a : Admissible t) (hn : 0 ≤ i+j)
    (h : Reads rate w (register rate t b i j)) :
    ∃ e, Demand t e (i+j).toNat (2*i+j).toNat (i+2*j).toNat w ∧
      0 < 2*i+j ∧ 0 < i+2*j ∧ ((i+j).toNat = 1 → (!e) = b) := by
  obtain ⟨e,he,hs⟩ := sign b (i+j).toNat
  have hw := h.dual_view
  have duality : 1-register rate t b i j = register rate⁻¹ (1-t) (!b) j i := by
    unfold register
    rw [flip]
    norm_num [span, tri, rate]
    ring
  have he' : (polarity (!e) : ℚ) = polarity (!b)*(-1 : ℚ)^(j+i).toNat := by
    rw [flip,flip,he,add_comm j]
    ring
  have eastward := h
  rw [expand rate_pos hn e he] at eastward
  rw [duality, expand (inv_pos.mpr rate_pos) (by omega) (!e) he'] at hw
  have hu := east.depth a.east eastward
  have hv := west.depth a.west hw
  refine ⟨e,⟨a,by omega,?_⟩,hu,by omega,hs⟩
  rw [div_eq_mul_inv, ← zpow_natCast rate, Int.toNat_of_nonneg hu.le, ← zpow_neg]
  exact eastward

private theorem ash_register :
    ash (register rate t b i j) = register rate (ash t) b (i-1) j := by
  have nz : -span rate/rate^2 ≠ 0 := by norm_num [rate, span, tri]
  unfold register ash
  rw [zpow_sub₀ nz, zpow_one]
  norm_num [rate, span, tri]
  ring

private theorem birch_register :
    birch (register rate t b i j) = register rate (birch t) b i (j-1) := by
  have nz : -span rate/rate ≠ 0 := by norm_num [rate, span, tri]
  unfold register birch
  rw [zpow_sub₀ nz, zpow_one]
  norm_num [rate, span, tri]
  ring

private theorem parse (a : Admissible t) (hn : (n : ℤ) = i+j)
    (h : Reads rate w (register rate t b i j)) : Script t b i j w := by
  induction n generalizing t i j w with
  | zero =>
    obtain ⟨_,d,_⟩ := observe a (by omega) h
    have pos := d.positive
    omega
  | succ n ih =>
    obtain ⟨e,d,hu,hv,hs⟩ := observe a (by omega) h
    match w with
    | [] => exact False.elim (h.finite rate_pos rfl)
    | [false] => exact False.elim d.no_lone
    | [true] => exact False.elim d.no_other
    | false :: false :: w =>
      obtain ⟨z,rfl⟩ := d.solid_left
      have rest := ash_iff.mp h
      rw [ash_register] at rest
      obtain ⟨p,z,hi,hj,rfl,g⟩ := ih a.ash (by omega) rest
      refine ⟨false :: p,z,?_,?_,rfl,g⟩
      · simp
        omega
      · simpa
    | true :: true :: w =>
      obtain ⟨z,rfl⟩ := d.solid_right
      have rest := birch_iff.mp h
      rw [birch_register] at rest
      obtain ⟨p,z,hi,hj,rfl,g⟩ := ih a.birch (by omega) rest
      refine ⟨true :: p,z,?_,?_,rfl,g⟩
      · simpa
      · simp
        omega
    | false :: true :: z =>
      obtain ⟨hc,h₁,h₂,rfl⟩ := d.finish_left
      obtain rfl := hs hc
      refine ⟨[],z,show (0 : ℤ)+1 = i by omega,show (0 : ℤ)+0 = j by omega,rfl,?_⟩
      have hit := d.hit
      rw [hc,h₁] at hit
      exact gate_left.mp (by simpa [write, polarity] using hit)
    | true :: false :: z =>
      obtain ⟨hc,h₁,h₂,rfl⟩ := d.finish_right
      obtain rfl := hs hc
      refine ⟨[],z,show (0 : ℤ)+0 = i by omega,show (0 : ℤ)+1 = j by omega,rfl,?_⟩
      have hit := d.hit
      rw [hc,h₁] at hit
      exact gate_right.mp (by simpa [write, polarity, neg_div] using hit)

theorem Script.sound (h : Script t b i j w) : Reads rate w (register rate t b i j) := by
  obtain ⟨p,z,hi,hj,rfl,g⟩ := h
  induction p generalizing t i j with
  | nil =>
    cases b
    · subst i j
      simpa [blocks, register, polarity, neg_div] using ((gate_right (x := t) (w := z)).mpr g)
    · subst i j
      simpa [blocks, register, polarity, neg_div] using ((gate_left (x := t) (w := z)).mpr g)
  | cons c p ih =>
    simp only [List.count_cons] at hi hj
    cases c
    · rw [blocks, List.cons_append, List.cons_append, List.cons_append, ash_iff, ash_register]
      exact ih (by simp at hi; omega) (by simpa using hj) g
    · rw [blocks, List.cons_append, List.cons_append, List.cons_append, birch_iff, birch_register]
      exact ih (by simpa using hi) (by simp at hj; omega) g

/-- Exact word identity, including the cases where one count is negative. -/
theorem two_counts (a : Admissible t) (hn : 0 ≤ i+j) :
    Reads rate w (register rate t b i j) ↔ Script t b i j w :=
  ⟨parse a (Int.toNat_of_nonneg hn), Script.sound⟩

private theorem impossible {R : Type} [CommRing R] [IsDomain R] {r x : R} {k : ℕ}
    (f : Sharp r) (h : Initial r x k (-1)) (hx : x = 0) : False := by
  rw [hx] at h
  exact absurd (h.lower f (dvd_zero (r^(k+1))) f.negOne) (Nat.not_succ_le_self _)

private theorem starts {R : Type} [CommRing R] [IsDomain R] {r : R}
    (f : Sharp r) (h : (Jet.scan r (false :: w)).e = 0)
    {S : Type} [CommRing S] {s : S} (g : Sharp s) (d : (Jet.scan s (true :: dual w)).e = 0) :
    ∃ z, w = false :: true :: z := by
  obtain ⟨v,hv⟩ := Jet.follows g (w := dual w) (by rw [d]; exact dvd_zero _)
  have hw : w = false :: dual v := by rw [← dual_dual w,hv]; rfl
  rw [hw] at h ⊢
  generalize dual v = k at h ⊢
  match k with
  | [] => exact False.elim (impossible f (Jet.pair _) h)
  | false :: z => exact False.elim (impossible f (Jet.triple _ z) h)
  | true :: z => exact ⟨z,rfl⟩

private theorem from_source (n : ℕ) (hw : w.length = n) (h : orbit rate w = 1) :
    ∃ p, w = blocks p := by
  induction n using Nat.strong_induction_on generalizing w with
  | h n ih =>
    have hf := east.blank h
    have hg := west.blank (mirror_source h)
    match w with
    | [] => exact ⟨[],rfl⟩
    | false :: w =>
      obtain ⟨z,rfl⟩ := starts east.sharp hf west.sharp hg
      obtain ⟨p,hp⟩ := ih z.length (by simp at hw; omega) rfl (returns_left.mp h)
      exact ⟨false :: p,by rw [hp]; rfl⟩
    | true :: w =>
      have hf' : (Jet.scan east.key (true :: dual (dual w))).e = 0 := by
        rw [dual_dual]
        exact hf
      obtain ⟨z,hz⟩ := starts (w := dual w) west.sharp hg east.sharp hf'
      have hw' : w = true :: false :: dual z := by rw [← dual_dual w,hz]; rfl
      subst w
      obtain ⟨p,hp⟩ := ih (dual z).length (by simp at hw; omega) rfl (returns_right.mp h)
      exact ⟨true :: p,by rw [hp]; rfl⟩

/-- The stabilizer of the source consists exactly of the two blocks and their products. -/
theorem source_language : orbit rate w = 1 ↔ ∃ p, w = blocks p := by
  refine ⟨from_source w.length rfl,?_⟩
  rintro ⟨p,rfl⟩
  induction p with
  | nil => rfl
  | cons i p ih =>
    cases i
    · exact returns_left.mpr ih
    · exact returns_right.mpr ih

end MatrixMortality.Crossed
