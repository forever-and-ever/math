import MatrixMortality.PlanarOrbit
import MatrixMortality.Undecidability.PlanarLift

/-!
# Effective planar orbits

Test the two parities after normalizing the determinant. Only the proof
of the length bound needs reduced fractions. The search uses the input
fractions directly, with no GCD or spectral calculations.
-/

namespace MatrixMortality.Undecidability.PlanarLift
open PlanarOrbit
open scoped Matrix

variable {α : Type} [Primcodable α]

private theorem signed {z : α → ℤ} (h : Primrec z) :
    ∃ a : EffectiveInteger α, a.value = z :=
  ⟨⟨_,_,Entry.halves.1.comp h,Entry.halves.2.comp h⟩,
    funext fun x => Int.toNat_sub_toNat_neg (z x)⟩

private theorem magnitude {z : α → ℤ} (h : Primrec z) :
    Primrec fun x => (z x).natAbs :=
  (Primrec.nat_add.comp (Entry.halves.1.comp h) (Entry.halves.2.comp h)).of_eq
    fun x => by omega

private theorem times {u v : α → ℤ} (hu : Primrec u) (hv : Primrec v) :
    Primrec fun x => u x * v x := by
  obtain ⟨a,rfl⟩ := signed hu
  obtain ⟨b,rfl⟩ := signed hv
  exact (a.mul b).value_primrec.of_eq (a.value_mul b)

private theorem minus {u v : α → ℤ} (hu : Primrec u) (hv : Primrec v) :
    Primrec fun x => u x - v x := by
  obtain ⟨a,rfl⟩ := signed hu
  obtain ⟨b,rfl⟩ := signed hv
  exact (a.sub b).value_primrec.of_eq (a.value_sub b)

private theorem weights_primrec {p q : α → ℤ} (hp : Primrec p) (hq : Primrec q) :
    Primrec₂ fun x n => weights (p x) (q x) n := by
  let step (x : α) (w : ℤ × ℤ) := (p x * w.1 - q x * w.2, q x * w.1)
  have alg : Primrec₂ fun xn : α × ℕ => step xn.1 := by
    have pv : Primrec fun z : (α × ℕ) × (ℤ × ℤ) => p z.1.1 :=
      hp.comp (Primrec.fst.comp Primrec.fst)
    have qv : Primrec fun z : (α × ℕ) × (ℤ × ℤ) => q z.1.1 :=
      hq.comp (Primrec.fst.comp Primrec.fst)
    exact Primrec.pair (minus (times pv (Primrec.fst.comp Primrec.snd))
      (times qv (Primrec.snd.comp Primrec.snd))) (times qv (Primrec.fst.comp Primrec.snd))
  have eq (x : α) (n : ℕ) : (step x)^[n] (1,0) = weights (p x) (q x) n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,weights]
  exact Primrec₂.mk ((Primrec.snd.nat_iterate (Primrec.const (1,0)) alg).of_eq
    fun xn => eq xn.1 xn.2)

private def Test (p q a b : ℤ) :=
  a = 0 ∨ ∃ n < a.natAbs + b.natAbs, (weights p q n).1 * b = (weights p q n).2 * a

private theorem test_primrec {p q a b : α → ℤ}
    (hp : Primrec p) (hq : Primrec q) (ha : Primrec a) (hb : Primrec b) :
    PrimrecPred fun x => Test (p x) (q x) (a x) (b x) := by
  have check : PrimrecRel fun x n =>
      (weights (p x) (q x) n).1 * b x = (weights (p x) (q x) n).2 * a x :=
    Primrec.eq.comp (times (Primrec.fst.comp (weights_primrec hp hq)) (hb.comp Primrec.fst))
      (times (Primrec.snd.comp (weights_primrec hp hq)) (ha.comp Primrec.fst))
  have bound := Primrec.nat_add.comp (magnitude ha) (magnitude hb)
  exact (Primrec.eq.comp ha (Primrec.const 0)).or
    ((check.swap.exists_mem_list.comp (Primrec.list_range.comp bound) Primrec.id).of_eq
      fun x => by simp only [Function.swap,List.mem_range,id])

private theorem test_iff {p q a b : ℤ} {f : ℕ → ℚ} (hq : q ≠ 0)
    (law : Recurs ((p:ℚ)/q) f) (first : f 0 = a) (next : f 1 = b) :
    Test p q a b ↔ ∃ n, f n = 0 := by
  have nz : (q:ℚ) ≠ 0 := by exact_mod_cast hq
  have step (k : ℕ) : (q:ℚ)*f (k+2) = p*f (k+1) - q*f k := by
    rw [law k]
    field_simp
  have hit (n : ℕ) : (weights p q n).1 * b = (weights p q n).2 * a ↔ f (n+1) = 0 := by
    have out : (weights p q n).1 * (b:ℚ) - (weights p q n).2 * (a:ℚ) =
        (q:ℚ)^n * f (n+1) := by simpa only [first,next] using observe p q step n
    rw [← mul_eq_zero_iff_left (pow_ne_zero n nz),← out,sub_eq_zero]
    norm_cast
  constructor
  · rintro (zero|⟨n,_,h⟩)
    · exact ⟨0,by simp [first,zero]⟩
    · exact ⟨_,(hit n).mp h⟩
  · intro h
    obtain ⟨k,bound,zero⟩ := PlanarOrbit.short law first next h
    cases k with
    | zero => exact .inl (by exact_mod_cast first.symm.trans zero)
    | succ n => exact .inr ⟨n,bound,(hit n).mpr zero⟩

variable {G : α → Square (Fin 2) ℚ} {r c : α → Fin 2 → ℚ}

private theorem normalized (mg : Plane G) (vr : Vector r) (vc : Vector c) :
    ∃ P : α → Prop, PrimrecPred P ∧ ∀ x, (G x).det = 1 →
      (P x ↔ ∃ n : ℕ, r x ⬝ᵥ (G x)^n *ᵥ c x = 0) := by
  have tr : Entry fun x => (G x).trace := by
    simp only [Matrix.trace_fin_two]
    exact (mg 0 0).add (mg 1 1)
  obtain ⟨t,ht⟩ := tr
  obtain ⟨u,hu⟩ := vr.dot vc
  obtain ⟨v,hv⟩ := vr.dot (mg.act vc)
  refine ⟨_,test_primrec t.numerator.value_primrec t.denominator.value_primrec
    (times u.numerator.value_primrec v.denominator.value_primrec)
    (times v.numerator.value_primrec u.denominator.value_primrec),?_⟩
  intro x hd
  let z : ℚ := u.denominator.value x * (v.denominator.value x : ℚ)
  have nz : z ≠ 0 :=
    mul_ne_zero (by exact_mod_cast u.denominator_ne_zero x)
      (by exact_mod_cast v.denominator_ne_zero x)
  have step : Recurs (t.value x) (fun n => z * (r x ⬝ᵥ (G x)^n *ᵥ c x)) := by
    rw [ht]
    exact orbit hd _ _ _
  have first : z * (r x ⬝ᵥ (G x)^0 *ᵥ c x) =
      ((u.numerator.value x * v.denominator.value x : ℤ) : ℚ) := by
    rw [pow_zero,Matrix.one_mulVec,← show u.value x = _ from congrFun hu x]
    have nu : (u.denominator.value x : ℚ) ≠ 0 := by exact_mod_cast u.denominator_ne_zero x
    simp only [z,EffectiveFraction.value,Int.cast_mul]
    field_simp
  have next : z * (r x ⬝ᵥ (G x)^1 *ᵥ c x) =
      ((v.numerator.value x * u.denominator.value x : ℤ) : ℚ) := by
    rw [pow_one,← show v.value x = _ from congrFun hv x]
    have nv : (v.denominator.value x : ℚ) ≠ 0 := by exact_mod_cast v.denominator_ne_zero x
    simp only [z,EffectiveFraction.value,Int.cast_mul]
    field_simp
  exact (test_iff (t.denominator_ne_zero x) step first next).trans (by simp [nz])

private theorem even_odd {A : Square (Fin 2) ℚ} (ha : IsUnit A) (s v : Fin 2 → ℚ) :
    (∃ n : ℕ, s ⬝ᵥ A^n *ᵥ v = 0) ↔
      (∃ n : ℕ, s ⬝ᵥ (stride A)^n *ᵥ v = 0) ∨
      (∃ n : ℕ, s ⬝ᵥ (stride A)^n *ᵥ A *ᵥ v = 0) := by
  have nz := (A.isUnit_iff_isUnit_det.mp ha).ne_zero
  have even (n : ℕ) : s ⬝ᵥ (stride A)^n *ᵥ v = 0 ↔ s ⬝ᵥ A^(2*n) *ᵥ v = 0 := by
    simp only [stride,smul_pow,← pow_mul,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,
      mul_eq_zero,or_iff_right (pow_ne_zero _ (inv_ne_zero nz))]
  have odd (n : ℕ) : s ⬝ᵥ (stride A)^n *ᵥ A *ᵥ v = 0 ↔
      s ⬝ᵥ A^(2*n+1) *ᵥ v = 0 := by
    simp only [stride,smul_pow,← pow_mul,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,
      mul_eq_zero,or_iff_right (pow_ne_zero _ (inv_ne_zero nz)),Matrix.mulVec_mulVec,
      pow_succ A (2*n),Matrix.smul_mul]
  simp only [even,odd]
  constructor
  · rintro ⟨n,h⟩
    rcases Nat.even_or_odd n with ⟨k,rfl⟩|⟨k,rfl⟩
    · exact .inl ⟨k,by simpa only [two_mul] using h⟩
    · exact .inr ⟨k,h⟩
  · rintro (⟨n,h⟩|⟨n,h⟩) <;> exact ⟨_,h⟩

private theorem singular {A : Square (Fin 2) ℚ} (ha : A.det = 0) (s v : Fin 2 → ℚ) :
    (∃ n : ℕ, s ⬝ᵥ A^n *ᵥ v = 0) ↔
      s ⬝ᵥ v = 0 ∨ s ⬝ᵥ A *ᵥ v = 0 ∨ s ⬝ᵥ A^2 *ᵥ v = 0 := by
  have sq : A^2 = A.trace • A := by
    simpa only [ha,zero_smul,sub_zero] using TwoSeedPumpPropagation.finTwo_cayleyHamilton A
  have power (n : ℕ) : A^(n+1) = A.trace^n • A := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,ih,Matrix.smul_mul,← pow_two,sq,smul_smul,pow_succ]
  constructor
  · rintro ⟨n,h⟩
    cases n with
    | zero => exact .inl (by simpa using h)
    | succ n =>
      have h' : A.trace^n * (s ⬝ᵥ A *ᵥ v) = 0 := by
        simpa only [power,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul] using h
      by_cases z : A.trace = 0
      · exact .inr (.inr (by simp [sq,z]))
      · exact .inr (.inl ((mul_eq_zero.mp h').resolve_left (pow_ne_zero _ z)))
  · rintro (h|h|h)
    · exact ⟨0,by simpa using h⟩
    · exact ⟨1,by simpa using h⟩
    · exact ⟨2,h⟩

/-- Empty orbit steps are allowed; the matrix need not be invertible. -/
theorem power_test (mg : Plane G) (vr : Vector r) (vc : Vector c) :
    PrimrecPred fun x => ∃ n : ℕ, r x ⬝ᵥ (G x)^n *ᵥ c x = 0 := by
  have ms : Plane fun x => stride (G x) := by
    intro i j
    simp only [stride,Matrix.smul_apply,smul_eq_mul,pow_two]
    exact mg.det.inv.mul ((mg.mul mg) i j)
  obtain ⟨P,hp,even⟩ := normalized ms vr vc
  obtain ⟨Q,hq,odd⟩ := normalized ms vr (mg.act vc)
  have low := (vr.dot vc).zero.or ((vr.dot (mg.act vc)).zero.or
    (vr.dot ((mg.mul mg).act vc)).zero)
  refine ((mg.det.zero.and low).or (mg.det.zero.not.and (hp.or hq))).of_eq fun x => ?_
  by_cases bad : (G x).det = 0
  · simp only [bad,true_and,not_true_eq_false,false_and,or_false,singular bad,pow_two]
  · have unit := (G x).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr bad)
    simp only [bad,false_and,not_false_eq_true,true_and,false_or,even x (stride_unit unit),
      odd x (stride_unit unit),even_odd unit]

end MatrixMortality.Undecidability.PlanarLift
