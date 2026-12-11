import MatrixMortality.TerminalTile
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic

/-! Point reachability for residue-class affine maps of coprime type 
is planar integer mortality with one control per branch and one separator. -/

namespace MatrixMortality.CoprimeBranches
open scoped Matrix

/-- On the residue class `d*t+i`, the successor is `a i*t+b i`. -/
structure Program (d : Nat) where
  /-- Slope in the quotient coordinate. -/
  a : Fin d → ℤ
  /-- Integer offset of this branch. -/
  b : Fin d → ℤ
  nonzero : ∀ i, a i ≠ 0
  coprime : ∀ i, IsCoprime (d : ℤ) (a i)

namespace Program

variable {d : Nat} [NeZero d] (p : Program d)

/-- Finite forward trajectories to the specified halt value, including zero steps. -/
inductive Hits (h : ℤ) : ℤ → Prop where
  | stop : Hits h h
  | step (i : Fin d) (t : ℤ) (tail : Hits h (p.a i*t+p.b i)) : Hits h ((d:ℤ)*t+i)

/-- Residue of a signed input in the canonical interval. -/
def residue (n : ℤ) : Fin d :=
  ⟨(n%(d:ℤ)).toNat,by
    have hd : 0<(d:ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
    have bound := Int.emod_lt_of_pos n hd
    omega⟩

private theorem residue_cast (n : ℤ) : ((residue (d := d) n).val:ℤ)=n%(d:ℤ) := by
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast NeZero.ne d))

/-- The deterministic forward map; the quotient and remainder choose the unique branch. -/
def next (n : ℤ) : ℤ := p.a (residue n)*(n/(d:ℤ))+p.b (residue n)

private theorem next_class (i : Fin d) (t : ℤ) :
    p.next ((d:ℤ)*t+i)=p.a i*t+p.b i := by
  have hd : 0<(d:ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hi : (i:ℤ)<d := by exact_mod_cast i.isLt
  have lo : 0≤(i:ℤ) := by positivity
  have rem : ((d:ℤ)*t+i)%d=i := by rw [Int.mul_add_emod_self_left,Int.emod_eq_of_lt lo hi]
  have idx : residue ((d:ℤ)*t+i)=i := by apply Fin.ext; exact_mod_cast (residue_cast _).trans rem
  have quo : ((d:ℤ)*t+i)/d=t := by
    rw [Int.mul_comm,add_comm,Int.add_mul_ediv_right _ _ (ne_of_gt hd),
      Int.ediv_eq_zero_of_lt lo hi,zero_add]
  simp only [next,idx,quo]

theorem hits_iff_iterate (h n : ℤ) : p.Hits h n ↔ ∃ k : Nat,p.next^[k] n=h := by
  constructor
  · intro run
    induction run with
    | stop => exact ⟨0,rfl⟩
    | step i t _ ih =>
      obtain ⟨k,eq⟩ := ih
      exact ⟨k+1,by rw [Function.iterate_succ_apply,p.next_class,eq]⟩
  · rintro ⟨k,eq⟩
    induction k generalizing n with
    | zero => exact (show n=h from eq) ▸ Hits.stop
    | succ k ih =>
      have tail := ih (p.next n) (by rwa [Function.iterate_succ_apply] at eq)
      have decomp : (d:ℤ)*(n/d)+(residue (d := d) n :ℤ)=n := by
        rw [residue_cast,add_comm];exact Int.emod_add_mul_ediv _ _
      exact decomp ▸ Hits.step (residue n) (n/d) tail

/-- Denominator-cleared inverse of the selected branch, acting on slopes. -/
def control (i : Fin d) : Square (Fin 2) ℤ :=
  !![(d:ℤ), (i:ℤ)*p.a i-(d:ℤ)*p.b i; 0,p.a i]

/-- Numerator and denominator of the inverse-word image of the halt value. -/
def lift (h : ℤ) : List (Fin d) → ℤ × ℤ
  | [] => (h,1)
  | i::w => let v := lift h w
            ((d:ℤ)*v.1+((i:ℤ)*p.a i-(d:ℤ)*p.b i)*v.2,p.a i*v.2)

omit [NeZero d] in
private theorem units (h : ℤ) (w : List (Fin d)) :
    IsCoprime (d:ℤ) (p.lift h w).2 ∧ (p.lift h w).2≠0 := by
  induction w with
  | nil => exact ⟨isCoprime_one_right,one_ne_zero⟩
  | cons i _ ih => exact ⟨(p.coprime i).mul_right ih.1,mul_ne_zero (p.nonzero i) ih.2⟩

private theorem sound (h : ℤ) (w : List (Fin d)) (n : ℤ) (eq : (p.lift h w).1=n*(p.lift h w).2) :
    Hits p h n := by
  have hd : (d:ℤ)≠0 := by exact_mod_cast NeZero.ne d
  induction w generalizing n with
  | nil => exact (show h=n by simpa [lift] using eq) ▸ Hits.stop
  | cons i w ih =>
    let v := p.lift h w
    change (d:ℤ)*v.1+((i:ℤ)*p.a i-(d:ℤ)*p.b i)*v.2=n*(p.a i*v.2) at eq
    have divisible : (d:ℤ) ∣ (n-(i:ℤ))*(p.a i*v.2) :=
      ⟨v.1-p.b i*v.2,by linear_combination -eq⟩
    obtain ⟨t,ht⟩ := ((p.coprime i).mul_right (p.units h w).1).dvd_of_dvd_mul_right divisible
    have src : (d:ℤ)*t+i=n := by omega
    have tail : v.1=(p.a i*t+p.b i)*v.2 := by
      apply mul_left_cancel₀ hd
      linear_combination eq + (p.a i*v.2)*ht
    exact src ▸ Hits.step i t (ih _ tail)

omit [NeZero d] in
private theorem complete {h n : ℤ} (run : Hits p h n) :
    ∃ w, (p.lift h w).1=n*(p.lift h w).2 := by
  induction run with
  | stop => exact ⟨[],by simp [lift]⟩
  | step i t _ ih =>
    obtain ⟨w,tail⟩ := ih
    exact ⟨i::w,by simp only [lift]; rw [tail]; ring⟩

omit [NeZero d] in
private theorem action (h : ℤ) (w : List (Fin d)) :
    wordProduct (castMatrix ∘ p.control) w *ᵥ ![(h:ℚ),1] =
      ![((p.lift h w).1:ℚ),((p.lift h w).2:ℚ)] := by
  induction w with
  | nil => simp [lift]
  | cons i w ih =>
    rw [wordProduct_cons,←Matrix.mulVec_mulVec,ih]
    ext j; fin_cases j <;> simp [control,castMatrix,lift,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]

/-- One separator with fixed image `h` and kernel line `n`, plus the fixed branch matrices. -/
def family (h n : ℤ) := separatedGenerator (Matrix.vecMulVec ![h,1] ![1,-n]) p.control

theorem mortal_iff (h n : ℤ) : IsMortal (p.family h n) ↔ Hits p h n := by
  have cast : castMatrix ∘ p.family h n =
      separatedGenerator (Matrix.vecMulVec ![(h:ℚ),1] ![1,-(n:ℚ)]) (castMatrix ∘ p.control) := by
    funext i
    cases i with
    | some => rfl
    | none =>
      ext j k
      fin_cases j <;> fin_cases k <;> simp [family,separatedGenerator,castMatrix,Matrix.vecMulVec]
  rw [← isMortal_cast_iff,cast,mortal_adjoin_outer_iff]
  have hit (w : List (Fin d)) :
      bridgeScalar ![(h:ℚ),1] ![1,-(n:ℚ)] (wordProduct (castMatrix ∘ p.control) w)=0 ↔
        (p.lift h w).1=n*(p.lift h w).2 := by
    rw [bridgeScalar,p.action]
    simp [dotProduct,Fin.sum_univ_two,← sub_eq_add_neg,sub_eq_zero]
    exact_mod_cast Iff.rfl
  exact (exists_congr hit).trans ⟨fun ⟨w,eq⟩ => p.sound h w n eq,p.complete⟩


theorem mortal_iff_iterate (h n : ℤ) :
    IsMortal (p.family h n) ↔ ∃ k : Nat,p.next^[k] n=h :=
  (p.mortal_iff h n).trans (p.hits_iff_iterate h n)

end Program

end MatrixMortality.CoprimeBranches
