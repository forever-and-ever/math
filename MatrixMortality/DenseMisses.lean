import MatrixMortality.TransitSigns
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.LegendreSymbol

/-!
# A reciprocity obstruction for unrestricted positive words

Use the unnormalised integral matrices for x ↦ x + 4 and x ↦ h − q²/x.
Pull a putative hit back from the target. Only the last step of the
argument identifies primitive representatives.

Astra 6.3, elicited by @eternalism_4eva.
-/

namespace MatrixMortality.DenseMisses

open scoped NumberTheorySymbols

/-- Raw matrix action. A leading bit is applied last. -/
def run (q h : ℤ) (x : ℤ × ℤ) : List Bool → ℤ × ℤ
  | [] => x
  | false :: w => let (a,b) := run q h x w; (a + 4*b,b)
  | true :: w => let (a,b) := run q h x w; (h*a - q^2*b,a)

/-- The raw action of any final translation run. -/
theorem translateRun (i : ℕ) (q h : ℤ) (source : ℤ × ℤ) (w : List Bool) :
    let y := run q h source w
    run q h source (List.replicate i false ++ w) = (y.1 + 4*i*y.2,y.2) := by
  induction i with
  | zero => simp
  | succ i ih =>
    simp only [List.replicate_succ, List.cons_append, run, ih, Nat.cast_add, Nat.cast_one]
    exact Prod.ext (by dsimp; ring) rfl

private theorem cone (q h : ℤ) (pos : 0 < q) (large : 2*q < h) (x : ℤ × ℤ)
    (bottom : 0 < x.2) (start : q*x.2 < x.1) (w : List Bool) :
    let y := run q h x w
    0 < y.2 ∧ q*y.2 < y.1 := by
  induction w with
  | nil => exact ⟨bottom,start⟩
  | cons tag w ih =>
    obtain ⟨v,r⟩ := ih
    cases tag with
    | false =>
      simp only [run]
      exact ⟨v, by linarith⟩
    | true =>
      simp only [run]
      have u := (mul_pos pos v).trans r
      refine ⟨u, ?_⟩
      linarith only [mul_lt_mul_of_pos_right large u, mul_lt_mul_of_pos_left r pos]

private theorem flip (c : ℤ) (d f : ℕ) (h : ℤ) (q : ℤ) (d1 : d % 4 = 1)
    (f1 : f % 4 = 1) (eq : (f : ℤ) = h*d - c) (unit : q.gcd f = 1) : J(q^2*d | f) = J(c | d) := by
  have sign : ZMod.χ₄ d = 1 := by
    rw [ZMod.χ₄_nat_eq_if_mod_four, if_neg (by omega), if_pos d1]
  have change : (f : ℤ) ≡ -c [ZMOD d] := by
    refine Int.modEq_iff_dvd.mpr ⟨-h, ?_⟩
    rw [eq]
    ring
  have square : J(q^2 | f) = 1 := by
    refine jacobiSym.sq_one' ?_
    simpa using unit
  rw [jacobiSym.mul_left, square, one_mul,
    jacobiSym.quadratic_reciprocity_one_mod_four d1 (Nat.odd_iff.mpr (by omega)),
    Transit.symbol change, jacobiSym.neg _ (Nat.odd_iff.mpr (by omega)), sign, one_mul]

private theorem pull (e : ℕ) (h : ℤ) (he : 0 < e) (h1 : h % 4 = 1)
    (large : 2*(2:ℤ)^e < h) (a b : ℤ) (pos : 0 < b) (high : 2^e*b < a)
    (w : List Bool) (c d : ℕ) (c4 : 4 ∣ c) (d1 : d % 4 = 1)
    (hit : (run (2^e) h (a,b) w).1*d = (c : ℤ)*(run (2^e) h (a,b) w).2) :
    ∃ u v : ℕ, 0 < v ∧ a*v = (u:ℤ)*b ∧ J(u | v) = J(c | d) := by
  induction w generalizing c d with
  | nil => exact ⟨c,d,by omega,hit,rfl⟩
  | cons tag w ih =>
    let x := run (2^e) h (a,b) w
    have p : 0 < (2:ℤ)^e := pow_pos (by decide) e
    have valid : 0 < x.2 ∧ 2^e*x.2 < x.1 := cone _ h p large (a,b) pos high w
    have top := (mul_pos p valid.1).trans valid.2
    have dp : (0:ℤ) < d := by omega
    cases tag with
    | false =>
      change (x.1 + 4*x.2)*d = (c:ℤ)*x.2 at hit
      have below : 4*d < c := by
        have gain := mul_pos top dp
        have lt : 4*(d:ℤ) < c := (mul_lt_mul_iff_left₀ valid.1).mp (by linarith)
        omega
      have matchLine : x.1*d = (↑(c-4*d) : ℤ)*x.2 := by
        rw [Int.natCast_sub below.le]
        push_cast
        linear_combination hit
      obtain ⟨u,v,hv,cross,sign⟩ := ih _ d (by omega) d1 matchLine
      refine ⟨u,v,hv,cross,sign.trans (Transit.symbol ?_)⟩
      refine Int.modEq_iff_dvd.mpr ⟨4,?_⟩
      rw [Int.natCast_sub below.le]
      push_cast
      ring
    | true =>
      change (h*x.1 - (2^e)^2*x.2)*d = (c:ℤ)*x.1 at hit
      have identity : x.1*(h*d-c) = (2^e)^2*(d:ℤ)*x.2 := by
        linear_combination hit
      have above : 0 < h*d-c := (mul_pos_iff_of_pos_left top).mp
        (identity.symm ▸ mul_pos (mul_pos (pow_pos p 2) dp) valid.1)
      let f := (h*d-c).toNat
      have hf : (f:ℤ) = h*d-c := Int.toNat_of_nonneg above.le
      have f1 : f % 4 = 1 := by
        have hr : (h*d-c) % 4 = 1 := by
          rw [Int.sub_emod, Int.mul_emod, h1]
          omega
        omega
      let r := (2^e)^2*d
      have hr : (r : ℤ) = (2^e)^2*(d:ℤ) := by
        unfold r
        push_cast
        rfl
      have r4 : 4 ∣ r := by
        have two : 2 ∣ 2^e := dvd_pow_self 2 he.ne'
        exact dvd_mul_of_dvd_left (show 2^2 ∣ (2^e)^2 from pow_dvd_pow_of_dvd two 2) d
      have matchLine : x.1*f = (r:ℤ)*x.2 := by rw [hf,hr,identity]
      obtain ⟨u,v,hv,cross,sign⟩ := ih r f r4 f1 matchLine
      have unit : ((2:ℤ)^e).gcd f = 1 := by
        have odd : Odd f := Nat.odd_iff.mpr (by omega)
        have cop := (Nat.coprime_two_left.mpr odd).pow_left e
        exact_mod_cast cop
      rw [hr] at sign
      exact ⟨u,v,hv,cross,sign.trans (flip c d f h (2^e) d1 f1 hf unit)⟩

/-- A projective hit, with no condition on intermediate columns. -/
def Hits (q h a b c d : ℕ) : Prop :=
  ∃ w, (run q h (a,b) w).1*d = (c:ℤ)*(run q h (a,b) w).2

/-- The terminal congruences and an unrestricted hit force matching symbols. -/
theorem matchSymbol (e h a b c d : ℕ) (he : 0 < e) (h1 : h % 4 = 1)
    (large : 2*2^e < h) (pos : 0 < b) (high : 2^e*b < a) (start : a.Coprime b)
    (c4 : 4 ∣ c) (d1 : d % 4 = 1) (target : c.Coprime d)
    (hit : Hits (2^e) h a b c d) : J(a | b) = J(c | d) := by
  obtain ⟨w,hw⟩ := hit
  push_cast at hw
  obtain ⟨u,v,hv,eq,sign⟩ := pull e h he (by omega) (by exact_mod_cast large) a b
    (by omega) (by exact_mod_cast high) w c d c4 d1 hw
  have unit : u.Coprime v := by
    have nz : J(c | d) ≠ 0 := by
      rw [Ne, jacobiSym.eq_zero_iff, Int.gcd_natCast_natCast]
      exact fun bad => bad.2 target
    rw [← sign, Ne, jacobiSym.eq_zero_iff, Int.gcd_natCast_natCast] at nz
    exact of_not_not fun bad => nz ⟨hv.ne', bad⟩
  have cross : a*v = u*b := by exact_mod_cast eq
  have same : b = v := Nat.dvd_antisymm
    (start.symm.dvd_of_dvd_mul_left (cross.symm ▸ dvd_mul_left b u))
    (unit.symm.dvd_of_dvd_mul_left (cross ▸ dvd_mul_left v a))
  subst v
  have left := Nat.mul_right_cancel pos cross
  exact left.symm ▸ sign

/-- The stated miss for x + 4 and 17 − 64/x. -/
theorem twelve : ¬ Hits 8 17 12 1 68 5 := by
  intro hit
  have bad := matchSymbol 3 17 12 1 68 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hit
  norm_num at bad

end MatrixMortality.DenseMisses
