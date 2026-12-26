import MatrixMortality.TwinCuts
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# A signed rectangle from two finite checks

An integer M in the cone has coordinates A/M and B/M, where A = 2^P
and B = 3^Q. Tightening the bounds puts them in a compact rectangle.
There each strip consumes a bounded number of digits in the opposite base.
Their real tests are homogeneous linear inequalities in M, A, B.
-/

namespace MatrixMortality.TwinCuts

/-- The residue conditions are exactly M = 1 modulo six. -/
structure Cone (P Q : ℕ) (M : ℤ) : Prop where
  pos : 0 < M
  even : Even P
  trit : M ≡ 1 [ZMOD 3]
  bit : M ≡ 1 [ZMOD -2]
  width : 4*M ≤ 3*2^P
  height : 40*M ≤ 9*3^Q

/-- Signed remainder before division by the two (positive) scales. -/
def residue (d e : ℕ) (E F M A B : ℤ) : ℤ :=
  (-2)^d*3^e*M - E*3^e*A - F*(-2)^d*B

/-- One move for every point of a tile. The two digit tests are independent. -/
structure Cut (M A B u v : ℤ) where
  /-- Width spent by the row strip, including any tightening. -/
  d : ℕ
  /-- Number of top rows removed. -/
  j : ℕ
  /-- Offset read from the source end in bases −2 and 3. -/
  E : ℤ
  /-- Height spent by the column strip. -/
  e : ℕ
  /-- Number of left columns removed. -/
  k : ℕ
  /-- Offset read from the target end in bases 3 and −2. -/
  F : ℤ
  rows : Strip (-2) 3 d j E
  columns : Strip 3 (-2) e k F
  progress : 0 < j+k
  even : Even (d+k)
  trits : j ≤ 7
  bits : k ≤ 9
  left : (-2)^d*u ≡ E+3^j [ZMOD 3^(j+1)]
  right : 3^e*v ≡ F+(-2)^k [ZMOD (-2)^(k+1)]
  paid : 2^(d+k)*M ≤ 1048576*A
  funded : 3^(e+j)*M ≤ 1048576*B
  nonneg : 0 ≤ residue d e E F M A B
  width : 4*residue d e E F M A B ≤ 3*A*3^(e+j)
  height : 40*residue d e E F M A B ≤ 9*B*2^(d+k)

/-- Numerical obligations of the integer checker. -/
structure Cover : Prop where
  bottom : ∀ {P Q M}, P ≤ 22 → Q ≤ 14 → M ≤ 1048576 → Cone P Q M → Ink P Q M
  moves : ∀ {M A B u v : ℤ}, 0 < M → 4*M ≤ 3*A → 3*A ≤ 16*M →
    40*M ≤ 9*B → 9*B ≤ 120*M → u ≡ 1 [ZMOD 3] → v ≡ 1 [ZMOD -2] →
    Nonempty (Cut M A B u v)

variable {P Q p q d j e k l : ℕ} {M N A B u v s t E F : ℤ}

private theorem apart : IsCoprime (-2:ℤ) 3 :=
  ⟨1, 1, by decide⟩

private theorem unitPower (unit : s ≡ 1 [ZMOD t]) (i : ℕ) : s^i ≡ 1 [ZMOD t] := by
  simpa only [one_pow] using unit.pow i

private theorem coordinate (cop : IsCoprime s t) (unit : s ≡ 1 [ZMOD t])
    (tag : M ≡ 1 [ZMOD t]) (P l : ℕ) :
    ∃ u, u ≡ 1 [ZMOD t] ∧ M ≡ s^P*u [ZMOD t^(l+1)] := by
  obtain ⟨a, b, eq⟩ := (cop.pow : IsCoprime (s^P) (t^(l+1)))
  have digit : M ≡ s^P*(a*M) [ZMOD t^(l+1)] := by
    refine Int.modEq_iff_dvd.mpr ⟨-b*M, ?_⟩
    linear_combination M * eq
  have same := digit.of_dvd (dvd_pow_self t (by omega : l+1 ≠ 0))
  have unit' := (unitPower unit P).mul_right (a*M)
  rw [one_mul] at unit'
  exact ⟨a*M, unit'.symm.trans (same.symm.trans tag), digit⟩

private theorem leftover (unit : s ≡ 1 [ZMOD t]) (height : 0 < q) (prec : j ≤ l)
    (tag : M ≡ s^(p+(d+k))*u [ZMOD t^(l+1)])
    (digit : s^d*u ≡ E+t^j [ZMOD t^(j+1)]) :
    M - s^(p+k)*E - t^(q+j)*F ≡ t^j [ZMOD t^(j+1)] := by
  have low := tag.of_dvd (pow_dvd_pow t (Nat.succ_le_succ prec))
  rw [show p+(d+k) = p+k+d by omega, pow_add s (p+k), mul_assoc] at low
  have start := low.trans (digit.mul_left (s^(p+k)))
  rw [mul_add] at start
  have zero : t^(q+j)*F ≡ 0 [ZMOD t^(j+1)] := Int.modEq_zero_iff_dvd.mpr
    (dvd_mul_of_dvd_left (pow_dvd_pow t (by omega : j+1 ≤ q+j)) F)
  have bit := (unitPower unit (p+k)).mul_left' (c := t^j)
  rw [mul_one, mul_comm (t^j) (s^(p+k)), ← pow_succ] at bit
  have shift := (start.sub_right (s^(p+k)*E)).sub zero
  rw [add_sub_cancel_left, sub_zero] at shift
  exact shift.trans bit

private theorem divides (tag : M ≡ t^j [ZMOD t^(j+1)]) : t^j ∣ M :=
  (tag.of_dvd (pow_dvd_pow t (by omega : j ≤ j+1))).dvd_iff.mpr (dvd_refl _)

private theorem cancel (nz : t ≠ 0) (unit : s ≡ 1 [ZMOD t])
    (tag : t^j*s^k*N ≡ t^j [ZMOD t^(j+1)]) : N ≡ 1 [ZMOD t] := by
  have lifted : t^j*(s^k*N) ≡ t^j*1 [ZMOD t^j*t] := by
    rw [← mul_assoc, mul_one, ← pow_succ]
    exact tag
  have next := Int.ModEq.mul_left_cancel' (pow_ne_zero j nz) lifted
  have same := (unitPower unit k).mul_right N
  rw [one_mul] at same
  exact same.symm.trans next

private theorem cutValue (c : Cut M A B u v) (pp : 0 < p) (qp : 0 < q)
    (hu : M ≡ (-2)^(p+(c.d+c.k))*u [ZMOD 3^8])
    (hv : M ≡ 3^(q+(c.e+c.j))*v [ZMOD (-2)^10]) :
    ∃ N : ℤ, N ≡ 1 [ZMOD 3] ∧ N ≡ 1 [ZMOD -2] ∧
      M = (-2)^(p+c.k)*c.E+3^(q+c.j)*c.F+3^c.j*(-2)^c.k*N := by
  have tu : (-2:ℤ) ≡ 1 [ZMOD 3] := by decide
  have tv : (3:ℤ) ≡ 1 [ZMOD -2] := by decide
  have a := leftover (F := c.F) tu qp c.trits hu c.left
  have b := leftover (F := c.E) tv pp c.bits hv c.right
  rw [sub_right_comm] at b
  obtain ⟨N, eq⟩ := apart.symm.pow.mul_dvd (divides a) (divides b)
  rw [eq] at a b
  rw [mul_comm ((3:ℤ)^c.j) ((-2)^c.k)] at b
  exact ⟨N, cancel (by decide) tu a, cancel (by decide) tv b, by linarith only [eq]⟩

private theorem restore (ep : Even p) (ed : Even (d+k))
    (sum : M = (-2)^(p+k)*E+3^(q+j)*F+3^j*(-2)^k*N) :
    residue d e E F M (2^(p+(d+k))) (3^(q+(e+j))) =
      2^(d+k)*3^(e+j)*N := by
  unfold residue
  rw [sum, ← (ep.add ed).neg_pow (2:ℤ), ← ed.neg_pow (2:ℤ)]
  ring

private theorem scaled (ep : Even p) (ed : Even (d+k)) (trit : N ≡ 1 [ZMOD 3])
    (bit : N ≡ 1 [ZMOD -2]) (sum : M = (-2)^(p+k)*E+3^(q+j)*F+3^j*(-2)^k*N)
    (ha : A = 2^(p+(d+k))) (hb : B = 3^(q+(e+j)))
    (low : 0 ≤ residue d e E F M A B)
    (width : 4*residue d e E F M A B ≤ 3*A*3^(e+j))
    (height : 40*residue d e E F M A B ≤ 9*B*2^(d+k)) : Cone p q N := by
  have eq := restore (e := e) ep ed sum
  rw [ha, hb, eq] at low width height
  have pos : 0 < (2:ℤ)^(d+k)*3^(e+j) := by positivity
  have nz : N ≠ 0 := by
    rintro rfl
    exact (by decide : ¬ (0:ℤ) ≡ 1 [ZMOD 3]) trit
  refine ⟨lt_of_le_of_ne (nonneg_of_mul_nonneg_right low pos) (Ne.symm nz), ep, trit, bit, ?_, ?_⟩
  · rw [pow_add 2 p] at width
    exact le_of_mul_le_mul_left (by linarith only [width]) pos
  · rw [pow_add 3 q] at height
    exact le_of_mul_le_mul_left (by linarith only [height]) pos

private theorem paid (base : 1 < s) (high : 1048576 < M)
    (budget : s^d*M ≤ 1048576*s^P) : d < P := by
  have pos : 0 < s^d := pow_pos (by omega : 0 < s) _
  have lt := mul_lt_mul_of_pos_left high pos
  exact (pow_lt_pow_iff_right₀ base).mp (by linarith only [lt, budget])

private theorem next (cover : Cover) (h : Cone P Q M) (high : 1048576 < M)
    (left : 3*2^P ≤ 16*M) (right : 9*3^Q ≤ 120*M) :
    ∃ p q N, p+q < P+Q ∧ Cone p q N ∧ (Ink p q N → Ink P Q M) := by
  obtain ⟨u, tu, hu⟩ := coordinate apart (by decide) h.trit P 7
  obtain ⟨v, tv, hv⟩ := coordinate apart.symm (by decide) h.bit Q 9
  obtain ⟨c⟩ := cover.moves h.pos h.width left h.height right tu tv
  have pw := paid (by decide) high c.paid
  have qh := paid (by decide) high c.funded
  obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le' pw.le
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le' qh.le
  rw [hp] at hu
  rw [hq] at hv
  obtain ⟨N, trit, bit, sum⟩ := cutValue c (by omega : 0 < p) (by omega : 0 < q) hu hv
  have ep : Even p := (Nat.even_add.mp (hp ▸ h.even : Even (p+(c.d+c.k)))).mpr c.even
  refine ⟨p, q, N, by have step := c.progress; omega, ?_, ?_⟩
  · exact scaled ep c.even trit bit sum (congrArg (fun i => (2:ℤ)^i) hp)
      (congrArg (fun i => (3:ℤ)^i) hq) c.nonneg c.width c.height
  · intro h'
    exact (h'.join c.rows c.columns sum).relax (le_of_eq hp.symm) (le_of_eq hq.symm)

/-- Every positive integer in the cone occurs. The only hypotheses are
the small-integer check and the two-ended tile cover. -/
theorem Cover.ink (cover : Cover) (h : Cone P Q M) : Ink P Q M := by
  induction total : P+Q using Nat.strong_induction_on generalizing P Q M with
  | h n ih =>
    by_cases left : 3*2^P ≤ 16*M
    · by_cases right : 9*3^Q ≤ 120*M
      · by_cases small : M ≤ 1048576
        · have w : P ≤ 22 := by
            by_contra! large
            have bound := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) large
            linarith only [bound, left, small]
          have t : Q ≤ 14 := by
            by_contra! large
            have bound := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 3) large
            linarith only [bound, right, small]
          exact cover.bottom w t small h
        obtain ⟨p, q, N, drop, sub, put⟩ := next cover h (by omega) left right
        exact put (ih _ (by omega : p+q < n) sub rfl)
      have qp : Q ≠ 0 := by
        rintro rfl
        have := h.height
        norm_num at this
        have := h.pos
        omega
      have tight : 40*M ≤ 9*3^(Q-1) := by
        rw [show Q = Q-1+1 by omega, pow_succ] at right
        linarith only [right]
      have sub : Cone P (Q-1) M := {h with height := tight}
      exact (ih _ (by omega : P+(Q-1) < n) sub rfl).relax le_rfl (Nat.sub_le _ _)
    have pp : 2 ≤ P := by
      have := h.even
      have size := h.width
      have pos := h.pos
      rw [Nat.even_iff] at this
      by_contra! hp
      rw [show P = 0 by omega, pow_zero] at size
      omega
    have tight : 4*M ≤ 3*2^(P-2) := by
      rw [show P = P-2+2 by omega, pow_add] at left
      linarith only [left]
    have sub : Cone (P-2) Q M :=
      {h with width := tight, even := (Nat.even_sub pp).mpr ⟨fun _ => by decide, fun _ => h.even⟩}
    exact (ih _ (by omega : P-2+Q < n) sub rfl).relax (Nat.sub_le _ _) le_rfl

end MatrixMortality.TwinCuts
