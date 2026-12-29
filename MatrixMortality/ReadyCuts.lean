import MatrixMortality.SignedLanding

/-!
# Ready cuts for −2 and −3

Read (s^i x − E)/t^j in bases s = −2 and t = −3. In place of E
store M = 4E+t^j, P = i+2 and Q = j+1. Its two coordinates are
M/s^P at three and −M/t^Q at two. Keeping three trits and four bits
after each cut allows the next strip to be read from either end.
-/

namespace MatrixMortality.ReadyCuts

open TwinCuts

variable {P Q p q i j d e k l : ℕ} {s t E F M N u v : ℤ}

/-- Offset in a rectangle, including the two spare bits and spare trit. -/
def Ink (P Q : ℕ) (M : ℤ) : Prop :=
  ∃ (i j : ℕ) (E : ℤ), P = i+2 ∧ Q = j+1 ∧ Strip (-2) (-3) i j E ∧ M = 4*E+(-3)^j

theorem Ink.one : Ink 2 1 1 :=
  ⟨0, 0, 0, rfl, rfl, .empty, by decide⟩

private theorem wider (h : Ink P Q M) : Ink (P+1) Q M := by
  obtain ⟨i, j, E, rfl, rfl, word, mass⟩ := h
  exact ⟨i+1, j, E, rfl, rfl, word.prepend.1, mass⟩

private theorem taller (h : Ink P Q M) : Ink P (Q+1) M := by
  obtain ⟨i, j, E, rfl, rfl, word, rfl⟩ := h
  exact ⟨i, j+1, _, rfl, rfl, word.peel, by ring⟩

theorem Ink.relax (h : Ink p q M) (width : p ≤ P) (height : q ≤ Q) : Ink P Q M := by
  induction height with
  | refl =>
    induction width with
    | refl => exact h
    | step _ ih => exact wider ih
  | step _ ih => exact taller ih

private theorem row (h : Ink P Q M) : Ink P (Q+1) ((-2)^P+(-3)*M) := by
  obtain ⟨i, j, E, rfl, rfl, word, rfl⟩ := h
  exact ⟨i, j+1, _, rfl, rfl, word.prepend.2, by ring⟩

theorem Ink.column (h : Ink P Q M) : Ink (P+1) Q ((-2)*M-(-3)^Q) := by
  obtain ⟨i, j, E, rfl, rfl, word, rfl⟩ := h
  exact ⟨i+1, j, _, rfl, rfl, word.scale, by ring⟩

private theorem rows (h : Ink P Q M) (r : Strip (-2) (-3) d j E) :
    Ink (P+d) (Q+j) ((-2)^P*E+(-3)^j*M) := by
  induction r generalizing P Q M with
  | empty => simpa using h
  | @scale d j u _ ih =>
    rw [show P+(d+1) = P+1+d by omega,
      show (-2:ℤ)^P*(-2*u) = (-2)^(P+1)*u by ring]
    exact ih (wider h)
  | @peel d j u _ ih =>
    rw [show Q+(j+1) = Q+1+j by omega,
      show (-2:ℤ)^P*(u+(-3)^j)+(-3)^(j+1)*M =
        (-2)^P*u+(-3)^j*((-2)^P+(-3)*M) by ring]
    exact ih (row h)

private theorem columns (h : Ink P Q M) (c : Strip (-3) (-2) e k F) :
    Ink (P+k) (Q+e) ((-2)^k*M-(-3)^Q*F) := by
  induction c generalizing P Q M with
  | empty => simpa using h
  | @scale e k v _ ih =>
    rw [show Q+(e+1) = Q+1+e by omega,
      show (-3:ℤ)^Q*(-3*v) = (-3)^(Q+1)*v by ring]
    exact ih (taller h)
  | @peel e k v _ ih =>
    rw [show P+(k+1) = P+1+k by omega,
      show (-2:ℤ)^(k+1)*M-(-3)^Q*(v+(-2)^k) =
        (-2)^k*((-2)*M-(-3)^Q)-(-3)^Q*v by ring]
    exact ih h.column

/-- The two strips and a smaller rectangle recover the word. -/
theorem Ink.join (h : Ink p q N) (r : Strip (-2) (-3) d j E) (c : Strip (-3) (-2) e k F)
    (sum : M-(-2)^(p+k)*E+(-3)^(q+j)*F = (-3)^j*(-2)^k*N) :
    Ink (p+(d+k)) (q+(e+j)) M := by
  have mass : M = (-2)^(p+k)*E+(-3)^j*((-2)^k*N-(-3)^q*F) := by
    rw [pow_add (-3:ℤ) q] at sum
    linear_combination sum
  rw [show p+(d+k) = p+k+d by omega, show q+(e+j) = q+e+j by omega, mass]
  exact rows (columns h c) r

/-- The input lift and the digit read by one strip. -/
def Reads (s t : ℤ) (p k d j l : ℕ) (M E u : ℤ) : Prop :=
  ∃ a, M ≡ s^(p+(d+k))*a [ZMOD t^(j+l)] ∧ s^d*a ≡ E+t^j*u [ZMOD t^(j+l)]

private theorem transfer (read : Reads s t p k d j l M E u) (room : l ≤ q) (F : ℤ) :
    M-s^(p+k)*E+t^(q+j)*F ≡ t^j*(s^k*(s^p*u)) [ZMOD t^(j+l)] := by
  obtain ⟨a, ha, digit⟩ := read
  rw [show p+(d+k) = p+k+d by omega, pow_add s (p+k), mul_assoc] at ha
  have hit := ha.trans (digit.mul_left (s^(p+k)))
  have cross : t^(q+j)*F ≡ 0 [ZMOD t^(j+l)] := Int.modEq_zero_iff_dvd.mpr
    (dvd_mul_of_dvd_left (pow_dvd_pow t (by omega : j+l ≤ q+j)) F)
  have both := (hit.sub_right (s^(p+k)*E)).add cross
  rw [show s^(p+k)*(E+t^j*u)-s^(p+k)*E+0 = t^j*(s^k*(s^p*u)) by ring] at both
  exact both

private theorem divides (hit : M ≡ t^j*u [ZMOD t^(j+l)]) : t^j ∣ M :=
  (hit.of_dvd (pow_dvd_pow t (by omega : j ≤ j+l))).dvd_iff.mpr (dvd_mul_right _ _)

private theorem digit (cop : IsCoprime t s) (nz : t ≠ 0)
    (hit : t^j*s^k*M ≡ t^j*(s^k*u) [ZMOD t^(j+l)]) : M ≡ u [ZMOD t^l] := by
  rw [mul_assoc, pow_add] at hit
  have diff := Int.modEq_iff_dvd.mp (Int.ModEq.mul_left_cancel' (pow_ne_zero j nz) hit)
  rw [← mul_sub] at diff
  exact Int.modEq_iff_dvd.mpr (cop.pow.dvd_of_dvd_mul_left diff)

/-- The opposite strips do not interfere with either local reading.
The smaller integer exists and has exactly the two prescribed residues. -/
theorem splice (left : Reads (-2) (-3) p k d j 3 M E u)
    (right : Reads (-3) (-2) q j e k 4 (-M) F v) (pw : 4 ≤ p) (qh : 3 ≤ q) :
    ∃ N : ℤ, M-(-2)^(p+k)*E+(-3)^(q+j)*F = (-3)^j*(-2)^k*N ∧
      N ≡ (-2)^p*u [ZMOD (-3)^3] ∧ -N ≡ (-3)^q*v [ZMOD (-2)^4] := by
  have apart : IsCoprime (-3:ℤ) (-2) := ⟨-1, 1, by decide⟩
  have a := transfer left qh F
  have b := transfer right pw E
  rw [show -M-(-3)^(q+j)*F+(-2)^(p+k)*E = -(M-(-2)^(p+k)*E+(-3)^(q+j)*F) by ring] at b
  obtain ⟨N, sum⟩ := apart.pow.mul_dvd (divides a) (dvd_neg.mp (divides b))
  rw [sum] at a b
  rw [show -((-3)^j*(-2)^k*N) = (-2)^k*(-3)^j*(-N) by ring] at b
  exact ⟨N, sum, digit apart (by decide) a, digit apart.symm (by decide) b⟩

/-- Membership takes the two dimensions, the mass and the two low residues. -/
abbrev Board := ℕ → ℕ → ℤ → ℤ → ℤ → Prop

variable {board : Board}

/-- A marked integer has representatives of the residues required by the board. -/
def Mark (board : Board) (P Q : ℕ) (M : ℤ) : Prop :=
  ∃ u v, M ≡ (-2)^P*u [ZMOD (-3)^3] ∧ -M ≡ (-3)^Q*v [ZMOD (-2)^4] ∧ board P Q M u v

/-- The central region, the bottom table and the cuts checked on the tiles.
Pure padding is a pair of strips with no divisions. -/
structure Cover (board : Board) : Prop where
  centre : ∀ {P Q M}, 2 ≤ P → 1 ≤ Q → M ≡ 7*(-2)^P [ZMOD 9] → M ≡ -3*(-3)^Q [ZMOD 8] →
    64*|M| ≤ 2^P → 64*|M| ≤ 3^Q → Mark board P Q M
  bottom : ∀ {P Q M}, |M| ≤ 67108864 → Mark board P Q M → Ink P Q M
  moves : ∀ {P Q M}, 67108864 < |M| → Mark board P Q M →
    ∃ p q d j e k E F u v, P = p+(d+k) ∧ Q = q+(e+j) ∧ p+q < P+Q ∧ 4 ≤ p ∧ 3 ≤ q ∧
      Strip (-2) (-3) d j E ∧ Strip (-3) (-2) e k F ∧
      Reads (-2) (-3) p k d j 3 M E u ∧ Reads (-3) (-2) q j e k 4 (-M) F v ∧
      ∀ N : ℤ, M-(-2)^(p+k)*E+(-3)^(q+j)*F = (-3)^j*(-2)^k*N → board p q N u v

theorem Cover.ink (cover : Cover board) (h : Mark board P Q M) : Ink P Q M := by
  induction total : P+Q using Nat.strong_induction_on generalizing P Q M with
  | h n ih =>
    rcases le_or_gt |M| 67108864 with small | large
    · exact cover.bottom small h
    obtain ⟨p, q, d, j, e, k, E, F, u, v, rfl, rfl, drop, pw, qh, r, c, left, right, fill⟩ :=
      cover.moves large h
    obtain ⟨N, sum, a, b⟩ := splice left right pw qh
    have sub : Mark board p q N := ⟨u, v, a, b, fill N sum⟩
    exact (ih _ (by omega : p+q < n) sub rfl).join r c sum

private theorem prepareRow (h : M ≡ 1 [ZMOD 3]) (i : ℕ) :
    ∃ p, i ≤ p ∧ p ≤ i+2 ∧ M ≡ 7*(-2)^p [ZMOD 9] := by
  have low : (-2:ℤ)^i ≡ 1 [ZMOD 3] := by
    simpa using (show (-2:ℤ) ≡ 1 [ZMOD 3] by decide).pow i
  have ready : M ≡ 7*(-2)^i [ZMOD 9] ∨ M ≡ 7*(-2)^(i+1) [ZMOD 9] ∨
      M ≡ 7*(-2)^(i+2) [ZMOD 9] := by
    simp only [Int.ModEq, pow_succ]
    have units := low.eq
    have residue := h.eq
    have possible : (-2:ℤ)^i % 9 = 1 ∨ (-2:ℤ)^i % 9 = 4 ∨ (-2:ℤ)^i % 9 = 7 := by omega
    rcases possible with h₁ | h₄ | h₇
    · omega
    · omega
    · omega
  rcases ready with a | b | c
  · exact ⟨i, le_rfl, by omega, a⟩
  · exact ⟨i+1, by omega, by omega, b⟩
  · exact ⟨i+2, by omega, le_rfl, c⟩

private theorem prepareColumn (h : M ≡ 1 [ZMOD 4]) (j : ℕ) :
    ∃ q, j ≤ q ∧ q ≤ j+1 ∧ M ≡ -3*(-3)^q [ZMOD 8] := by
  have low : (-3:ℤ)^j ≡ 1 [ZMOD 4] := by
    simpa using (show (-3:ℤ) ≡ 1 [ZMOD 4] by decide).pow j
  have ready : M ≡ -3*(-3)^j [ZMOD 8] ∨ M ≡ -3*(-3)^(j+1) [ZMOD 8] := by
    simp only [Int.ModEq, pow_succ]
    have units := low.eq
    have residue := h.eq
    omega
  rcases ready with a | b
  · exact ⟨j, le_rfl, by omega, a⟩
  · exact ⟨j+1, by omega, le_rfl, b⟩

/-- A solid inner cone without any prescribed exponents or sign of the mass. -/
theorem Cover.solid (cover : Cover board) (ip : 2 ≤ i) (jp : 1 ≤ j)
    (trit : M ≡ 1 [ZMOD 3]) (bits : M ≡ 1 [ZMOD 4])
    (w : 64*|M| ≤ 2^i) (h : 64*|M| ≤ 3^j) :
    ∃ E, Strip (-2) (-3) i j E ∧ M = 4*E+(-3)^j := by
  obtain ⟨p, lo, hi, left⟩ := prepareRow trit i
  obtain ⟨q, low, high, right⟩ := prepareColumn bits j
  have mark := cover.centre (ip.trans lo) (jp.trans low) left right
    (w.trans (pow_le_pow_right₀ (by decide) lo)) (h.trans (pow_le_pow_right₀ (by decide) low))
  obtain ⟨a, b, E, ha, hb, word, mass⟩ := (cover.ink mark).relax hi high
  obtain rfl : i = a := by omega
  obtain rfl : j = b := by omega
  exact ⟨E, word, mass⟩

/-- Compatibility of the low residues and the part of the denominator away from six. -/
def Compatible (x y : ℚ) (m a b : ℕ) : Prop :=
  ∀ i j : ℕ, 2 ≤ i → 1 ≤ j → i ≡ a [MOD m] → j ≡ b [MOD m] →
    ∃ M : ℤ, M ≡ 1 [ZMOD 3] ∧ M ≡ 1 [ZMOD 4] ∧
      (M:ℚ) = 4*(-2)^i*x - (-3)^j*(4*y-1)

variable {x y : ℚ} {m a b : ℕ}

private theorem phase (m i a : ℕ) : (-1:ℚ)^(m*2*i+a) = (-1)^a := by
  have even : Even (m*2*i) := Even.mul_right (Even.mul_left (by decide : Even 2) m) i
  rw [pow_add, even.neg_one_pow, one_mul]

private theorem land (cover : Cover board) (ip : 2 ≤ i) (jp : 1 ≤ j)
    (trit : M ≡ 1 [ZMOD 3]) (bits : M ≡ 1 [ZMOD 4])
    (eq : (M:ℚ) = 4*(-2)^i*x - (-3)^j*(4*y-1))
    (left : (-1:ℚ)^i = (-1)^a) (right : (-1:ℚ)^j = (-1)^b)
    {r s : ℚ} (hr : r = 64*(4*(-1)^a*x)) (hs : s = 64*((-1)^b*(4*y-1)))
    (gap : 0 < s-2^i/3^j*r ∧ 4*(s-2^i/3^j*r) ≤ 3*(2^i/3^j) ∧
      40*(s-2^i/3^j*r) ≤ 9) :
    ∃ E : ℤ, Strip (-2) (-3) i j E ∧ (-2)^i*x = (-3)^j*y+E := by
  have value : -64*(M:ℚ) = (s-2^i/3^j*r)*3^j := by
    rw [eq, hr, hs, neg_pow (2:ℚ) i, neg_pow (3:ℚ) j, left, right]
    field_simp
    ring
  have scale : (0:ℚ) < 3^j := by positivity
  have neg : (M:ℚ) < 0 := by linarith only [value, mul_pos gap.1 scale]
  have w : 64*|M| ≤ 2^i := by
    have bound := mul_le_mul_of_nonneg_right gap.2.1 scale.le
    rw [mul_assoc, mul_assoc, div_mul_cancel₀ _ scale.ne'] at bound
    have small : 64*|(M:ℚ)| ≤ 2^i := by
      rw [abs_of_neg neg]
      linarith only [bound, value, show (0:ℚ) < 2^i by positivity]
    exact_mod_cast small
  have h : 64*|M| ≤ 3^j := by
    have bound := mul_le_mul_of_nonneg_right gap.2.2 scale.le
    rw [mul_assoc] at bound
    have small : 64*|(M:ℚ)| ≤ 3^j := by
      rw [abs_of_neg neg]
      linarith only [bound, value, scale]
    exact_mod_cast small
  obtain ⟨E, word, mass⟩ := cover.solid ip jp trit bits w h
  have balance : (M:ℚ) = 4*E+(-3)^j := by exact_mod_cast mass
  exact ⟨E, word, by linarith only [balance, eq]⟩

/-- Cancelling signs give hits in every compatible pair of count progressions. -/
theorem Cover.align (cover : Cover board) (compat : Compatible x y m a b) (step : 0 < m)
    (sign : 0 < ((-1)^a*x)*((-1)^b*(4*y-1))) (start : ℕ) :
    ∃ i j, i ≡ a [MOD m] ∧ j ≡ b [MOD m] ∧ start ≤ i ∧ start ≤ j ∧
      ∃ E : ℤ, Strip (-2) (-3) i j E ∧ (-2)^i*x = (-3)^j*y+E := by
  have pos : 0 < (64*(4*(-1)^a*x))*(64*((-1)^b*(4*y-1))) := by
    linear_combination 16384 * sign
  obtain ⟨l, h, lp, gap, small⟩ := opening pos
  obtain ⟨i, j, hi, hj, lower, upper⟩ :=
    Ferrers.rationalPowerRatios a b (start+2) (by positivity : 0 < m*2) lp gap
  have il := hi.trans (Nat.le_mul_of_pos_left i (by positivity : 0 < m*2))
  have jl := hj.trans (Nat.le_mul_of_pos_left j (by positivity : 0 < m*2))
  have left : m*2*i+a ≡ a [MOD m] := by rw [mul_assoc]; exact Nat.ModEq.modulus_mul_add
  have right : m*2*j+b ≡ b [MOD m] := by rw [mul_assoc]; exact Nat.ModEq.modulus_mul_add
  obtain ⟨M, trit, bits, eq⟩ := compat _ _ (by omega) (by omega) left right
  exact ⟨_, _, left, right, by omega, by omega, land cover (by omega) (by omega)
    trit bits eq (phase m i a) (phase m j b) rfl rfl (small _ lower upper)⟩

/-- Integer paths in the original direction, with halving only at even inputs. -/
inductive Walk (y : ℤ) : ℕ → ℕ → ℤ → Prop
  | start : Walk y 0 0 y
  | half {i j z} : Walk y i j (-2*z) → Walk y (i+1) j z
  | turn {i j z} : Walk y i j z → Walk y i (j+1) (1-3*z)

private theorem reverse (word : Strip (-2) (-3) i j E) {x y z : ℤ}
    (hit : (-2)^i*x = (-3)^j*y+E) (past : Walk z a b y) : Walk z (a+i) (b+j) x := by
  induction word generalizing a b y with
  | empty =>
    have eq : x = y := by simpa using hit
    simpa [eq] using past
  | @scale i j u _ ih =>
    have odd : (-3:ℤ)^j ≡ 1 [ZMOD 2] := by
      simpa using (show (-3:ℤ) ≡ 1 [ZMOD 2] by decide).pow j
    have eq : (-3:ℤ)^j*y = 2*(u-(-2)^i*x) := by
      rw [pow_succ] at hit
      linarith only [hit]
    have even := odd.mul_right y
    rw [eq, one_mul] at even
    obtain ⟨t, ht⟩ := Int.modEq_zero_iff_dvd.mp
      (even.symm.trans (Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)))
    have step : Walk z (a+1) b (-t) := by
      refine .half ?_
      rwa [show -2 * -t = y by rw [ht]; ring]
    have sub : (-2)^i*x = (-3)^j*(-t)+u := by
      rw [pow_succ, ht] at hit
      linarith only [hit]
    simpa only [show a+1+i = a+(i+1) by omega] using ih sub step
  | @peel i j u _ ih =>
    have sub : (-2)^i*x = (-3)^j*(1-3*y)+u := by
      rw [pow_succ] at hit
      linarith only [hit]
    simpa only [show b+1+j = b+(j+1) by omega] using ih sub past.turn

private theorem integral {x : ℤ} (trit : x ≡ 1 [ZMOD 3]) (y : ℤ) :
    Compatible x y m a b := by
  intro i j _ jp _ _
  refine ⟨4*(-2)^i*x - (-3)^j*(4*y-1), ?_, ?_, by push_cast; rfl⟩
  · have low : 4*(-2)^i*x ≡ 1 [ZMOD 3] := by
      have h := (show (4:ℤ) ≡ 1 [ZMOD 3] by decide).mul
        ((show (-2:ℤ) ≡ 1 [ZMOD 3] by decide).pow i)
      simpa using h.mul trit
    have factor : (3:ℤ) ∣ (-3)^j :=
      dvd_trans (by decide : (3:ℤ) ∣ -3) (dvd_pow_self (-3) (by omega : j ≠ 0))
    have high : (-3:ℤ)^j*(4*y-1) ≡ 0 [ZMOD 3] :=
      Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left factor _)
    simpa using low.sub high
  · have low : 4*(-2)^i*x ≡ 0 [ZMOD 4] :=
      Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    have high : (4*y-1) ≡ -1 [ZMOD 4] := Int.modEq_iff_dvd.mpr ⟨-y, by ring⟩
    simpa using low.sub (((show (-3:ℤ) ≡ 1 [ZMOD 4] by decide).pow j).mul high)

/-- Every integer reaches every integer congruent to one modulo three,
with arbitrarily many uses of both letters. -/
theorem Cover.integers (cover : Cover board) {x : ℤ} (trit : x ≡ 1 [ZMOD 3]) (y : ℤ)
    (start : ℕ) : ∃ i j, start ≤ i ∧ start ≤ j ∧ Walk y i j x := by
  have nz : x*(4*y-1) ≠ 0 := by
    have residue := trit.eq
    exact mul_ne_zero (by omega) (by omega)
  obtain ⟨a, sign⟩ : ∃ a : ℕ, 0 < ((-1)^a*(x:ℚ))*((-1)^0*(4*(y:ℚ)-1)) := by
    rcases lt_or_gt_of_ne nz with neg | pos
    · refine ⟨1, ?_⟩
      have bound : (x:ℚ)*(4*y-1) < 0 := by exact_mod_cast neg
      simpa using neg_pos.mpr bound
    · refine ⟨0, ?_⟩
      simpa using (show 0 < (x:ℚ)*(4*y-1) by exact_mod_cast pos)
  obtain ⟨i, j, _, _, lo, hi, E, word, hit⟩ :=
    cover.align (integral trit y) (by decide : 0 < 1) sign start
  have eq : (-2)^i*x = (-3)^j*y+E := by exact_mod_cast hit
  exact ⟨i, j, lo, hi, by simpa using reverse word eq .start⟩

end MatrixMortality.ReadyCuts
