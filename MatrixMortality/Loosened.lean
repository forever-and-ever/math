import MatrixMortality.FerrersCover
import MatrixMortality.PowerRatios

/-!
# Every target prime to three is reachable in the loosened Collatz graph

Conditional only on the finite cover. Choose two offsets for the letter
counts, then two rectangle sides. The first choice sets a residue and
nearly balances the endpoints. The second puts both real coordinates
in the same small window. Neither count needs an upper bound.
-/

namespace MatrixMortality.Ferrers

private theorem ratios (a b start : ℕ) {m : ℕ} (step : 0 < m) {l h : ℚ}
    (pos : 0 < l) (interval : l < h) :
    ∃ i j : ℕ, start ≤ i ∧ start ≤ j ∧
      l < (2:ℚ)^(m*i+a)/3^(m*j+b) ∧ (2:ℚ)^(m*i+a)/3^(m*j+b) < h := by
  obtain ⟨i, j, left, right, lo, hi⟩ := powerRatios a b start step
    (show 0 < (l:ℝ) by exact_mod_cast pos) (Rat.cast_lt.mpr interval)
  refine ⟨i, j, left, right, Rat.cast_lt (K := ℝ) |>.mp ?_, Rat.cast_lt (K := ℝ) |>.mp ?_⟩
  · push_cast
    exact lo
  · push_cast
    exact hi

private theorem inverse : ∀ u : Fin 81, u.val%3 ≠ 0 →
    ∃ a : Fin 54, (2^a.val*u.val)%81=1 := by decide +kernel

private theorem phase {x : ℕ} (unit : x%3 ≠ 0) :
    ∃ a : ℕ, ∀ i : ℕ, 2^(54*i+a)*x ≡ 1 [MOD 81] := by
  obtain ⟨a, ha⟩ := inverse ⟨x%81, Nat.mod_lt _ (by decide)⟩
    (by change x%81%3 ≠ 0; rwa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 81)])
  have align : 2^a.val*x ≡ 1 [MOD 81] :=
    ((Nat.mod_modEq x 81).symm.mul_left _).trans ha
  refine ⟨a.val, fun i => ?_⟩
  rw [pow_add, pow_mul, mul_assoc]
  simpa only [one_pow, mul_one] using (show 2^54 ≡ 1 [MOD 81] by decide).pow i |>.mul align

private theorem prepare {x : ℕ} (unit : x%3 ≠ 0) (y : ℕ) :
    ∃ a b : ℕ, 2^a*x ≡ 1 [MOD 81] ∧ 2000 < 2^a*x ∧
      999*(2^a*x) < 1000*(3^b*(2*y+1)) ∧ 1000*(3^b*(2*y+1)) < 1001*(2^a*x) := by
  obtain ⟨a, align⟩ := phase unit
  have xp : 0 < x := by omega
  let t := 2*y+1
  have tp : 0 < t := Nat.succ_pos _
  have interval : 1000*(t:ℚ)/(1001*x) < 1000*(t:ℚ)/(999*x) :=
    div_lt_div_of_pos_left (by positivity) (by positivity)
      (by linarith only [show 0 < (x:ℚ) by positivity])
  obtain ⟨i, j, far, _, lo, hi⟩ := ratios a 0 1 (by decide : 0 < 54) (by positivity) interval
  simp only [Nat.add_zero] at lo hi
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at lo hi
  refine ⟨54*i+a, 54*j, align i, ?_, ?_, ?_⟩
  · exact lt_of_lt_of_le (by decide : 2000 < 2^11) ((Nat.pow_le_pow_right
      (by decide : 0 < 2) (show 11 ≤ 54*i+a by omega)).trans (Nat.le_mul_of_pos_right _ xp))
  · change 999*(2^(54*i+a)*x) < 1000*(3^(54*j)*t)
    norm_cast at hi
    linarith only [hi]
  · change 1000*(3^(54*j)*t) < 1001*(2^(54*i+a)*x)
    norm_cast at lo
    linarith only [lo]

private theorem scale {r s t : ℚ} (large : 2000 < r) (left : 999*r < 1000*s)
    (right : 1000*s < 1001*r) (lo : (s+111/100)/r < t) (hi : t < (s+112/100)/r) :
    Window ((t*r-s)/t) ∧ Window (t*r-s) := by
  have rp : 0 < r := by linarith
  rw [div_lt_iff₀ rp] at lo
  rw [lt_div_iff₀ rp] at hi
  have lower : 998/1000 < t := lt_of_mul_lt_mul_right (by linarith only [lo, left, large]) rp.le
  have upper : t < 1002/1000 := lt_of_mul_lt_mul_right (by linarith only [hi, right, large]) rp.le
  have tp : 0 < t := by linarith only [lower]
  unfold Window
  rw [lt_div_iff₀ tp, div_lt_iff₀ tp]
  constructor <;> constructor <;> linarith only [lo, hi, lower, upper]

private theorem target (start c d : ℕ) {m : ℕ} (step : 0 < m) {r s : ℕ} (large : 2000 < r)
    (left : 999*r < 1000*s) (right : 1000*s < 1001*r) :
    ∃ P Q n : ℕ, P ≡ c [MOD m] ∧ Q ≡ d [MOD m] ∧
      start < P ∧ start ≤ Q ∧ 4 ≤ Q ∧ 20000 ≤ n ∧
      Window ((n:ℚ)/2^P) ∧ Window ((n:ℚ)/3^Q) ∧ 2^P*r = n + 3^Q*s := by
  have rp : 0 < r := by omega
  have interval : ((s:ℚ)+111/100)/r < (s+112/100)/r :=
    div_lt_div_of_pos_right (by linarith) (by positivity)
  obtain ⟨i, j, w, h, lo, hi⟩ := ratios c d (start+16) step (by positivity) interval
  let P := m*i+c
  let Q := m*j+d
  have wp : start+16 ≤ P := w.trans ((Nat.le_mul_of_pos_left i step).trans (Nat.le_add_right _ _))
  have hq : start+16 ≤ Q := h.trans ((Nat.le_mul_of_pos_left j step).trans (Nat.le_add_right _ _))
  obtain ⟨x, y⟩ := scale (by exact_mod_cast large) (by exact_mod_cast left)
    (by exact_mod_cast right) lo hi
  have le : 3^Q*s ≤ 2^P*r := by
    have pos : (s:ℚ) < 2^P/3^Q*r := by linarith only [y.1]
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity), mul_comm (s:ℚ)] at pos
    exact_mod_cast pos.le
  obtain ⟨n, eq⟩ := Nat.exists_eq_add_of_le le
  rw [add_comm] at eq
  have yeq : (2:ℚ)^P/3^Q*r-s = n/3^Q := by
    have sum : (2:ℚ)^P*r = n + 3^Q*s := by exact_mod_cast eq
    rw [div_mul_eq_mul_div, sum]
    field_simp
    ring
  rw [yeq] at x y
  have xe : (n:ℚ)/3^Q/(2^P/3^Q) = n/2^P := by field_simp
  rw [xe] at x
  refine ⟨P, Q, n, Nat.ModEq.modulus_mul_add, Nat.ModEq.modulus_mul_add, by omega,
    by omega, by omega, ?_, x, y, eq⟩
  have high : (20000:ℕ) ≤ 2^P := (by decide : 20000 ≤ 2^16).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have lt : (2:ℚ)^P < n := by
    have more := (lt_div_iff₀ (by positivity)).mp x.1
    linarith only [more, show 0 < (2:ℚ)^P by positivity]
  exact high.trans (by exact_mod_cast lt.le)

private theorem translate {m : ℕ} (step : 0 < m) (a i : ℕ) :
    ∃ p, p + a ≡ i [MOD m] := by
  have le := Nat.le_mul_of_pos_left a step
  refine ⟨m*a+i-a, ?_⟩
  rw [Nat.sub_add_cancel (by omega)]
  exact Nat.ModEq.modulus_mul_add

variable {s : Board}

/-- In the graph with halving on evens and unrestricted tripling plus one,
every start reaches every target prime to three with both move counts
as large as requested, in any two prescribed residue classes.
The premise is the finite board check. -/
theorem Cover.communication (cover : Cover s) {x : ℕ} (unit : x%3 ≠ 0) (y start : ℕ)
    {m : ℕ} (step : 0 < m) (u v : ℕ) :
    ∃ i j, i ≡ u [MOD m] ∧ j ≡ v [MOD m] ∧ start ≤ i ∧ start ≤ j ∧ Walk 2 3 1 y i j x := by
  obtain ⟨a, b, align, large, left, right⟩ := prepare unit y
  obtain ⟨c, hc⟩ := translate step a (u+1)
  obtain ⟨d, hd⟩ := translate step b v
  obtain ⟨P, Q, n, pc, qd, w, h, height, floor, X, Y, eq⟩ :=
    target start c d step large left right
  have zero : 3^Q * (3^b * (2*y+1)) ≡ 0 [MOD 81] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 height) _)
  have residue : n ≡ 2^P [MOD 81] := by
    have sum := align.mul_left (2^P)
    rw [eq, mul_one] at sum
    simpa only [add_zero] using ((zero.add_left n).symm.trans sum)
  have odd : Odd n := by
    have even : Even (2^P*(2^a*x)) :=
      ((by decide : Even (2:ℕ)).pow_of_ne_zero (by omega : P ≠ 0)).mul_right _
    rw [eq, Nat.even_add] at even
    have three : Odd (3:ℕ) := by decide
    exact Nat.not_even_iff_odd.mp fun hn => Nat.not_even_iff_odd.mpr
      (three.pow.mul (three.pow.mul (by rw [Nat.odd_iff]; omega))) (even.mp hn)
  have phaseP : P+a-1 ≡ u [MOD m] := by
    apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ P+a)]
    exact (pc.add_right a).trans hc
  refine ⟨P+a-1, Q+b, phaseP, (qd.add_right b).trans hd, by omega, by omega,
    (cover.patch floor X Y residue odd).connect (by omega) (by omega) ?_⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ P+a), pow_add, pow_add, mul_assoc, mul_assoc (3^Q)]
  exact eq

end MatrixMortality.Ferrers
