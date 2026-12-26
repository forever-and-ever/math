import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith

/-!
# The last peak of a backwards affine search

Normalize logarithmic size so undoing the contraction adds one.
The two denominator depths are clipped below at zero. A forward
inequality prevents large first depth at small real size. A second
inequality forces every sufficiently large backwards peak to have
passed through a large point at small depth.
-/

namespace MatrixMortality.ReversePeaks

open Relation

/-- The three unbounded coordinates of an orbit in the positive ray. -/
structure Point where
  /-- Logarithm of the real coordinate, possibly negative. -/
  height : ℝ
  /-- Denominator depth at primes of the contraction numerator. -/
  d : ℝ
  /-- Denominator depth at primes of the contraction denominator. -/
  e : ℝ
  /-- Integral points have depth zero. -/
  dpos : 0 ≤ d
  /-- Integral points have depth zero. -/
  epos : 0 ≤ e

/-- Undo multiplications with depth ratios r and s and log expansion L.
The translated step starts above one, even when it ends below one. -/
inductive Step (r s L : ℝ) (x y : Point) : Prop where
  | rise (h : y.height = x.height + 1) (down : 0 < x.d → x.d + 1 ≤ y.d)
      (up : y.e ≤ max (x.e - 1) 0)
  | fall (h : L + max y.height 0 ≤ x.height) (down : x.d ≤ y.d + r)
      (up : y.e ≤ x.e + s)

variable {r s L K c : ℝ} {x y z : Point}

/-- Forward pruning inequality; K accounts for the source. -/
def Guard (r L K : ℝ) (x : Point) : Prop := L*x.d ≤ K + r * max x.height 0

/-- Every genuine forward path preserves the pruning inequality. -/
theorem Guard.forward (rp : 0 ≤ r) (gap : r < L) (kp : 0 ≤ K)
    (path : ReflTransGen (Step r s L) x y) (start : Guard r L K y) :
    Guard r L K x := by
  induction path with
  | refl => exact start
  | @tail a b _ edge ih =>
    refine ih ?_
    have paid : L*b.d ≤ K + r * max b.height 0 := start
    unfold Guard
    cases edge with
    | rise h down up =>
      have size : max b.height 0 ≤ max a.height 0 + 1 :=
        max_le (by linarith only [h, le_max_left a.height 0])
          (by linarith only [le_max_right a.height 0])
      rcases le_or_gt a.d 0 with shallow | deep
      · exact (mul_nonpos_of_nonneg_of_nonpos (rp.trans gap.le) shallow).trans
          (add_nonneg kp (mul_nonneg rp (le_max_right _ _)))
      · have depth := mul_le_mul_of_nonneg_left (down deep) (rp.trans gap.le)
        linarith only [paid, gap, depth, mul_le_mul_of_nonneg_left size rp]
    | fall h down up =>
      have size := h.trans (le_max_left a.height 0)
      have depth := mul_le_mul_of_nonneg_left down (rp.trans gap.le)
      linarith only [paid, depth, mul_le_mul_of_nonneg_left size rp]

/-- The only region where the score can gain on a step. -/
def Gate (x : Point) : Prop := x.d = 0 ∧ x.e ≤ 1

/-- A charge c greater than one makes the loss strict off the gate. -/
def score (c : ℝ) (x : Point) : ℝ := x.height + c*(x.e-x.d)

private theorem toll (edge : Step r s L x y) (cp : 1 ≤ c)
    (balance : c*(r+s) + (c-1) ≤ L) :
    score c y + (c-1) ≤ score c x + c ∧
    (¬ Gate x → score c y + (c-1) ≤ score c x) := by
  have live : 0 ≤ c := by linarith only [cp]
  suffices closed : score c y + (c-1) ≤ score c x ∨
      Gate x ∧ score c y + (c-1) ≤ score c x + c by
    rcases closed with low | ⟨gate, high⟩
    · exact ⟨low.trans (le_add_of_nonneg_right live), fun _ => low⟩
    · exact ⟨high, fun skip => (skip gate).elim⟩
  unfold score
  cases edge with
  | fall h down up =>
    have depth : y.e - y.d ≤ x.e - x.d + (r+s) := by linarith only [up, down]
    exact .inl (by linarith only [balance, h, le_max_left y.height 0,
      mul_le_mul_of_nonneg_left depth live])
  | rise h down up =>
    have empty := max_le (show x.e - 1 ≤ x.e by linarith) x.epos
    have weak : y.e - y.d ≤ x.e - x.d := by
      rcases x.dpos.eq_or_lt with zero | deep
      · linarith only [up, empty, zero, y.dpos]
      · linarith only [up, empty, down deep]
    by_cases gate : Gate x
    · exact .inr ⟨gate, by linarith only [h, mul_le_mul_of_nonneg_left weak live]⟩
    · have loss : y.e - y.d ≤ x.e - x.d - 1 := by
        rcases x.dpos.eq_or_lt with bare | deep
        · have full : 1 ≤ x.e := le_of_not_ge fun small => gate ⟨bare.symm, small⟩
          have spent := up.trans (max_le le_rfl (by linarith only [full]))
          linarith only [spent, bare, y.dpos]
        · linarith only [up, empty, down deep]
      exact .inl (by linarith only [h, mul_le_mul_of_nonneg_left loss live])

-- A repeated mark can recover at most one charge since its first use.
-- Charge the outgoing step once more; no subsequent visit costs anything.
private theorem distinct {N : ℕ} (P : ℕ → Prop) (mark : ℕ → ℝ) (f : ℕ → ℝ)
    (cp : 0 ≤ c) (paid : ∀ i < N, f (i+1) ≤ f i + c)
    (quiet : ∀ i < N, ¬ P i → f (i+1) ≤ f i)
    (again : ∀ i j, i ≤ j → j < N → P i → P j → mark i = mark j → f j ≤ f i + c)
    (S : Finset ℝ) (cover : ∀ i < N, P i → mark i ∈ S) :
    f N ≤ f 0 + 2*c*S.card := by
  classical
  induction N using Nat.strong_induction_on generalizing S with
  | h n ih =>
    rcases n with _ | n
    · exact le_add_of_nonneg_right (by positivity)
    · by_cases gate : P n
      · have visit : ∃ i, i ≤ n ∧ P i ∧ mark i = mark n := ⟨n, le_rfl, gate, rfl⟩
        let i := Nat.find visit
        obtain ⟨le, first, same⟩ := Nat.find_spec visit
        have past : i < n + 1 := Nat.lt_succ_of_le le
        have smaller : ∀ t < i, P t → mark t ∈ S.erase (mark n) := by
          intro t before yes
          have different : mark t ≠ mark n :=
            fun eq => Nat.find_min visit before ⟨before.le.trans le, yes, eq⟩
          exact Finset.mem_erase.mpr ⟨different, cover t (before.trans past) yes⟩
        have bill := ih i past (fun t ht => paid t (ht.trans past))
          (fun t ht => quiet t (ht.trans past))
          (fun u v huv hv => again u v huv (hv.trans past)) _ smaller
        have count : ((S.erase (mark n)).card : ℝ) + 1 = S.card := by
          exact_mod_cast Finset.card_erase_add_one (cover n (Nat.lt_succ_self _) gate)
        have loop := again i n le (Nat.lt_succ_self _) first gate same
        linarith only [paid n (Nat.lt_succ_self _), loop, bill, congrArg (2*c * ·) count]
      · have prior := ih n (Nat.lt_succ_self _)
          (fun t ht => paid t (Nat.lt_succ_of_lt ht))
          (fun t ht => quiet t (Nat.lt_succ_of_lt ht))
          (fun u v huv hv => again u v huv (Nat.lt_succ_of_lt hv)) S
          (fun t ht => cover t (Nat.lt_succ_of_lt ht))
        exact (quiet n (Nat.lt_succ_self _) gate).trans prior

/-- Distinct marks, not the number of gate visits, pay for a reverse
walk. The mark advances by one on a rise and drops by i/j on a fall;
only the corresponding one-step height inequality is needed. -/
theorem block {N : ℕ} (p : ℕ → Point) (mark : ℕ → ℝ) (cp : 1 ≤ c)
    (balance : c*(r+s) + (c-1) ≤ L)
    (edges : ∀ i < N, Step r s L (p i) (p (i+1)))
    (winding : ∀ i < N, (p (i+1)).height + (c-1) ≤
      (p i).height + c*(mark (i+1) - mark i))
    (S : Finset ℝ) (cover : ∀ i < N, Gate (p i) → mark i ∈ S) :
    score c (p N) + (c-1)*N ≤ score c (p 0) + 2*c*S.card := by
  let f (i : ℕ) := score c (p i) + (c-1)*i
  let g (i : ℕ) := (p i).height + (c-1)*i - c*mark i
  have live : 0 ≤ c := by linarith only [cp]
  have paid : ∀ i < N, f (i+1) ≤ f i + c ∧ (¬ Gate (p i) → f (i+1) ≤ f i) := by
    intro i hi
    obtain ⟨one, zero⟩ := toll (edges i hi) cp balance
    simp only [f, Nat.cast_add, Nat.cast_one]
    exact ⟨by linarith only [one], fun no => by linarith only [zero no]⟩
  have drop : ∀ i j, i ≤ j → j < N → g j ≤ g i := by
    intro i j le
    induction le with
    | refl => exact fun _ => le_rfl
    | @step k _ ih =>
      intro hk
      have before := Nat.lt_of_succ_lt hk
      have step : g (k+1) ≤ g k := by
        simp only [g, Nat.cast_add, Nat.cast_one]
        linarith only [winding k before]
      exact step.trans (ih before)
  have again : ∀ i j, i ≤ j → j < N → Gate (p i) → Gate (p j) →
      mark i = mark j → f j ≤ f i + c := by
    intro i j le hj first last same
    have debt : (p j).e - (p j).d ≤ (p i).e - (p i).d + 1 := by
      linarith only [first.1, last.2, (p i).epos, (p j).dpos]
    have room := drop i j le hj
    simp only [g, same] at room
    simp only [f, score]
    linarith only [room, mul_le_mul_of_nonneg_left debt live]
  have result := distinct (fun i => Gate (p i)) mark f live
    (fun i hi => (paid i hi).1) (fun i hi => (paid i hi).2) again S cover
  simpa only [f, Nat.cast_zero, mul_zero, add_zero] using result

/-- A uniform score bound and the forward guard bound first the real
coordinate and then both depths. -/
theorem bounded (rp : 0 ≤ r) (sp : 0 ≤ s) (cp : 0 ≤ c) (gap : c*r < L)
    (drift : s ≤ L) {C : ℝ} (cap : 0 ≤ C) (z : Point) :
    ∃ B : ℝ, ∀ y, ReflTransGen (fun x y => Step r s L x y ∧
      Guard r L K y ∧ score c y ≤ C) z y → y.height ≤ B ∧ y.d ≤ B ∧ y.e ≤ B := by
  let D := max z.d ((K + r*C)/(L-c*r))
  let H := max z.height (C+c*D)
  let reach := ReflTransGen (fun x y => Step r s L x y ∧ Guard r L K y ∧ score c y ≤ C) z
  have real : ∀ x, reach x → x.height ≤ H ∧ x.d ≤ D := by
    intro x path
    cases path with
    | refl => exact ⟨le_max_left _ _, le_max_left _ _⟩
    | tail _ edge =>
      have paid : L*x.d ≤ K + r * max x.height 0 := edge.2.1
      have weight : x.height + c*(x.e-x.d) ≤ C := edge.2.2
      have room : x.height ≤ C + c*x.d := by
        linarith only [weight, mul_nonneg cp x.epos]
      have size := max_le room (add_nonneg cap (mul_nonneg cp x.dpos))
      have bill := mul_le_mul_of_nonneg_left size rp
      have debt : x.d ≤ D :=
        le_max_of_le_right ((le_div_iff₀ (sub_pos.mpr gap)).mpr (by linarith only [paid, bill]))
      exact ⟨le_max_of_le_right (room.trans (add_le_add_right
        (mul_le_mul_of_nonneg_left debt cp) C)), debt⟩
  let M := max (z.height + z.e) (H+1)
  have account : ∀ x, reach x → x.height + x.e ≤ M ∧ x.e ≤ max z.e (M+s) := by
    intro x path
    induction path with
    | refl => exact ⟨le_max_left _ _, le_max_left _ _⟩
    | @tail a b past edge ih =>
      cases edge.1 with
      | rise h down up =>
        rcases le_total (a.e - 1) 0 with small | full
        · have empty := up.trans (max_le small le_rfl)
          have size := (real a past).1
          exact ⟨le_max_of_le_right (by linarith only [empty, h, size]),
            (empty.trans a.epos).trans ih.2⟩
        · have spent := up.trans (max_le le_rfl full)
          exact ⟨by linarith only [spent, h, ih.1], le_trans (by linarith only [spent]) ih.2⟩
      | fall h down up =>
        have size := le_max_left b.height 0
        have threshold := le_max_right b.height 0
        exact ⟨by linarith only [up, h, size, ih.1, drift],
          le_max_of_le_right (by linarith only [up, h, threshold, ih.1, drift, sp])⟩
  refine ⟨max (max H D) (max z.e (M+s)), ?_⟩
  intro y path
  exact ⟨le_max_of_le_left (le_max_of_le_left (real y path).1),
    le_max_of_le_left (le_max_of_le_right (real y path).2),
    le_max_of_le_right (account y path).2⟩

end MatrixMortality.ReversePeaks
