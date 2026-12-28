import MatrixMortality.DyadicEscape
import Mathlib.RingTheory.Coprime.Basic

/-!
# Avoiding the unit numerator at four

For the maps adding two and sending x to 4/(x+1), the fraction 5/3
reaches every positive reduced odd-over-odd fraction with both entries
greater than one. When the small remainder is one, take the other one,
magnify the difference by neutral turns and change the division.
-/

namespace MatrixMortality.DyadicEscape.Four

variable {a b c d j : ℤ}

/-- One entry counts the shifts before a turn. Read from output to input. -/
def undo (a b : ℤ) : List ℕ → ℤ × ℤ
  | [] => (a, b)
  | n :: w => undo (4*b - (2*(n : ℤ)+1)*a) a w

private theorem linear (s t : ℤ) (w : List ℕ) {u v : ℤ}
    (top : s*a + t*c = u) (bot : s*b + t*d = v) :
    let x := undo a b w
    let y := undo c d w
    let z := undo u v w
    s*x.1 + t*y.1 = z.1 ∧ s*x.2 + t*y.2 = z.2 := by
  induction w generalizing a b c d u v with
  | nil => exact ⟨top, bot⟩
  | cons n w ih =>
    have step : s*(4*b-(2*(n : ℤ)+1)*a) + t*(4*d-(2*(n : ℤ)+1)*c) =
        4*v-(2*(n : ℤ)+1)*u := by rw [← top, ← bot]; ring
    exact ih step top

private theorem blend (s t k : ℤ) (w : List ℕ) {u v : ℤ}
    (top : s*a + t*c = k*u) (bot : s*b + t*d = k*v) :
    let x := undo a b w
    let y := undo c d w
    let z := undo u v w
    s*x.1 + t*y.1 = k*z.1 ∧ s*x.2 + t*y.2 = k*z.2 := by
  have left := linear s t w top bot
  have right := linear k 0 w (c := 0) (d := 0)
    (show k*u+0*0 = k*u by ring) (show k*v+0*0 = k*v by ring)
  simp only [zero_mul, add_zero] at right
  exact ⟨left.1.trans right.1.symm, left.2.trans right.2.symm⟩

private def Fits (p : ℤ) (x : ℤ × ℤ) : Prop :=
  p ≤ 560*x.1 ∧ 101*x.1 ≤ 10*p ∧ x.1 ≤ x.2

private instance (p : ℤ) (x : ℤ × ℤ) : Decidable (Fits p x) := by
  unfold Fits
  infer_instance

private theorem segment {l h : ℤ} (w : List ℕ)
    (lo : Fits (5*l) (undo (l-40) (l+10) w))
    (hi : Fits (5*h) (undo (h-40) (h+10) w))
    (lt : l < h) (left : l*(b-a) ≤ 10*(a+4*b)) (right : 10*(a+4*b) ≤ h*(b-a)) :
    Fits (a+4*b) (undo a b w) := by
  let s := h*(b-a)-10*(a+4*b)
  let t := 10*(a+4*b)-l*(b-a)
  let k := 50*(h-l)
  have hs : 0 ≤ s := sub_nonneg.mpr right
  have ht : 0 ≤ t := sub_nonneg.mpr left
  have hk : 0 < k := by unfold k; omega
  have eq := blend s t k w
    (show s*(l-40)+t*(h-40) = k*a by unfold s t k; ring)
    (show s*(l+10)+t*(h+10) = k*b by unfold s t k; ring)
  have price : s*(5*l)+t*(5*h) = k*(a+4*b) := by unfold s t k; ring
  refine ⟨(mul_le_mul_iff_right₀ hk).mp ?_, (mul_le_mul_iff_right₀ hk).mp ?_,
    (mul_le_mul_iff_right₀ hk).mp ?_⟩
  · linarith only [price, eq.1, mul_le_mul_of_nonneg_left lo.1 hs,
      mul_le_mul_of_nonneg_left hi.1 ht]
  · linarith only [price, eq.1, mul_le_mul_of_nonneg_left lo.2.1 hs,
      mul_le_mul_of_nonneg_left hi.2.1 ht]
  · linarith only [eq.1, eq.2, mul_le_mul_of_nonneg_left lo.2.2 hs,
      mul_le_mul_of_nonneg_left hi.2.2 ht]

private def covers (l : ℤ) : List (ℤ × List ℕ) → Bool
  | [] => decide (11520 ≤ l)
  | (h, w) :: rows =>
    decide (l < h ∧ Fits (5*l) (undo (l-40) (l+10) w) ∧
      Fits (5*h) (undo (h-40) (h+10) w)) && covers h rows

private theorem cover {l : ℤ} {rows : List (ℤ × List ℕ)} (valid : covers l rows = true)
    (left : l*(b-a) < 10*(a+4*b)) (right : 10*(a+4*b) ≤ 11520*(b-a)) (ord : a < b) :
    ∃ w, Fits (a+4*b) (undo a b w) := by
  induction rows generalizing l with
  | nil =>
    have endpt := of_decide_eq_true (show decide (11520 ≤ l) = true from valid)
    have le := mul_le_mul_of_nonneg_right endpt (sub_nonneg.mpr ord.le)
    exact (left.not_ge (right.trans le)).elim
  | cons row rows ih =>
    obtain ⟨h, w⟩ := row
    obtain ⟨check, rest⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨lt, lo, hi⟩ := of_decide_eq_true check
    rcases le_or_gt (10*(a+4*b)) (h*(b-a)) with here | later
    · exact ⟨w, segment w lo hi lt left.le here⟩
    · exact ih rest later

private def fan : List (ℤ × List ℕ) :=
  [(1130, [1, 1]), (1300, [0, 0, 7]), (1320, [1, 1, 2, 0]),
   (1470, [0, 0, 5, 0]), (1610, [1, 1, 3]), (1720, [1, 0, 0, 3]),
   (2020, [1, 1, 1, 0]), (2164, [1, 1, 2, 1]), (2180, [1, 1, 1, 0, 6]),
   (2250, [0, 0, 6, 1, 0]), (2305, [0, 0, 5, 0, 3]), (3320, [0, 0, 6]),
   (3880, [1, 0, 0, 4]), (7410, [1, 1, 0, 0]), (7750, [1, 1, 1, 0, 0, 1]),
   (7920, [0, 0, 4, 0, 11]), (11520, [1, 0, 0, 3, 0])]

private theorem sweep (near : 72*(b-a) < a+4*b) (far : a+4*b ≤ 1152*(b-a))
    (ord : a < b) : ∃ w, Fits (a+4*b) (undo a b w) :=
  cover (l := 720) (rows := fan) (by decide) (by omega) (by omega) ord

private def Ends (m : ℤ) (q : ℤ × ℤ) : Prop :=
  q = (5, 3) ∨ (1 < q.1 ∧ q.1 < m ∧ q.1 ≤ q.2)

private instance (m : ℤ) (q : ℤ × ℤ) : Decidable (Ends m q) := by
  unfold Ends
  infer_instance

private def coversSmall (m : ℤ) : List (List ℕ × List ℕ) → Bool
  | [] => decide (59 ≤ m)
  | (f, g) :: rows =>
    decide (Ends m (undo (2*m-1) (2*m+1) f) ∧ Ends m (undo (2*m+1) (2*m-1) g)) &&
      coversSmall (m+2) rows

private theorem small {m k : ℤ} {rows : List (List ℕ × List ℕ)}
    (valid : coversSmall k rows = true) (start : k ≤ m) (stop : m < 59) (par : m%2 = k%2)
    (side : (a = 2*m-1 ∧ b = 2*m+1) ∨ (a = 2*m+1 ∧ b = 2*m-1)) :
    ∃ w, Ends m (undo a b w) := by
  induction rows generalizing k with
  | nil =>
    have high := of_decide_eq_true (show decide (59 ≤ k) = true from valid)
    omega
  | cons row rows ih =>
    obtain ⟨f, g⟩ := row
    obtain ⟨check, rest⟩ := Bool.and_eq_true_iff.mp valid
    by_cases hk : m = k
    · subst k
      obtain ⟨first, second⟩ := of_decide_eq_true check
      rcases side with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨f, first⟩
      · exact ⟨g, second⟩
    · exact ih rest (by omega) (by omega)

private def starts : List (List ℕ × List ℕ) :=
  [([2, 2], [0, 0, 1, 2, 0, 15, 0, 2, 2]), ([1, 0, 0, 0, 3, 7], [1]),
   ([0, 0], [1, 2, 0]), ([0, 0, 11, 0], [0, 0, 3]),
   ([0, 0, 10, 0, 0], [1, 2, 1]), ([0, 0, 9], [1, 2, 2]),
   ([1, 1], [1, 2]), ([1, 1], [1, 2]),
   ([1, 1], [0, 0, 4]), ([1, 1], [1, 0, 0]),
   ([1, 1], [1, 0, 0]), ([0, 0, 7], [1, 0, 0]),
   ([0, 0, 5, 0], [1, 0, 0]), ([0, 0, 5, 0], [1, 0, 0]),
   ([1, 1, 3], [1, 0, 0]), ([1, 1, 3], [1, 0, 0]),
   ([1, 0, 0, 3], [1, 0, 0]), ([1, 1, 1, 0], [1, 0, 0]),
   ([1, 1, 1, 0], [1, 0, 0, 12]), ([0, 0, 6, 2], [0, 0, 3, 0]),
   ([1, 1, 1, 0, 6], [0, 0, 3, 0]), ([0, 0, 5, 0, 3], [0, 0, 3, 0]),
   ([0, 0, 6], [0, 0, 3, 0]), ([0, 0, 6], [0, 0, 3, 0]),
   ([0, 0, 6], [0, 0, 3, 0]), ([0, 0, 6], [1, 1, 1]),
   ([0, 0, 6], [1, 1, 1]), ([0, 0, 6], [1, 1, 1])]

private theorem startingRows : coversSmall 3 starts = true := by decide

private theorem expand {a b m : ℤ} (big : 59 ≤ m) (price : a+4*b ≤ 10*m+3)
    (enough : 560 < a+4*b) (ord : a < b) (near : 72*(b-a) < a+4*b) :
    ∃ w, Ends m (undo a b w) := by
  by_cases far : a+4*b ≤ 1152*(b-a)
  · obtain ⟨w, bounds⟩ := sweep near far ord
    refine ⟨w, Or.inr ?_⟩
    unfold Fits at bounds
    omega
  · let c := 4*b-3*a
    let d := 4*a-3*c
    have same : d+4*c = a+4*b := by unfold d c; ring
    have grows : c-d = 16*(b-a) := by unfold d c; ring
    obtain ⟨w, exit⟩ := expand (a := d) (b := c) big (by omega) (by omega)
      (by omega) (by omega)
    exact ⟨1 :: 1 :: w, exit⟩
termination_by (a+4*b-1152*(b-a)).toNat
decreasing_by omega

private theorem detour {m : ℤ} (large : 1 < m) (par : m%2 = 1)
    (side : (a = 2*m-1 ∧ b = 2*m+1) ∨ (a = 2*m+1 ∧ b = 2*m-1)) :
    ∃ w, Ends m (undo a b w) := by
  rcases lt_or_ge m 59 with low | high
  · exact small startingRows (by omega) low (by omega) side
  · rcases side with below | above
    · exact expand high (by omega) (by omega) (by omega) (by omega)
    · obtain ⟨w, exit⟩ := expand (a := 4*b-3*a) (b := a) high (by omega)
        (by omega) (by omega) (by omega)
      exact ⟨1 :: w, exit⟩

private theorem copFour (ha : a%2 = 1) : IsCoprime 4 a := by
  have two : IsCoprime 2 a := ⟨-(a/2), 1, by omega⟩
  exact two.mul_left two

private theorem reverseCop (ha : a%2 = 1) (cop : IsCoprime a b)
    (eq : c + j*a = 4*b) : IsCoprime c a := by
  have prod := (copFour ha).mul_left cop.symm
  exact IsCoprime.of_add_mul_right_left (eq.symm ▸ prod : IsCoprime (c+j*a) a)

/-- Positive entries at the far end suffice. The forward steps are positive
and recover every intermediate column exactly. -/
theorem recover (w : List ℕ) (left : a%2 = 1) (right : b%2 = 1) (cop : IsCoprime a b)
    (eq : undo a b w = (c, d)) (hc : 0 < c) (hd : 0 < d) :
    Ready a b ∧ Ready c d ∧ IsCoprime c d ∧ Reach 4 (point c d) (point a b) := by
  induction w generalizing a b with
  | nil =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    have ready : Ready a b := ⟨hc, hd, left, right⟩
    exact ⟨ready, ready, cop, .start⟩
  | cons n w ih =>
    let j := 2*(n : ℤ)+1
    let x := 4*b-j*a
    have hj : 0 < j := by unfold j; omega
    have par : j%2 = 1 := by unfold j; omega
    have rel : x+j*a = 4*b := sub_add_cancel _ _
    have odd : x%2 = 1 := by
      have po := Int.odd_iff.mp ((Int.odd_iff.mpr par).mul (Int.odd_iff.mpr left))
      omega
    obtain ⟨mid, first, primitive, path⟩ := ih odd left (reverseCop left cop rel) eq
    have ha := mid.bottom
    have hb : 0 < b := by
      have pos := add_pos mid.top (mul_pos hj ha)
      omega
    exact ⟨⟨ha, hb, left, right⟩, first, primitive,
      join path (gap (by decide) ha hb hj par rel)⟩

private theorem route (h : Ready a b) (cop : IsCoprime a b) (large : 1 < a)
    (below : a < b) : ∃ w, Ends a (undo a b w) := by
  obtain ⟨j, c, hj, odd, hc, lt, par, rel⟩ := remainder (N := 4) (by decide)
    (by decide) h below.le
  have left := h.left
  have ne : c ≠ a := by
    intro equal
    have one := Int.isUnit_iff.mp ((reverseCop left cop rel).isUnit_of_dvd
      (dvd_of_eq equal))
    omega
  let n := ((j-3)/2).toNat
  have steps : 2*(n : ℤ)+1 = j-2 := by unfold n; omega
  have short (w : List ℕ) : undo a b ((n+1) :: w) = undo c a w := by
    have step : 2*((n+1 : ℕ) : ℤ)+1 = j := by omega
    rw [undo, step, show 4*b-j*a = c by omega]
  have long (w : List ℕ) :
      undo a b (n :: 0 :: w) = undo (2*a-c) (c+2*a) w := by
    have step : 4*b-(j-2)*a = c+2*a := by linarith only [rel]
    rw [undo, steps, step, undo]
    congr 1
    push_cast
    ring
  by_cases unit : c = 1
  · obtain ⟨w, exit⟩ := detour (a := 2*a-c) (b := c+2*a) large left (Or.inl (by omega))
    exact ⟨n :: 0 :: w, (long w).symm ▸ exit⟩
  by_cases other : c = 2*a-1
  · obtain ⟨w, exit⟩ := detour (a := 4*a-c) (b := c) large left (Or.inr (by omega))
    have first : undo c a (0 :: w) = undo (4*a-c) c w := by simp [undo]
    refine ⟨(n+1) :: 0 :: w, ?_⟩
    rw [short, first]
    exact exit
  rcases lt_or_gt_of_ne ne with low | high
  · refine ⟨[n+1], ?_⟩
    rw [short]
    exact Or.inr (show 1 < c ∧ c < a ∧ c ≤ a by omega)
  · refine ⟨[n, 0], ?_⟩
    rw [long]
    exact Or.inr (show 1 < 2*a-c ∧ 2*a-c < a ∧ 2*a-c ≤ c+2*a by omega)

/-- On the open unit interval, large odd remainders can be reflected,
except when the reflection gives one. The detours avoid that exception. -/
theorem interior {a b : ℤ} (h : Ready a b) (cop : IsCoprime a b) (large : 1 < a)
    (lt : a < b) : Reach 4 (point 5 3) (point a b) := by
  obtain ⟨w, exit⟩ := route h cop large lt
  obtain ⟨c, d, eq⟩ : ∃ c d, undo a b w = (c, d) :=
    ⟨_, _, Prod.mk.eta.symm⟩
  rw [eq] at exit
  have ends : (c = 5 ∧ d = 3) ∨ (1 < c ∧ c < a ∧ c ≤ d) := by
    simpa only [Ends, Prod.mk.injEq] using exit
  obtain ⟨_, start, primitive, path⟩ := recover w h.left h.right cop eq
    (by omega) (by omega)
  rcases ends with ⟨rfl, rfl⟩ | ⟨hc, drop, small⟩
  · exact path
  · have ne : c ≠ d := by
      intro equal
      have one := Int.isUnit_iff.mp (primitive.isUnit_of_dvd (dvd_of_eq equal))
      omega
    exact join (interior start primitive hc (lt_of_le_of_ne small ne)) path
termination_by a.toNat
decreasing_by omega

private theorem offset (x : ℤ) (hb : 0 < b) :
    point (x+2*b) b = point x b + 2 := by
  unfold point
  push_cast
  field_simp

private theorem beyond (h : Ready a b) (cop : IsCoprime a b) (large : 1 < b)
    (low : 2*b < a) (high : a < 3*b) : Reach 4 (point 5 3) (point a b) := by
  have left := h.left
  have right := h.right
  by_cases unit : a-2*b = 1
  · have ready : Ready (4*b-a) a := ⟨by omega, h.top, by omega, left⟩
    have prime := reverseCop left cop (j := 1) (c := 4*b-a) (by omega)
    have path := interior ready prime (by omega) (by omega)
    exact join path (gap (j := 1) (by decide) h.top h.bottom (by decide) (by decide)
      (by omega))
  · have ready : Ready (a-2*b) b := ⟨by omega, h.bottom, by omega, right⟩
    have prime := IsCoprime.of_add_mul_right_left
      (show IsCoprime (a-2*b+2*b) b by rwa [sub_add_cancel])
    have path := interior ready prime (by omega) (by omega)
    have eq := offset (a-2*b) h.bottom
    rw [sub_add_cancel] at eq
    rw [eq]
    exact path.shift

private def defect (a b : ℤ) : ℤ := |a*a+a*b-4*b*b|

private theorem growing (lt : b < a) (top : a < 2*b) (pos : 0 < b) :
    (4*b-a+2*a)^2 + 4*defect a b ≤ 4*(a+2*b)^2 := by
  have down := mul_nonneg (sub_nonneg.mpr lt.le) (show 0 ≤ a+b by omega)
  have ab := mul_nonneg (sub_nonneg.mpr lt.le) pos.le
  have bb := sq_nonneg b
  have up := mul_nonneg (sub_nonneg.mpr top.le) (show 0 ≤ a by omega)
  rw [defect, show 4*|a*a+a*b-4*b*b| = |4*(a*a+a*b-4*b*b)| by
    rw [abs_mul, abs_of_pos (show (0 : ℤ) < 4 by decide)], add_comm, ← le_sub_iff_add_le, abs_le]
  constructor
  · linarith only [down, ab, bb, up]
  · linarith only [down, ab, bb, up]

private theorem cross (n : ℕ) (h : Ready a b) (cop : IsCoprime a b) (large : 1 < b)
    (low : b < a) (high : a < 2*b) (fuel : (a+2*b)^2 ≤ (n : ℤ)*defect a b) :
    Reach 4 (point 5 3) (point a b) := by
  induction n generalizing a b with
  | zero =>
    have pos := sq_pos_of_pos (show 0 < a+2*b by omega)
    simp only [Nat.cast_zero, zero_mul] at fuel
    exact (pos.not_ge fuel).elim
  | succ n ih =>
    let c := 4*b-a
    have hc : b < c := by unfold c; omega
    have edge : c+1*a = 4*b := by unfold c; ring
    have left := h.left
    have ready : Ready c a := ⟨by omega, h.top, by unfold c; omega, left⟩
    have prime := reverseCop left cop edge
    have last := gap (by decide) h.top h.bottom (by decide) (by decide) edge
    refine join ?_ last
    have ne : c ≠ a := by unfold c; omega
    rcases lt_or_gt_of_ne ne with small | tall
    · exact interior ready prime (by omega) small
    by_cases top : 2*a ≤ c
    · have odd := ready.left
      exact beyond ready prime (by omega) (by omega) (by unfold c; omega)
    have law : defect c a = 4*defect a b := by
      unfold defect c
      rw [show (4*b-a)*(4*b-a)+(4*b-a)*a-4*a*a = -4*(a*a+a*b-4*b*b) by ring,
        abs_mul, abs_neg, abs_of_pos (show (0 : ℤ) < 4 by decide)]
    have bound : (c+2*a)^2 ≤ (n : ℤ)*defect c a := by
      rw [law]
      rw [Nat.cast_succ] at fuel
      unfold c
      linarith only [fuel, growing low high h.bottom]
    exact ih ready prime (by omega) tall (by omega) bound

/-- At numerator four, 5/3 reaches every positive odd-over-odd fraction
whose reduced numerator and denominator both exceed one. -/
theorem fromFiveThirds {a b : ℤ} (h : Ready a b) (cop : IsCoprime a b)
    (numerator : 1 < a) (denominator : 1 < b) : Reach 4 (point 5 3) (point a b) := by
  by_cases huge : 3*b < a
  · have left := h.left
    have ready : Ready (a-2*b) b := ⟨by omega, h.bottom, by omega, h.right⟩
    have prime := IsCoprime.of_add_mul_right_left
      (show IsCoprime (a-2*b+2*b) b by rwa [sub_add_cancel])
    have path := fromFiveThirds ready prime (by omega) denominator
    have eq := offset (a-2*b) h.bottom
    rw [sub_add_cancel] at eq
    rw [eq]
    exact path.shift
  have skip (k : ℤ) : a ≠ k*b := by
    intro equal
    have one := Int.isUnit_iff.mp (cop.symm.isUnit_of_dvd ⟨k, equal.trans (mul_comm k b)⟩)
    omega
  have one := skip 1
  have two := skip 2
  have three := skip 3
  by_cases large : 2*b < a
  · exact beyond h cop denominator large (by omega)
  by_cases small : a < b
  · exact interior h cop numerator small
  have nz : a*a+a*b-4*b*b ≠ 0 := by
    intro zero
    have dv : b ∣ a*a := ⟨4*b-a, by linarith only [zero]⟩
    have unit := Int.isUnit_iff.mp (cop.symm.isUnit_of_dvd (cop.symm.dvd_of_dvd_mul_left dv))
    omega
  have lower : 1 ≤ defect a b := by
    have pos := abs_pos.mpr nz
    unfold defect
    omega
  let n := ((a+2*b)^2).toNat
  have fuel : (a+2*b)^2 ≤ (n : ℤ)*defect a b := by
    unfold n
    rw [Int.toNat_of_nonneg (sq_nonneg _)]
    exact le_mul_of_one_le_right (sq_nonneg _) lower
  exact cross n h cop denominator (by omega) (by omega) fuel
termination_by a.toNat
decreasing_by omega

private def Avoids (x : ℚ) : Prop :=
  0 < x ∧ ∀ n : ℤ, 0 < n → n%2 = 1 → x ≠ n ∧ (n : ℚ)*x ≠ 1

private theorem avoids {x : ℚ} (path : Reach 4 (point 5 3) x) : Avoids x := by
  induction path with
  | start =>
    refine ⟨by norm_num [point], ?_⟩
    intro n hn _
    have pos : (1 : ℚ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have ne : point 5 3 ≠ (n : ℚ) := by
      intro eq
      have bound : (n : ℚ) < 2 := eq ▸ (show point 5 3 < 2 by norm_num [point])
      have lt : n < 2 := by exact_mod_cast bound
      rw [show n = 1 by omega] at eq
      norm_num [point] at eq
    exact ⟨ne, by norm_num [point]; linarith only [pos]⟩
  | @shift y _ ih =>
    obtain ⟨hp, miss⟩ := ih
    refine ⟨by linarith, ?_⟩
    intro n hn ho
    have one : (1 : ℚ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have big : 1 < (n : ℚ)*(y+2) :=
      lt_of_lt_of_le (by linarith : 1 < y+2) (le_mul_of_one_le_left (by linarith) one)
    refine ⟨?_, big.ne'⟩
    intro eq
    have bound : (2 : ℚ) < n := by linarith only [eq, hp]
    have lt : 2 < n := by exact_mod_cast bound
    refine (miss (n-2) (by omega) (by omega)).1 ?_
    push_cast
    linarith only [eq]
  | @turn y _ ih =>
    obtain ⟨hp, miss⟩ := ih
    have den : 0 < y+1 := by linarith
    have val : (4 : ℚ)/(y+1) < 4 := (div_lt_iff₀ den).mpr (by linarith)
    change Avoids (4/(y+1))
    refine ⟨div_pos (by decide) den, ?_⟩
    intro n hn ho
    constructor
    · intro eq
      have bound : (n : ℚ) < 4 := eq ▸ val
      have lt : n < 4 := by exact_mod_cast bound
      have rel := (div_eq_iff den.ne').mp eq
      rcases (show n = 1 ∨ n = 3 by omega) with rfl | rfl
      · exact (miss 3 (by decide) (by decide)).1 (by norm_num at rel ⊢; linarith only [rel])
      · exact (miss 3 (by decide) (by decide)).2 (by norm_num at rel ⊢; linarith only [rel])
    · intro eq
      rw [← mul_div_assoc, div_eq_iff den.ne'] at eq
      refine (miss (4*n-1) (by omega) (by omega)).1 ?_
      push_cast
      linarith only [eq]

/-- Exact membership in the odd-over-odd part of the orbit of 5/3. -/
theorem orbit (h : Ready a b) (cop : IsCoprime a b) :
    Reach 4 (point 5 3) (point a b) ↔ 1 < a ∧ 1 < b := by
  refine ⟨fun path ↦ ?_, fun H ↦ fromFiveThirds h cop H.1 H.2⟩
  have ha := h.top
  have hb := h.bottom
  have miss := (avoids path).2
  constructor
  · by_contra! small
    refine (miss b hb h.right).2 ?_
    rw [show a = 1 by omega]
    unfold point
    field_simp
    norm_num
  · by_contra! small
    refine (miss a ha h.left).1 ?_
    rw [show b = 1 by omega]
    simp [point]

end MatrixMortality.DyadicEscape.Four
