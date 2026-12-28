import MatrixMortality.ParityShears
import Mathlib.Tactic.Linarith

/-!
# The translation by two and the reversing reciprocal of even numerator

On positive odd-over-odd fractions two residue covers suffice in the
forward direction. One turn with gap N−1 preserves the price while
removing one digit from the difference. In the reverse direction an
extra turn reflects a large odd remainder into a small one.
-/

namespace MatrixMortality.DyadicEscape

/-- Forward words on the positive ray. -/
inductive Reach (N : ℤ) (x : ℚ) : ℚ → Prop where
  | start : Reach N x x
  | shift {y} : Reach N x y → Reach N x (y+2)
  | turn {y} : Reach N x y → Reach N x (N/(y+1))

/-- Odd representatives need not be reduced. -/
structure Ready (a b : ℤ) : Prop where
  top : 0 < a
  bottom : 0 < b
  left : a % 2 = 1
  right : b % 2 = 1

/-- Read a column as a rational. -/
def point (a b : ℤ) : ℚ := (a : ℚ) / b

/-- Descent outside the first congruence class of one, with narrow exceptions. -/
def Outer (N m : ℤ) : Prop :=
  ∀ a b, Ready a b → ¬ N*2 ∣ a-b →
    (∃ c d, Ready c d ∧ Reach N (point a b) (point c d) ∧ c+N*d < a+N*b) ∨
    ∃ i : ℤ, 1 ≤ i ∧ i < 3*N ∧ i % 2 = 1 ∧ N*m ∣ a+i*b

/-- The second finite test works on one annulus, regardless of real direction. -/
def Annulus (N m : ℤ) : Prop :=
  ∀ a b, Ready a b → m ∣ a-b → ¬ N*m ∣ a-b →
    ∃ c d, Ready c d ∧ Reach N (point a b) (point c d) ∧ 4*(c+N*d) < N*max a b

variable {x y z : ℚ} {a b c j N m : ℤ}

/-- Concatenate two forward paths. -/
theorem join (p : Reach N x y) (q : Reach N y z) : Reach N x z := by
  induction q with
  | start => exact p
  | shift _ path => exact path.shift
  | turn _ path => exact path.turn

private theorem shifts (N : ℤ) (x : ℚ) (n : ℕ) : Reach N x (x+2*n) := by
  induction n with
  | zero => simpa using (Reach.start : Reach N x x)
  | succ n ih =>
    have eq : x+2*↑(n+1) = x+2*n+2 := by push_cast; ring
    rw [eq]
    exact ih.shift

/-- Shift by j−1 and turn, in column coordinates. -/
theorem gap (size : 2 ≤ N) (hb : 0 < b) (hc : 0 < c) (hj : 0 < j) (ho : j % 2 = 1)
    (h : a+j*b = N*c) : Reach N (point a b) (point b c) := by
  let n := (j/2).toNat
  have hj' : j = 2*(n : ℤ)+1 := by unfold n; omega
  have eq : point b c = N / (point a b + 2*n + 1) := by
    have den : point a b + 2*n + 1 = N*(c : ℚ)/b := by
      have cast : (a : ℚ)+(2*n+1)*b = N*c := by
        rw [hj'] at h
        exact_mod_cast h
      unfold point
      field_simp
      linarith
    have nz : 0 < N := by omega
    rw [den]
    unfold point
    field_simp
  rw [eq]
  exact (shifts N _ n).turn

private theorem diagonal (ha : 0 < a) : point a a = 1 :=
  div_self (by exact_mod_cast ha.ne')

/-- A hold removes one factor of N without increasing either the price
or the larger entry. Stop on the first layer where the next hold
would lose the required congruence. -/
theorem peel {a b : ℤ} (size : 2 ≤ N) (parity : 2 ∣ N) (even : 2 ∣ m)
    (h : Ready a b) (off : a ≠ b) (ball : m ∣ a-b) :
    ∃ u v, Ready u v ∧ Reach N (point a b) (point u v) ∧
      m ∣ u-v ∧ ¬ N*m ∣ u-v ∧ u+N*v = a+N*b ∧ max u v ≤ max a b := by
  by_cases deep : N*m ∣ a-b
  · obtain ⟨k, eq⟩ := deep
    let c := b+m*k
    have diff : b-c = -(m*k) := by unfold c; ring
    have split : a-b = N*(m*k) := by rw [eq, mul_assoc]
    have balanced : a+(N-1)*b = N*c := by unfold c; linarith only [split]
    have hb := h.bottom
    have ha := h.top
    have rb := h.right
    have par := dvd_mul_of_dvd_left even k
    have hj : 0 < N-1 := by omega
    have hc : 0 < c := pos_of_mul_pos_right
      (show 0 < N*c by rw [← balanced]; exact add_pos ha (mul_pos hj hb)) (by omega)
    have next : Ready b c := ⟨hb, hc, rb, by omega⟩
    have path := gap size hb hc hj (by omega) balanced
    have keep : m ∣ b-c := diff ▸ dvd_neg.mpr (dvd_mul_right m k)
    have nz : m*k ≠ 0 := by
      intro zero
      rw [zero, mul_zero] at split
      exact off (sub_eq_zero.mp split)
    have shrink : (b-c).natAbs < (a-b).natAbs := by
      rw [diff, Int.natAbs_neg, split, Int.natAbs_mul N (m*k)]
      exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr nz) (show 1 < N.natAbs by omega)
    have cap : c ≤ max a b := by
      refine (mul_le_mul_iff_right₀ (show 0 < N by omega)).mp ?_
      rw [← balanced]
      have le := mul_le_mul_of_nonneg_left (le_max_right a b) hj.le
      linarith only [le, le_max_left a b]
    obtain ⟨u,v,ready,tail,layer,stop,price,bound⟩ :=
      peel size parity even next (by omega) keep
    exact ⟨u,v,ready,join path tail,layer,stop,by linarith only [balanced, price],
      bound.trans (max_le (le_max_right _ _) cap)⟩
  · exact ⟨a,b,h,.start,ball,deep,rfl,le_rfl⟩
termination_by (a-b).natAbs
decreasing_by exact shrink

private theorem escape (size : 2 ≤ N) (parity : 2 ∣ N) (even : 2 ∣ m)
    (inner : Annulus N m) (h : Ready a b) {i : ℤ}
    (hi : 1 ≤ i) (bound : i < 3*N) (odd : i % 2 = 1) (near : N*m ∣ a+i*b) :
    ∃ c d, Ready c d ∧ Reach N (point a b) (point c d) ∧ c+N*d < a+N*b := by
  obtain ⟨k, eq⟩ := near
  let t := m*k
  have ha := h.top
  have hb := h.bottom
  have rb := h.right
  have par := dvd_mul_of_dvd_left even k
  have split : a+i*b = N*t := by rw [eq, mul_assoc]
  have pos : 0 < t := pos_of_mul_pos_right
    (show 0 < N*t by rw [← split]; exact add_pos ha (mul_pos (by omega) hb)) (by omega)
  have ready : Ready b (b+t) := ⟨hb, by omega, rb, by omega⟩
  have path := gap size hb ready.bottom (j := N+i) (by omega) (by omega)
    (show a+(N+i)*b = N*(b+t) by linarith only [split])
  have keep : m ∣ b-(b+t) := by
    rw [sub_add_cancel_left]
    exact dvd_neg.mpr (dvd_mul_right m k)
  obtain ⟨u,v,atExit,holds,layer,stop,_,cap⟩ :=
    peel size parity even ready (by omega) keep
  obtain ⟨c,d,done,cut,price⟩ := inner u v atExit layer stop
  rw [max_eq_right (show b ≤ b+t by omega)] at cap
  have up := mul_le_mul_of_nonneg_right bound.le hb.le
  have box := mul_le_mul_of_nonneg_left cap (show 0 ≤ N by omega)
  exact ⟨c,d,done,join path (join holds cut),by linarith only [ha, price, box, split, up]⟩

/-- The two finite tests handle every positive odd-over-odd input. -/
theorem toOne {a b : ℤ} (size : 2 ≤ N) (parity : 2 ∣ N) (even : 2 ∣ m)
    (outer : Outer N m) (inner : Annulus N m) (h : Ready a b) :
    Reach N (point a b) 1 := by
  by_cases eq : a = b
  · rw [eq, diagonal h.bottom]
    exact .start
  have left := h.left
  have right := h.right
  obtain ⟨u,v,next,path,_,stop,price,_⟩ :=
    peel size parity (m := 2) (by decide) h eq (by omega)
  have cheaper : ∃ c d, Ready c d ∧ Reach N (point u v) (point c d) ∧ c+N*d < u+N*v := by
    rcases outer u v next stop with cut | ⟨i,hi,bound,odd,near⟩
    · exact cut
    · exact escape size parity even inner next hi bound odd near
  obtain ⟨c,d,last,cut,drop⟩ := cheaper
  exact join path (join cut (toOne size parity even outer inner last))
termination_by (a+N*b).toNat
decreasing_by
  have pos : 0 < a+N*b := add_pos h.top (mul_pos (by omega) h.bottom)
  omega

/-- Odd division gives a gap at least N−1 and a remainder between zero and 2a. -/
theorem remainder (size : 2 ≤ N) (parity : 2 ∣ N) (h : Ready a b) (small : a ≤ b) :
    ∃ j c : ℤ, N-1 ≤ j ∧ j % 2 = 1 ∧ 0 < c ∧ c < 2*a ∧ c % 2 = 1 ∧ c+j*a = N*b := by
  let j := 1+2*((N*b-a)/(2*a))
  let c := (N*b-a) % (2*a)
  have ha := h.top
  have pos : 0 < 2*a := by omega
  have ge : 0 ≤ c := Int.emod_nonneg _ pos.ne'
  have lt : c < 2*a := Int.emod_lt_of_pos _ pos
  have odd : j % 2 = 1 := by unfold j; omega
  have prod := Int.odd_iff.mp ((Int.odd_iff.mpr odd).mul (Int.odd_iff.mpr h.left))
  have even := dvd_mul_of_dvd_left parity b
  have eq : c+j*a = N*b := by
    unfold c j
    linarith [Int.emod_add_mul_ediv (N*b-a) (2*a)]
  have large : N-2 < j := by
    refine (mul_lt_mul_iff_left₀ ha).mp ?_
    linarith only [lt, eq, mul_le_mul_of_nonneg_left small (show 0 ≤ N by omega)]
  exact ⟨j,c,by omega,odd,by omega,lt,by omega,eq⟩

/-- On the unit interval the reflected remainder works at every even N. -/
theorem below {a b : ℤ} (size : 2 ≤ N) (parity : 2 ∣ N)
    (h : Ready a b) (small : a ≤ b) : Reach N 1 (point a b) := by
  obtain ⟨j,c,hj,odd,hc,lt,par,eq⟩ := remainder size parity h small
  have ha := h.top
  have left := h.left
  rcases lt_trichotomy c a with low | tie | high
  · have ready : Ready c a := ⟨hc, ha, par, left⟩
    exact join (below size parity ready low.le) (gap size ha h.bottom (by omega) odd eq)
  · have path := gap size ha h.bottom (by omega) odd eq
    rw [tie, diagonal ha] at path
    exact path
  · let w := c+(N-2)*a
    have more : c ≤ w := le_add_of_nonneg_right (mul_nonneg (by omega) ha.le)
    have even := dvd_mul_of_dvd_left (show 2 ∣ N-2 by omega) a
    have wide : w % 2 = 1 := by unfold w; omega
    have ready : Ready (2*a-c) w := ⟨by omega, by omega, by omega, wide⟩
    have first := gap size (a := 2*a-c) (c := a) (j := 1) ready.bottom ha
      (by decide) (by decide) (by unfold w; ring)
    have last := gap size (a := w) (j := j-(N-2)) ha h.bottom
      (by omega) (by omega) (by unfold w; linarith only [eq])
    exact join (below size parity ready (by omega)) (join first last)
termination_by a.toNat
decreasing_by all_goals omega

private theorem middle (size : 2 ≤ N) (parity : 2 ∣ N) (h : Ready a b)
    (bound : N*a ≤ 2*(N*b-a)) : Reach N 1 (point a b) := by
  by_cases small : a ≤ b
  · exact below size parity h small
  have ha := h.top
  have left := h.left
  have pos : 0 < N := by omega
  have larger := mul_lt_mul_of_pos_left (lt_of_not_ge small) pos
  have even := dvd_mul_of_dvd_left parity a
  have other := dvd_mul_of_dvd_left parity b
  have ready : Ready (N*a-(N*b-a)) (N*b-a) :=
    ⟨by omega, by have := mul_pos pos ha; omega, by omega, by omega⟩
  have first := gap size (a := N*a-(N*b-a)) (c := a) (j := 1) ready.bottom ha
    (by decide) (by decide) (by omega)
  have last := gap size (a := N*b-a) (j := 1) ha h.bottom (by decide) (by decide) (by omega)
  exact join (below size parity ready (by omega)) (join first last)

private theorem eight (h : Ready a b) (lim : a ≤ 2*b) : Reach 8 1 (point a b) := by
  have ha := h.top
  have hb := h.bottom
  have left := h.left
  by_cases bound : 5*a ≤ 8*b
  · exact middle (by decide) (by decide) h (by omega)
  by_cases close : 16*b ≤ 9*a
  · have ready : Ready (8*b-3*a) a := ⟨by omega, ha, by omega, left⟩
    have path := gap (N := 8) (by decide) (a := 8*b-3*a) (j := 3) ha hb
      (by decide) (by decide) (by omega)
    exact join (middle (by decide) (by decide) ready (by omega)) path
  have ready : Ready (9*a-8*b) (8*b-a) := ⟨by omega, by omega, by omega, by omega⟩
  have first := gap (N := 8) (by decide) (a := 9*a-8*b) (c := a) (j := 1) ready.bottom ha
    (by decide) (by decide) (by omega)
  have last := gap (N := 8) (by decide) (a := 8*b-a) (j := 1) ha hb
    (by decide) (by decide) (by omega)
  exact join (middle (by decide) (by decide) ready (by omega)) (join first last)

private theorem wideGap (big : 16 ≤ N) (parity : 2 ∣ N) (h : Ready a b)
    (lim : a ≤ 2*b) : Reach N 1 (point a b) := by
  have ha := h.top
  have pos : 0 < N := by omega
  let d := 2*N*b-N*a+2*a
  let j := 2*(d/(4*a))+1
  let c := N*b-j*a
  have hd : 0 ≤ d := by
    unfold d
    linarith only [mul_le_mul_of_nonneg_left lim pos.le, ha]
  have hj : 0 < j := by
    have := Int.ediv_nonneg hd (show 0 ≤ 4*a by omega)
    unfold j
    omega
  have odd : j % 2 = 1 := by unfold j; omega
  have eq : c+j*a = N*b := sub_add_cancel _ _
  have cut : 2*c = N*a-4*a+d%(4*a) := by
    have balance := Int.emod_add_mul_ediv d (4*a)
    unfold c j
    unfold d at balance ⊢
    linarith only [balance]
  have band : 3*(N*a) ≤ 8*c ∧ 2*c ≤ N*a := by
    have lo := Int.emod_nonneg d (show 4*a ≠ 0 by omega)
    have up := Int.emod_lt_of_pos d (show 0 < 4*a by omega)
    have span := mul_le_mul_of_nonneg_right big ha.le
    omega
  have bigger := mul_le_mul_of_nonneg_right big ha.le
  have hc : 0 < c := by omega
  have par : c % 2 = 1 := by
    have := dvd_mul_of_dvd_left parity b
    have := Int.odd_iff.mp ((Int.odd_iff.mpr odd).mul (Int.odd_iff.mpr h.left))
    omega
  have even := dvd_mul_of_dvd_left parity a
  have ready : Ready (N*a-c) c := ⟨by omega, hc, by omega, par⟩
  have bound : N*(N*a-c) ≤ 2*(N*c-(N*a-c)) := by
    have lower := mul_le_mul_of_nonneg_left band.1 pos.le
    have long := mul_le_mul_of_nonneg_right big hc.le
    linarith only [lower, long, band.1, hc]
  have first := gap (N := N) (by omega) (a := N*a-c) (c := a) (j := 1) hc ha
    (by decide) (by decide) (by omega)
  have last := gap (by omega) ha h.bottom hj odd eq
  exact join (middle (by omega) parity ready bound) (join first last)

/-- At eight or any even N from sixteen on, the point one reaches every
positive odd-over-odd fraction. No finite certificate is needed. -/
theorem fromOne {a b : ℤ} (size : N = 8 ∨ 16 ≤ N) (parity : 2 ∣ N)
    (h : Ready a b) : Reach N 1 (point a b) := by
  have hb := h.bottom
  have left := h.left
  by_cases large : 2*b < a
  · have ready : Ready (a-2*b) b := ⟨by omega, hb, by omega, h.right⟩
    have eq : point a b = point (a-2*b) b + 2 := by
      unfold point
      push_cast
      field_simp
      ring
    rw [eq]
    exact (fromOne size parity ready).shift
  rcases size with rfl | big
  · exact eight h (by omega)
  · exact wideGap big parity h (by omega)
termination_by a.toNat
decreasing_by omega

end MatrixMortality.DyadicEscape
