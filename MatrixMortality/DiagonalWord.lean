import MatrixMortality.PositiveBasis
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Group.End

/-!
# Reading a word on diagonals

The cells on diagonal m are the swaps of XY for YX after i copies
of X and j copies of Y with i = j+g and m = j+ag. A height on each
diagonal selects an initial segment of these cells. Two inequalities
one place apart suffice for all the selected cells to fit one word.
-/

namespace MatrixMortality.DiagonalWord

open Finset PositiveBasis

local notation "Map" => Equiv.Perm ℚ

/-- A word has J copies of Y and J+G copies of X. The address
occupies M = J+aG positions. The last a positions pay for the end. -/
structure Profile (a J G : ℕ) (p : ℕ → ℕ) : Prop where
  pos : 0 < a
  start : ∀ i < a, i < J+a*G → p i ≤ 1
  left : ∀ i, i+a < J+a*G → p (i+a) ≤ p i+1
  right : ∀ i, i+a < J+a*G → p (i+a) ≤ p (i+1)+1
  stop : ∀ i < J+a*G, J+a*G ≤ i+a → G ≤ p i

variable {a J G : ℕ} {p : ℕ → ℕ} {R N : ℚ} {X Y : Map}

private theorem Profile.room (h : Profile a J G p) {g i : ℕ}
    (hi : i < J+a*G) (hg : g < p i) : a*g ≤ i := by
  induction g generalizing i with
  | zero => simp
  | succ g ih =>
    have wide : a ≤ i := le_of_not_gt fun small => by
      have := h.start i small hi
      omega
    have fit : i-a+a = i := Nat.sub_add_cancel wide
    have law := h.left (i-a) (by omega)
    rw [fit] at law
    rw [Nat.mul_succ]
    have := ih (i := i-a) (by omega) (by omega)
    omega

private def base (a J i : ℕ) := (i+a-J)/a

private theorem base_le (ha : 0 < a) (j i g : ℕ) :
    base a j i ≤ g ↔ i < j+a*g := by
  rw [base, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul ha, Nat.succ_mul, mul_comm g a]
  omega

private theorem Profile.floor (h : Profile a J G p) (i : ℕ) (hi : i < J+a*G) :
    base a J i ≤ p i := by
  induction i using Nat.strong_decreasing_induction with
  | base => exact ⟨J+a*G, fun i lt hi => False.elim ((not_lt_of_ge lt.le) hi)⟩
  | step i ih =>
    rw [base_le h.pos]
    by_cases inside : i+a < J+a*G
    · have next := (base_le h.pos J (i+a) (p (i+a))).mp
        (ih (i+a) (Nat.lt_add_of_pos_right h.pos) inside)
      have bound := Nat.mul_le_mul_left a (h.left i inside)
      rw [Nat.mul_succ] at bound
      omega
    have bound := Nat.mul_le_mul_left a (h.stop i hi (by omega))
    omega

private def cell (a M : ℕ) (p : ℕ → ℕ) (j g : ℕ) :=
  j+a*g < M ∧ g < p (j+a*g)

private theorem Profile.rows (h : Profile a J G p) :
    ∃ t : ℕ → ℕ, t J = G ∧ (∀ j < J, t j ≤ t (j+1)+1) ∧
      ∀ j g, g < t j ↔ cell a (J+a*G) p j g := by
  classical
  let M := J+a*G
  have out (j : ℕ) : ∃ g, ¬cell a M p j g := by
    have bound := Nat.mul_le_mul_right M h.pos
    refine ⟨M, fun c => ?_⟩
    have inside : j+a*M < M := c.1
    omega
  let t (j : ℕ) := Nat.find (out j)
  have row (j g : ℕ) : g < t j ↔ cell a M p j g := by
    refine ⟨fun lt => of_not_not (Nat.find_min (out j) lt), ?_⟩
    induction g with
    | zero => exact fun c => Nat.pos_of_ne_zero fun eq =>
        Nat.find_spec (out j) (show cell a M p j (t j) from eq.symm ▸ c)
    | succ g ih =>
      intro c
      have inside : j+a*g+a < M := by simpa [Nat.mul_succ, add_assoc] using c.1
      have high : g+1 < p (j+a*g+a) := by simpa [Nat.mul_succ, add_assoc] using c.2
      have step := h.left (j+a*g) inside
      have old := ih ⟨by omega, by omega⟩
      exact lt_of_le_of_ne old fun eq =>
        Nat.find_spec (out j) (show cell a M p j (t j) from eq ▸ c)
  refine ⟨t, ?_, ?_, row⟩
  · refine le_antisymm (le_of_not_gt fun bad => ?_) (le_of_not_gt fun bad => ?_)
    · have : J+a*G < M := ((row J G).mp bad).1
      exact lt_irrefl M this
    have small : J+a*t J < M := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left bad h.pos) J
    have height := h.floor _ small
    have low := (base_le h.pos J (J+a*t J) (t J)).not.mpr (lt_irrefl _)
    exact lt_irrefl (t J) ((row J (t J)).mpr ⟨small,by omega⟩)
  intro j _
  refine le_of_not_gt fun bad => ?_
  let g := t (j+1)
  have c := (row j (g+1)).mp bad
  have inside : j+a*g+a < M := by simpa [Nat.mul_succ, add_assoc] using c.1
  have high : g+1 < p (j+a*g+a) := by simpa [Nat.mul_succ, add_assoc] using c.2
  have side := h.right (j+a*g) inside
  have eq : j+1+a*g = j+a*g+1 := by omega
  have pos := h.pos
  have : cell a M p (j+1) g := ⟨by omega, by rw [eq]; omega⟩
  exact Nat.find_spec (out (j+1)) this

private theorem Profile.diagonals (h : Profile a J G p) (R N : ℚ)
    {t : ℕ → ℕ} (row : ∀ j g, g < t j ↔ cell a (J+a*G) p j g) :
    (∑ j ∈ range J, R^j * ∑ g ∈ range (t j), (R^a*N)^g) =
      ∑ i ∈ range (J+a*G), R^i * ∑ g ∈ Ico (base a J i) (p i), N^g := by
  simp only [Finset.mul_sum]
  rw [sum_sigma', sum_sigma']
  refine sum_bij (fun x _ => ⟨x.1+a*x.2,x.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨j,g⟩ hj
    obtain ⟨lt, inside, high⟩ : j < J ∧ cell a (J+a*G) p j g := by
      simpa only [mem_sigma, mem_range, row] using hj
    exact mem_sigma.mpr ⟨mem_range.mpr inside, mem_Ico.mpr
      ⟨(base_le h.pos _ _ _).mpr (Nat.add_lt_add_right lt _), high⟩⟩
  · rintro ⟨j,g⟩ _ ⟨k,f⟩ _ eq
    have e : g = f := congrArg (fun x : (_ : ℕ) × ℕ => x.2) eq
    have d : j+a*g = k+a*f := congrArg Sigma.fst eq
    subst f
    exact congrArg (fun i => Sigma.mk (β := fun _ : ℕ => ℕ) i g) (Nat.add_right_cancel d)
  · rintro ⟨i,g⟩ hi
    obtain ⟨inside, lt, high⟩ : i < J+a*G ∧ i < J+a*g ∧ g < p i := by
      simpa only [mem_sigma, mem_range, mem_Ico, base_le h.pos] using hi
    have eq := Nat.sub_add_cancel (h.room inside high)
    refine ⟨⟨i-a*g,g⟩, mem_sigma.mpr ⟨mem_range.mpr ?_,mem_range.mpr ((row _ _).mpr ?_)⟩, ?_⟩
    · show i-a*g < J
      omega
    · exact ⟨eq.symm ▸ inside, by rw [eq]; exact high⟩
    · dsimp
      rw [eq]
  · rintro ⟨j,g⟩ _
    dsimp
    rw [pow_add, pow_mul, mul_pow, mul_assoc]

private theorem Profile.offset (h : Profile a J G p) (R N : ℚ)
    {t : ℕ → ℕ} (row : ∀ j g, g < t j ↔ cell a (J+a*G) p j g) :
    (∑ i ∈ range (J+a*G), R^i * N^(p i)) =
      (∑ i ∈ range (J+a*G), R^i * N^(base a J i)) +
      ∑ j ∈ range J, R^j * ((N-1) * ∑ g ∈ range (t j), (R^a*N)^g) := by
  have reorder : (∑ j ∈ range J, R^j * ((N-1) * ∑ g ∈ range (t j), (R^a*N)^g)) =
      (N-1) * ∑ j ∈ range J, R^j * ∑ g ∈ range (t j), (R^a*N)^g := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [reorder, h.diagonals R N row, Finset.mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_Ico_eq_sub _ (h.floor i (mem_range.mp hi)), mul_left_comm (N-1) (R^i), mul_comm (N-1),
    sub_mul, geom_sum_mul, geom_sum_mul]
  ring

/-- The slopes in the chart where the two orders add 1 and N. -/
structure Letters (X Y : Map) (a : ℕ) (R N : ℚ) : Prop where
  rise : ∀ z, X z = R^a*N*z + N*∑ i ∈ range a, R^i
  low : ∀ z, Y (X z) = R*z + 1
  high : ∀ z, X (Y z) = R*z + N

private theorem Letters.lift (f : Letters X Y a R N) (z d : ℚ) (t : ℕ) :
    (X^t : Map) (z+d) = (X^t : Map) z + (R^a*N)^t*d := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ' X, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, f.rise, f.rise,
      ih, pow_succ]
    ring

private theorem Letters.slide (f : Letters X Y a R N) (z : ℚ) {t k l : ℕ}
    (reach : t+k = l+1) :
    (X^t : Map) (Y ((X^k : Map) z)) =
      R*(X^l : Map) z + (1+(N-1)*∑ g ∈ range t, (R^a*N)^g) := by
  induction t generalizing k with
  | zero =>
    have step : k = l+1 := by omega
    rw [step, pow_succ' X, Equiv.Perm.mul_apply]
    simp [f.low]
  | succ t ih =>
    have swap : X (Y ((X^k : Map) z)) = Y ((X^(k+1) : Map) z)+(N-1) := by
      rw [f.high, pow_succ' X, Equiv.Perm.mul_apply, f.low]
      ring
    rw [pow_succ X, Equiv.Perm.mul_apply, swap, f.lift, ih (k := k+1) (by omega), sum_range_succ]
    ring

private theorem Letters.spellRows (f : Letters X Y a R N) (t : ℕ → ℕ)
    (stop : t J = G) (side : ∀ j < J, t j ≤ t (j+1)+1) :
    ∃ k W, t 0+k = J+G ∧ Spell X Y k J W ∧
      ∀ z, (X^(t 0) : Map) (W z) = R^J * (X^G : Map) z +
        ∑ j ∈ range J, R^j * (1+(N-1)*∑ g ∈ range (t j), (R^a*N)^g) := by
  induction J generalizing t with
  | zero => exact ⟨0, 1, by omega, .empty, fun z => by simp [stop]⟩
  | succ J ih =>
    let u (j : ℕ) := t (j+1)
    obtain ⟨k,W,eq,hw,act⟩ := ih u stop fun j hj => side (j+1) (by omega)
    let l := t 1+1-t 0
    have reach : t 0+l = t 1+1 := Nat.add_sub_of_le (side 0 (by omega))
    have xs : Spell X Y l 0 (X^l) := by
      simpa using (Spell.left (x := X) (y := Y)).pow l
    have full := Spell.right.mul (xs.mul hw)
    refine ⟨l+k, Y*(X^l*W), ?_, by simpa [add_comm] using full, fun z => ?_⟩
    · change t 1+k = J+G at eq
      omega
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, f.slide (W z) reach, sum_range_succ']
    have run := act z
    dsimp only [u] at run
    rw [run, mul_add R, Finset.mul_sum, pow_succ' R]
    simp only [pow_zero, one_mul, pow_succ' R, mul_assoc]
    ring

private theorem Letters.tail (f : Letters X Y a R N) (ha : 0 < a) (z : ℚ) (g : ℕ) :
    (X^g : Map) z = (R^a*N)^g*z + ∑ i ∈ range (a*g), R^i * N^(i/a+1) := by
  induction g generalizing z with
  | zero => simp
  | succ g ih =>
    have last : (∑ i ∈ range a, R^(a*g+i)*N^((a*g+i)/a+1)) =
        R^(a*g)*N^(g+1)*∑ i ∈ range a, R^i := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [Nat.mul_add_div ha, Nat.div_eq_of_lt (mem_range.mp hi), pow_add R]
      ring
    rw [pow_succ X, Equiv.Perm.mul_apply, ih (X z), f.rise, Nat.mul_succ, sum_range_add, last,
      pow_mul]
    ring

private theorem Letters.baseline (f : Letters X Y a R N) (ha : 0 < a) (z : ℚ) (j g : ℕ) :
    R^j*(X^g : Map) z + (∑ i ∈ range j, R^i) =
      R^(j+a*g)*N^g*z + ∑ i ∈ range (j+a*g), R^i * N^(base a j i) := by
  have early : (∑ i ∈ range j, R^i * N^(base a j i)) = ∑ i ∈ range j, R^i := by
    refine sum_congr rfl fun i hi => ?_
    have eq := (base_le ha j i 0).mpr (by simpa using mem_range.mp hi)
    rw [Nat.eq_zero_of_le_zero eq, pow_zero, mul_one]
  have late (i : ℕ) : base a j (j+i) = i/a+1 := by
    rw [base, add_assoc, Nat.add_sub_cancel_left, Nat.add_div_right _ ha]
  rw [sum_range_add, early, f.tail ha, mul_add, Finset.mul_sum]
  simp only [late, pow_add, pow_mul, mul_pow, ← mul_assoc]
  ring

/-- A drop of at most one between successive heights lets the rows fit
one word. Each cell contributes the change of a single adjacent swap. -/
theorem strip (f : Letters X Y a R N) (t : ℕ → ℕ) (stop : t J = G)
    (side : ∀ j < J, t j ≤ t (j+1)+1) :
    ∃ W : Map, Spell X Y (J+G) J W ∧ ∀ z, W z = R^J * (X^G : Map) z +
      ∑ j ∈ range J, R^j * (1+(N-1)*∑ g ∈ range (t j), (R^a*N)^g) := by
  obtain ⟨k,W,eq,hw,act⟩ := f.spellRows t stop side
  have front : Spell X Y (t 0) 0 (X^(t 0)) := by
    simpa using (Spell.left (x := X) (y := Y)).pow (t 0)
  exact ⟨X^(t 0)*W, by simpa [eq] using front.mul hw, act⟩

/-- Each feasible diagonal profile is realized, with exact counts. -/
theorem spell (f : Letters X Y a R N) (h : Profile a J G p) :
    ∃ W : Map, Spell X Y (J+G) J W ∧
      ∀ z, W z = R^(J+a*G)*N^G*z + ∑ i ∈ range (J+a*G), R^i*N^(p i) := by
  obtain ⟨t,stop,side,row⟩ := h.rows
  obtain ⟨W,hw,act⟩ := strip f t stop side
  refine ⟨W,hw,fun z => ?_⟩
  rw [act, h.offset R N row, ← add_assoc, ← f.baseline h.pos]
  simp only [mul_add, mul_one, sum_add_distrib, add_assoc]

end MatrixMortality.DiagonalWord
