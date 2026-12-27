import MatrixMortality.ParityShears

/-!
# Tripling and the shifted reciprocal

Two finite covers suffice for transitivity on the positive rationals.
The forward induction uses a neutral loop about 2 and an unbounded
tripling run near the 3-adic pole. The reverse induction has to carry
one digit of divisibility through a real interval test.
-/

namespace MatrixMortality.Tripling

/-- Forward words; the intended starting point is strictly positive. -/
inductive Reach (x : ℚ) : ℚ → Prop where
  | start : Reach x x
  | triple {y} : Reach x y → Reach x (3*y)
  | fold {y} : Reach x y → Reach x (1/(1+y))

/-- A representative need not be reduced. -/
def point (a b : ℕ) : ℚ := a / (b : ℚ)

/-- Permitted stops for the forward descent. -/
structure Ready (a b : ℕ) : Prop where
  top : 0 < a
  bottom : 0 < b
  unit : ¬ 3 ∣ b
  hit : 3 ∣ a + b

/-- Apart from two balls the forward calculation gives strict height loss. -/
def Prices : Prop :=
  ∀ a b, Ready a b → a % 27 ≠ 2*b % 27 → (81 ∣ a+b → 10*a < b) →
    ∃ u v, Ready u v ∧ Reach (point a b) (point u v) ∧ u+3*v < a+3*b

/-- Undoing a tripling run puts the new denominator in the class zero. -/
def Intervals : Prop :=
  ∀ a b, 0 < a → 2*a < b → b < 3*a → 3 ∣ b →
    ∃ u v, 0 < u ∧ u ≤ v ∧ v ≤ a ∧ Reach (point u v) (point a b)

variable {x y z : ℚ} {a b : ℕ}

private theorem join (h : Reach x y) (g : Reach y z) : Reach x z := by
  induction g with
  | start => exact h
  | triple _ step => exact step.triple
  | fold _ step => exact step.fold

private theorem fold (hb : 0 < b) : Reach (point a b) (point b (a+b)) := by
  have eq : point b (a+b) = 1 / (1 + point a b) := by
    unfold point
    push_cast
    field_simp
    ring
  rw [eq]
  exact .fold .start

private theorem up : Reach (point a (3*b)) (point a b) := by
  have eq : 3 * point a (3*b) = point a b := by
    unfold point
    push_cast
    ring
  exact eq ▸ (Reach.triple Reach.start)

private theorem strip (hb : 0 < b) :
    ∃ w, 0 < w ∧ w ≤ b ∧ ¬ 3 ∣ w ∧ Reach (point a b) (point a w) := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases unit : 3 ∣ b
    · obtain ⟨k, rfl⟩ := unit
      obtain ⟨w, hw, small, live, path⟩ := ih k (by omega) (by omega)
      exact ⟨w, hw, by omega, live, join up path⟩
    exact ⟨b, hb, le_rfl, unit, .start⟩

/-- The loop fixes the height and divides the signed error by -9. -/
theorem loop (h : Ready a b) (near : a % 27 = 2*b % 27) :
    ∃ u v, Ready u v ∧ Reach (point a b) (point u v) ∧
      u+3*v = a+3*b ∧ 9*u+a = 18*v+2*b := by
  have top := h.top
  have bottom := h.bottom
  have unit := h.unit
  obtain ⟨w, hw⟩ := h.hit
  have first : Reach (point a b) (point b w) := by
    have move := fold (a := a) bottom
    rw [hw] at move
    exact join move up
  obtain ⟨v, hv⟩ : 3 ∣ w + (b+w) := by omega
  have last : Reach (point w (b+w)) (point (b+w) v) := by
    have move := fold (a := w) (b := b+w) (by omega)
    rw [hv] at move
    exact join move up
  exact ⟨b+w, v, by constructor <;> omega, join first (join (fold (by omega)) last),
    by omega, by omega⟩

private theorem third (left : ¬ 3 ∣ a) (right : ¬ 3 ∣ b) (sum : ¬ 3 ∣ a+b) :
    3 ∣ b + (a+b) := by
  rw [Nat.dvd_iff_mod_eq_zero] at left right sum ⊢
  rw [Nat.add_mod] at sum
  rw [Nat.add_mod, Nat.add_mod a b]
  have check : ∀ m n : Fin 3, m.val ≠ 0 → n.val ≠ 0 → (m.val+n.val) % 3 ≠ 0 →
      (n.val+(m.val+n.val)%3) % 3 = 0 := by decide
  exact check ⟨a % 3, by omega⟩ ⟨b % 3, by omega⟩ left right sum

/-- At high divisibility the length of the tripling run is unbounded. -/
theorem pole (h : Ready a b) (deep : 81 ∣ a+b) (large : b ≤ 10*a) :
    ∃ u v, Ready u v ∧ Reach (point a b) (point u v) ∧ u+3*v < a+3*b := by
  have top := h.top
  have bottom := h.bottom
  have unit := h.unit
  obtain ⟨k, hk⟩ := deep
  obtain ⟨w, hw, small, live, path⟩ := strip (a := b) (b := k) (by omega)
  have step : Reach (point a b) (point b w) := by
    have move := fold (a := a) bottom
    rw [hk] at move
    have shift : Reach (point b (81*k)) (point b k) := by
      rw [show 81*k = 3*(3*(3*(3*k))) by omega]
      exact join up (join up (join up up))
    exact join move (join shift path)
  by_cases done : 3 ∣ b+w
  · exact ⟨b, w, ⟨bottom, hw, live, done⟩, step, by omega⟩
  exact ⟨w, b+w, ⟨hw, by omega, done, third unit live done⟩, join step (fold hw), by omega⟩

private def error (a b : ℕ) := (a - 2*b) + (2*b - a)

private theorem stop (table : Prices) (start : Ready a b) : Reach (point a b) 1 := by
  suffices ∀ m k : ℕ, ∀ u v, Ready u v → u+3*v = m → error u v = k →
      Reach (point u v) 1 from this _ _ a b start rfl rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m outer =>
    intro k
    induction k using Nat.strong_induction_on with
    | h k inner =>
      intro u v ready mass gap
      by_cases final : u = 2*v
      · have pos := ready.bottom
        have two : point u v = 2 := by rw [final, point]; push_cast; field_simp
        rw [two]
        have step : Reach 2 (3*(1/(1+2))) := .triple (.fold .start)
        norm_num at step
        exact step
      by_cases near : u % 27 = 2*v % 27
      · obtain ⟨c, d, live, path, keep, shrink⟩ := loop ready near
        have smaller : error c d < k := by unfold error at gap ⊢; omega
        exact join path (inner _ smaller c d live (keep.trans mass) rfl)
      obtain ⟨c, d, live, path, less⟩ :
          ∃ c d, Ready c d ∧ Reach (point u v) (point c d) ∧ c+3*d < u+3*v := by
        by_cases cheap : 81 ∣ u+v → 10*u < v
        · exact table u v ready near cheap
        exact pole ready (by omega) (by omega)
      exact join path (outer _ (less.trans_eq mass) _ c d live rfl rfl)

private theorem enter (table : Prices) (ha : 0 < a) (hb : 0 < b)
    (unit : ¬ 3 ∣ b) : Reach (point a b) 1 := by
  by_cases live : 3 ∣ a+b
  · exact stop table ⟨ha, hb, unit, live⟩
  by_cases next : 3 ∣ b+(a+b)
  · exact join (fold hb) (stop table ⟨hb, by omega, live, next⟩)
  exact join (fold hb) (join (fold (by omega)) (stop table ⟨by omega, by omega, next,
    third unit live next⟩))

private theorem represent (pos : 0 < x) : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ point a b = x := by
  have top := Rat.num_pos.mpr pos
  have cast : (x.num.natAbs : ℤ) = x.num :=
    (Int.natCast_natAbs _).trans (abs_of_pos top)
  refine ⟨x.num.natAbs, x.den, by omega, x.den_pos, ?_⟩
  unfold point
  rw [← Int.cast_natCast, cast, Rat.num_div_den]

/-- From any positive rational the forward price check suffices. -/
theorem to_one (table : Prices) (pos : 0 < x) : Reach x 1 := by
  obtain ⟨u, v, hu, hv, rfl⟩ := represent pos
  obtain ⟨w, hw, _, live, path⟩ := strip (a := u) hv
  exact join path (enter table hu hw live)

private theorem raiseBottom (h : b < a) (hb : 0 < b) :
    ∃ v, a ≤ v ∧ v < 3*a ∧ 3 ∣ v ∧ Reach (point a v) (point a b) := by
  have bound : ∃ n : ℕ, a ≤ 3^n*b := by
    have powers : a ≤ 3^a := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) a)
    exact ⟨a, powers.trans (Nat.le_mul_of_pos_right _ hb)⟩
  have run (n : ℕ) : Reach (point a (3^n*b)) (point a b) := by
    induction n with
    | zero => simpa using (Reach.start : Reach (point a b) (point a b))
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact join up ih
  have least := Nat.find_spec bound
  have nonzero : Nat.find bound ≠ 0 := by
    intro zero
    rw [zero, pow_zero, one_mul] at least
    omega
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero nonzero
  have smaller := Nat.find_min bound (m := j) (by omega)
  rw [hj, pow_succ', mul_assoc] at least
  refine ⟨_, least, by omega, dvd_mul_right _ _, ?_⟩
  rw [← mul_assoc, ← pow_succ']
  exact run (j+1)

private theorem small (table : Intervals) (ha : 0 < a) (h : a ≤ b) :
    Reach 1 (point a b) := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    by_cases same : a = b
    · rw [← same, point, div_self (by positivity)]
      exact .start
    have last : Reach (point (b-a) a) (point a b) := by
      have move := fold (a := b-a) ha
      rw [Nat.sub_add_cancel h] at move
      exact move
    by_cases high : b-a ≤ a
    · exact join (ih a (by omega) (by omega) high) last
    obtain ⟨v, hv, wide, div, path⟩ := raiseBottom (lt_of_not_ge high) ha
    by_cases easy : v ≤ 2*(b-a)
    · by_cases equal : b-a = v
      · have pos : 0 < v := by omega
        have one : point (b-a) v = 1 := by rw [equal, point, div_self (by positivity)]
        rw [one] at path
        exact join path last
      have step : Reach (point (v-(b-a)) (b-a)) (point (b-a) v) := by
        have move := fold (a := v-(b-a)) (b := b-a) (by omega)
        rw [Nat.sub_add_cancel hv] at move
        exact move
      exact join (ih (b-a) (by omega) (by omega) (by omega)) (join step (join path last))
    obtain ⟨s, t, hs, ht, cap, toV⟩ := table (b-a) v (by omega) (by omega) wide div
    exact join (ih t (by omega) hs ht) (join toV (join path last))

/-- The two finite covers imply positive transitivity. -/
theorem transitive (forward : Prices) (backward : Intervals)
    (pos : 0 < x) (target : 0 < y) : Reach x y := by
  obtain ⟨a, b, ha, hb, rfl⟩ := represent target
  refine join (to_one forward pos) ?_
  by_cases h : a ≤ b
  · exact small backward ha h
  obtain ⟨v, hv, _, _, path⟩ := raiseBottom (lt_of_not_ge h) hb
  exact join (small backward ha hv) path

end MatrixMortality.Tripling
