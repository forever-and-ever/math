import MatrixMortality.PowerRatios

/-!
# From a reversible affine calculation to a directed path

The pole and infinity are genuine vertices. At an ordinary point
one may move the input in its affine class by dilation about the
pole. The output then dilates by the reciprocal factor about the
image of infinity. This allows independent entry and exit tests.
-/

namespace MatrixMortality.AffineSwitch

open Relation Ferrers

/-- Infinity is represented by none. -/
abbrev Line := Option ℚ

/-- The positive-determinant letter with image a and pole b. -/
def gate (a b d : ℚ) : Line → Line
  | none => some a
  | some x => if x = b then none else some (a-d/(x-b))

/-- Admissible end of an affine path. -/
def inbound (p : ℚ → Prop) : Line → Prop
  | none => True
  | some x => -1/2 < x ∧ p x

/-- Admissible start of an affine path. -/
def outbound (q : ℚ → Prop) : Line → Prop
  | none => True
  | some x => 0 < x ∧ q x

/-- The allowed change of scale at the gate. -/
def factor (m i j : ℕ) : ℚ := 2^(m*i)/3^(m*j)

/-- The congruence and local tests allow independently large exponents. -/
def Clearance (e : Line → Line → Prop) (p q : ℚ → Prop) (a b d : ℚ) : Prop :=
  ∀ x : ℚ, x ≠ b → ∃ m N : ℕ, 0 < m ∧ ∀ i j : ℕ, N ≤ i → N ≤ j →
    let t := factor m i j
    let u := b+t*(x-b)
    let v := a+(a-d/(x-b)-a)/t
    p u ∧ q v ∧ e (some x) (some u) ∧ e (some v) (some (a-d/(x-b)))

variable {e reach : Line → Line → Prop} {p q : ℚ → Prop} {a b d x : ℚ}

/-- Moving towards the pole on its left and away from it on its
right makes both real endpoint inequalities strict. -/
theorem scale (pa : 0 < a) (pb : -1/2 < b) (pd : 0 < d) (diff : x ≠ b)
    {m : ℕ} (step : 0 < m) (N : ℕ) :
    ∃ i j, N ≤ i ∧ N ≤ j ∧ -1/2 < b+factor m i j*(x-b) ∧
      0 < a+(a-d/(x-b)-a)/factor m i j := by
  rcases diff.lt_or_gt with left | right
  · have neg : d/(x-b) < 0 := div_neg_of_pos_of_neg pd (sub_neg.mpr left)
    obtain ⟨i, j, w, h, _, hi⟩ := rationalPowerRatios 0 0 N step
      (show (0:ℚ) < (b+1/2)/(2*(b-x)) by exact div_pos (by linarith) (by linarith))
      (div_lt_div_of_pos_left (by linarith) (by linarith) (by linarith) :
        (b+1/2)/(2*(b-x)) < (b+1/2)/(b-x))
    have lt : factor m i j*(b-x) < b+1/2 := (lt_div_iff₀ (sub_pos.mpr left)).mp hi
    have plus : 0 < (a-d/(x-b)-a)/factor m i j :=
      div_pos (by linarith) (by unfold factor; positivity)
    exact ⟨i, j, w, h, by linarith only [lt], add_pos pa plus⟩
  · have pos : 0 < d/(x-b)/a := div_pos (div_pos pd (sub_pos.mpr right)) pa
    obtain ⟨i, j, w, h, lo, _⟩ := rationalPowerRatios 0 0 N step pos (lt_add_one _)
    have fp : 0 < factor m i j := by unfold factor; positivity
    have lt : d/(x-b) < factor m i j*a := (div_lt_iff₀ pa).mp lo
    have plus := mul_pos fp (sub_pos.mpr right)
    refine ⟨i, j, w, h, by linarith only [pb, plus], ?_⟩
    rw [← neg_lt_iff_pos_add, ← neg_div, div_lt_iff₀ fp]
    linarith only [lt]

/-- Replace one formal crossing by a physical one with the same
two affine classes. This also works if one endpoint is infinity. -/
theorem crossing (refl : ∀ z, e z z) (pa : 0 < a) (pb : -1/2 < b) (pd : 0 < d)
    (pole : p b) (image : q a) (allow : Clearance e p q a b d) (z : Line) :
    ∃ w, inbound p w ∧ outbound q (gate a b d w) ∧ e z w ∧ e (gate a b d w) (gate a b d z) := by
  cases z with
  | none => exact ⟨none, trivial, ⟨pa, image⟩, refl _, refl _⟩
  | some x =>
    by_cases diff : x = b
    · subst x
      exact ⟨some b, ⟨pb, pole⟩, by simp [gate, outbound], refl _, refl _⟩
    obtain ⟨m, N, step, tail⟩ := allow x diff
    obtain ⟨i, j, w, h, lo, hi⟩ := scale pa pb pd diff step N
    obtain ⟨ip, oq, left, right⟩ := tail i j w h
    let t := factor m i j
    have pos : 0 < t := by unfold t factor; positivity
    have nz : x-b ≠ 0 := sub_ne_zero.mpr diff
    have hit : gate a b d (some (b+t*(x-b))) = some (a+(a-d/(x-b)-a)/t) := by
      rw [gate, if_neg (by simpa using mul_ne_zero pos.ne' nz)]
      congr 1
      rw [add_sub_cancel_left]
      field_simp
      ring
    refine ⟨some (b+t*(x-b)), ⟨lo, ip⟩, ?_, left, ?_⟩
    · rw [hit]
      exact ⟨hi, oq⟩
    · rw [hit, gate, if_neg diff]
      exact right

/-- Formal paths alternate free moves within an affine class and
the extra letter. They do not grant a formal inverse of that letter. -/
def Via (e : Line → Line → Prop) (g : Line → Line) : Line → Line → Prop :=
  ReflTransGen (fun u v => e u v ∨ g u = v)

/-- Criteria for replacing a formal path, one crossing at a time. -/
structure Transfer (e reach : Line → Line → Prop) (p q : ℚ → Prop) (g : Line → Line) :
    Prop where
  eqv : Equivalence e
  empty : ∀ z, reach z z
  chain : ∀ {x y z}, reach x y → reach y z → reach x z
  useGate : ∀ x, reach x (g x)
  connect : ∀ {x y}, outbound q x → inbound p y → e x y → reach x y
  switch : ∀ z, ∃ w, inbound p w ∧ outbound q (g w) ∧ e z w ∧ e (g w) (g z)

variable {g : Line → Line} {s t : Line}

/-- Between prepared endpoints, the whole formal calculation is valid. -/
theorem Transfer.lift (h : Transfer e reach p q g) (start : outbound q s)
    (finish : inbound p t) (path : Via e g s t) : reach s t := by
  have aux : ∃ w, reach s w ∧ outbound q w ∧ e w t := by
    clear finish
    induction path with
    | refl => exact ⟨s, h.empty _, start, h.eqv.refl s⟩
    | @tail u v _ edge ih =>
      obtain ⟨w, hit, oq, same⟩ := ih
      rcases edge with aff | rfl
      · exact ⟨w, hit, oq, h.eqv.trans same aff⟩
      obtain ⟨z, ip, after, left, right⟩ := h.switch u
      exact ⟨g z, h.chain hit (h.chain (h.connect oq ip (h.eqv.trans same left))
        (h.useGate z)), after, right⟩
  obtain ⟨w, hit, oq, same⟩ := aux
  exact h.chain hit (h.connect oq finish same)

/-- Two end preparations suffice if formal paths can be reversed. -/
theorem Transfer.all (h : Transfer e reach p q g) (symm : ∀ {x y},
    Via e g x y → Via e g y x)
    (first : ∀ x, ∃ z, reach x z ∧ Via e g x z ∧ outbound q z)
    (last : ∀ x, ∃ z, reach z x ∧ Via e g z x ∧ inbound p z)
    (path : Via e g s t) : reach s t := by
  obtain ⟨u, su, f, ready⟩ := first s
  obtain ⟨v, vt, l, clear⟩ := last t
  exact h.chain su (h.chain (h.lift ready clear ((symm f).trans (path.trans (symm l)))) vt)

end MatrixMortality.AffineSwitch
