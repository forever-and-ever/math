import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic.Ring

/-!
# A second ternary window

The carry test keeps several possible histories. An entry of a bid
depends on three future quantities: the remaining net rise, the last
sign written, and the final carry including the high input digit.
Different entries can come from different histories. A finite cover
of these tables gives actual readings for lists of arbitrary length.
-/

namespace MatrixMortality.TernaryRelay

/-- The shared part of several possible readings. A true sign bit means minus. -/
structure Cell where
  /-- Sum of the increments so far. -/
  height : ℤ
  /-- Quotient left by the previous division. -/
  carry : ℤ
  /-- Most recent output sign, initially the last input sign. -/
  sign : Bool

/-- Input sign and trit. -/
abbrev Letter := Bool × ℤ

/-- A table offers at least a given score at a cell and a future index. -/
abbrev Table := Cell → ℤ → Bool → ℤ → ℤ → Prop

private def polarity (s : Bool) : ℤ := if s then -1 else 1

private def flip (s t : Bool) : ℤ := if s = t then 0 else 1

/-- An increment b reads a trit at signed radix r with coefficient u. -/
def Move (r u : ℤ) (s : Bool) (l : Letter) (x y : Cell) (b : ℤ) : Prop :=
  b ≤ 2 ∧ b % 2 = flip s l.1 ∧ y.height = x.height + b ∧
  l.2 + x.carry + u * polarity l.1 * y.height = polarity y.sign + r * y.carry

private def credit (s : Bool) (l : Letter) (x y : Cell) (b : ℤ) : ℤ :=
  b + 2 * (flip s l.1 - flip x.sign y.sign)

/-- Actual moves with prescribed final input sign p and high digit e.
The four result indices are net rise, last output sign, high carry and credit. -/
inductive Reading (r u : ℤ) (p : Bool) (e : ℤ) :
    Bool → Cell → List Letter → ℤ → Bool → ℤ → ℤ → Prop
  | stop (x : Cell) : Reading r u p e p x [] 0 x.sign (x.carry + e) 0
  | step {s : Bool} {l : Letter} {x y : Cell} {ls : List Letter}
      {b a v g : ℤ} {t : Bool} (move : Move r u s l x y b)
      (tail : Reading r u p e l.1 y ls a t v g) :
      Reading r u p e s x (l :: ls) (a + b) t v (g + credit s l x y b)

/-- One exact step. Existence is inside the three future indices. -/
def advance (r u : ℤ) (s : Bool) (A : Table) (l : Letter) : Table :=
  fun y a t v g => ∃ x b, Move r u s l x y b ∧ A x (a + b) t v (g - credit s l x y b)

private def shift (x : Cell) (h c : ℤ) : Cell :=
  ⟨x.height + h, x.carry + c, x.sign⟩

/-- The same shifts must work for every cell and every future index. -/
def Covers (B A : Table) : Prop :=
  ∃ h c z : ℤ, ∀ x a t v g, A x a t v g → B (shift x h c) a t (v + z) g

variable {r u : ℤ} {p s : Bool} {A B C : Table}

private theorem Covers.chain (outer : Covers C B) (inner : Covers B A) : Covers C A := by
  obtain ⟨h, c, z, f⟩ := inner
  obtain ⟨i, d, w, g⟩ := outer
  refine ⟨h + i, c + d, z + w, ?_⟩
  intro x a t v score offer
  simpa only [shift, add_assoc] using g _ _ _ _ _ (f x a t v score offer)

private theorem transport (base : r = 3 ∨ r = -3) (dom : Covers B A)
    (s t : Bool) (d : ℤ) (u : ℤ) :
    ∃ j : ℤ, 0 ≤ j ∧ j < 3 ∧ Covers (advance r u s B (t,d)) (advance r u s A (t,j)) := by
  obtain ⟨h, c, z, lift⟩ := dom
  let w := d + c + u * polarity t * h
  obtain ⟨j, m, lo, hi, eq⟩ : ∃ j m : ℤ, 0 ≤ j ∧ j < 3 ∧ w = j + r*m := by
    rcases base with rfl | rfl
    · exact ⟨w % 3, w / 3, by omega, by omega, by omega⟩
    · exact ⟨w % 3, -(w / 3), by omega, by omega, by omega⟩
  refine ⟨j, lo, hi, h, m, z, ?_⟩
  intro y a last v g step
  obtain ⟨x, b, ⟨bound, parity, height, digit⟩, offer⟩ := step
  refine ⟨shift x h c, b, ⟨bound, parity, ?_, ?_⟩, lift _ _ _ _ _ offer⟩
  · change y.height + h = x.height + h + b
    rw [height, add_right_comm]
  · change d + (x.carry + c) + u * polarity t * (y.height + h) =
      polarity y.sign + r * (y.carry + m)
    change j + x.carry + u * polarity t * y.height = polarity y.sign + r * y.carry at digit
    calc
      _ = (j + x.carry + u * polarity t * y.height) + r * m := by
        rw [show d + (x.carry + c) + u * polarity t * (y.height + h) =
          w + x.carry + u * polarity t * y.height by unfold w; ring, eq]
        ring
      _ = _ := by rw [digit]; ring

/-- Closure is tested only at the three standard lifts. -/
structure Certificate (r u : ℤ) (p : Bool) (keep : Bool → Table → Prop) : Prop where
  finish : ∀ A, keep p A → ∀ e : ℤ, ∃ x, A x 0 x.sign (x.carry + e) 0
  extend : ∀ s A, keep s A → ∀ (t : Bool) (d : ℤ), 0 ≤ d → d < 3 →
    ∃ B, keep t B ∧ Covers (advance r u s A (t,d)) B

/-- Every sign list ending at p has a paid reading, for every lift
including the high trit. The initial table may dominate a retained one. -/
theorem sound {keep : Bool → Table → Prop} (base : r = 3 ∨ r = -3)
    (cert : Certificate r u p keep) (held : keep s A) (dom : Covers B A)
    (ls : List Letter) (ending : ls.foldl (fun _ l => l.1) s = p) (e : ℤ) :
    ∃ x a t v g, B x a t v (-g) ∧ Reading r u p e s x ls a t v g := by
  induction ls generalizing A B s with
  | nil =>
    have last : s = p := ending
    subst s
    obtain ⟨h, c, z, lift⟩ := dom
    obtain ⟨x, win⟩ := cert.finish A held (e + c - z)
    refine ⟨_, _, _, _, _, ?_, Reading.stop (shift x h c)⟩
    simpa only [shift, neg_zero, show x.carry + (e + c - z) + z = x.carry + c + e by omega]
      using lift _ _ _ _ _ win
  | cons l ls ih =>
    obtain ⟨j, lo, hi, send⟩ := transport base dom s l.1 l.2 u
    obtain ⟨T, next, cover⟩ := cert.extend s A held l.1 j lo hi
    obtain ⟨y, a, t, v, g, ⟨x, b, move, offer⟩, tail⟩ :=
      ih next (send.chain cover) ending
    refine ⟨_, _, _, _, _, ?_, Reading.step move tail⟩
    rwa [neg_add, ← sub_eq_add_neg]

/-- For r = 3, u = 4, all positive input signs and W = S+2 modulo R,
halve the even heights. Start the reduced carry at one. The indices
are length, last half-height, carry, last output bit and change count. -/
inductive Trace (first : ℤ) : ℕ → ℤ → ℤ → ℤ → ℤ → Prop
  | start {z t : ℤ} (rise : first ≤ 1) (bit : t = 0 ∨ t = 1)
      (eq : 1 + 4*first + t = 3*z) : Trace first 1 first z t t
  | step {n : ℕ} {a z t f b y j : ℤ} (past : Trace first n a z t f)
      (rise : b ≤ a+1) (bit : j = 0 ∨ j = 1) (eq : z + 4*b + j = 3*y) :
      Trace first (n+1) b y j (f + if j = t then 0 else 1)

private structure Bounds (first : ℤ) (n : ℕ) (a z t f : ℤ) : Prop where
  floor : 2*a ≤ z
  ceiling : z ≤ 2
  nonpos : first < 1 → z ≤ 0
  lost : first ≠ 1 → first ≠ -1 → z ≤ -2
  count : 0 ≤ f
  parity : t = f % 2
  zero : f = 0 → z ≤ -1 ∧ z % 2 = 1
  twice : f = 0 → 2 ≤ n → z ≤ -3
  paid : first = 1 → 1 ≤ f
  odd : first = 1 → f = 1 → (z + n) % 2 = 1

private theorem bounds {first a z t f : ℤ} {n : ℕ} (path : Trace first n a z t f) :
    Bounds first n a z t f := by
  induction path with
  | start rise bit eq =>
    constructor <;> omega
  | @step n a z t f b y j past rise bit eq ih =>
    have lower : 2*b ≤ y := by
      have := ih.floor
      omega
    have even_limit (d : ℤ) (limit : z ≤ 2*d) : y ≤ 2*d := by
      have level : b ≤ d := by omega
      omega
    have rate : 0 ≤ f := ih.count
    have parity : t = f % 2 := ih.parity
    refine ⟨lower, even_limit 1 ih.ceiling, fun h => even_limit 0 (ih.nonpos h), ?_,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h k
      have start := ih.lost h k
      have neg := even_limit (-1) (by omega)
      omega
    · split <;> omega
    · split <;> omega
    · have := ih.zero
      split <;> omega
    · have := ih.zero
      split <;> omega
    · have := ih.paid
      split <;> omega
    · intro start one
      have raised := ih.paid start
      have same : j = t := by split at one <;> omega
      have odd := ih.odd start (by simp only [same, if_true] at one; omega)
      omega

/-- The only possible ends of an even block with half-height at least
the output change count minus one. No lower bound on increments is assumed. -/
theorem fork {first a z t f : ℤ} {n : ℕ} (path : Trace first n a z t f)
    (long : 2 ≤ n) (even : n % 2 = 0) (cheap : f ≤ a+1) :
    (first = -1 ∧ a = 0 ∧ z = 0 ∧ t = 1 ∧ f = 1) ∨
    (first = 1 ∧ a = 0 ∧ z = 1 ∧ t = 1 ∧ f = 1) ∨
    (first = 1 ∧ a = 1 ∧ z = 2 ∧ t = 0 ∧ f = 2) := by
  obtain ⟨floor, ceiling, nonpos, lost, count, parity, _, twice, _, odd⟩ := bounds path
  have flips : 1 ≤ f := by omega
  by_cases start : first = 1
  · by_cases one : f = 1
    · have residue := odd start one
      exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
  · exact Or.inl (by omega)

end MatrixMortality.TernaryRelay
