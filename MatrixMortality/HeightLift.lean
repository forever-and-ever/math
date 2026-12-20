import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Carrying a closed walk to a higher visit

Read words from the outside in. Each letter has an integral height
increment and a rational translation. All slopes are powers of p/q.
At a vertex d levels higher, q^d copies of a loop do the work of
p^d at the lower vertex. The two visits can occur in either order.
-/

namespace MatrixMortality.HeightLift

variable {α : Type*} (step : α → ℤ) (fee : α → ℚ) (a : ℚ)

/-- Exponent of the common base in the multiplier. -/
def height (w : List α) : ℤ := (w.map step).sum

/-- Action on the point x, with the first letter acting last. -/
def act : List α → ℚ → ℚ
  | [], x => x
  | i :: w, x => a^(step i)*act w x + fee i

/-- Insert n copies at the chosen split. -/
def pack (u v c : List α) (n : ℕ) := u ++ (List.replicate n c).flatten ++ v

private theorem join (u v : List α) (x : ℚ) :
    act step fee a (u++v) x = act step fee a u (act step fee a v x) := by
  induction u with
  | nil => rfl
  | cons i u ih => simp only [List.cons_append, act, ih]

variable {a} {c : List α}

private theorem shift (ha : a ≠ 0) (u : List α) (x z : ℚ) :
    act step fee a u (x+z) = act step fee a u x + a^(height step u)*z := by
  induction u with
  | nil => simp [act, height]
  | cons i u ih =>
    have head : height step (i::u) = step i + height step u := by simp [height]
    rw [act, ih, head, zpow_add₀ ha, act]
    ring

private theorem copies (ha : a ≠ 0) (closed : height step c = 0) (n : ℕ) (x : ℚ) :
    act step fee a (List.replicate n c).flatten x = x+n*act step fee a c 0 := by
  have trans (t : ℚ) : act step fee a c t = act step fee a c 0 + t := by
    simpa [closed] using shift step fee ha c 0 t
  induction n with
  | zero => simp [act]
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, join, trans, ih, Nat.cast_succ]
    ring

private theorem insert (ha : a ≠ 0) (closed : height step c = 0)
    (u v : List α) (n : ℕ) (x : ℚ) :
    act step fee a (pack u v c n) x =
      act step fee a (u++v) x + a^(height step u)*(n*act step fee a c 0) := by
  rw [pack, join, join, copies step fee ha closed, shift step fee ha, join]

private theorem length (u v c : List α) (n : ℕ) :
    (pack u v c n).length = (u++v).length + n*c.length := by
  have count : (List.replicate n c).flatten.length = n*c.length := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ, List.flatten_cons, List.length_append, ih, Nat.succ_mul,
        Nat.add_comm]
  simp only [pack, List.length_append, count]
  omega

/-- Moving the batch keeps the map on all inputs and strictly shortens
the word, even for a nonintegral base. -/
theorem carry {p q d : ℕ} (hq : 0 < q) (hp : q < p) (hd : 0 < d)
    {u v s t : List α} (same : u++v = s++t) (rise : height step s = height step u + d)
    (closed : height step c = 0) (nonempty : c ≠ []) :
    act step fee (p/q) (pack u v c (p^d)) = act step fee (p/q) (pack s t c (q^d)) ∧
      (pack s t c (q^d)).length < (pack u v c (p^d)).length := by
  have q0 : (q : ℚ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
  have p0 : (p : ℚ) ≠ 0 := (Nat.cast_pos.mpr (hq.trans hp)).ne'
  have nz := div_ne_zero p0 q0
  constructor
  · funext x
    rw [insert step fee nz closed, insert step fee nz closed, same, rise, zpow_add₀ nz,
      zpow_natCast, div_pow, Nat.cast_pow, Nat.cast_pow, mul_assoc, ← mul_assoc _ ((q : ℚ)^d),
      div_mul_cancel₀ _ (pow_ne_zero d q0)]
  · rw [length, length, same]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right
      (pow_lt_pow_left₀ hp (Nat.zero_le q) hd.ne') (List.length_pos_iff.mpr nonempty)) _

end MatrixMortality.HeightLift
