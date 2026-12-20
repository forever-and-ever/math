import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Two commuting clocks in a binary alphabet

The single letter F and the palindrome YYFYFYY multiply by v and q.
The factors u and d isolate their respective depths at 2 and 3.
-/

namespace MatrixMortality.Spindle

/-- Unit at 3, simple zero at 2. -/
def u : ℚ := 154/751

/-- Unit at 2, simple zero at 3. -/
def d : ℚ := -3/77

/-- Slope of the single letter. -/
def v : ℚ := u*d

/-- Slope of the palindrome. -/
def q : ℚ := u^2*d^3

/-- Numerator coefficient of Y, normalized by Y(0) = 1. -/
def a : ℚ := -1415939940543628201/1416391474905458599

/-- Denominator coefficient of Y. -/
def c : ℚ := -1924835848333433405812882306774354528/2006164810184860356187025126503042801

/-- The first letter F. -/
def tick (x : ℚ) := v*x

/-- The second letter Y. -/
def turn (x : ℚ) := (a*x+1)/(c*x+1)

/-- Two turns. -/
def drift (x : ℚ) := turn (turn x)

/-- The prefix YYFY of the palindrome. -/
def hook (x : ℚ) := drift (tick (turn x))

/-- The word YFYYF. Its square is Y followed by two ticks and a palindrome. -/
def bridge (x : ℚ) := turn (tick (drift (tick x)))

/-- A common real interval. -/
def Inside (x : ℚ) : Prop := -1/125 ≤ x ∧ x ≤ 2001/2000

variable {x y : ℚ}

theorem v_ne : v ≠ 0 := by norm_num [v, u, d]

theorem q_ne : q ≠ 0 := by norm_num [q, u, d]

theorem tick_inj : Function.Injective tick := fun _ _ h => mul_left_cancel₀ v_ne h

theorem turn_den (hx : Inside x) : 0 < c*x+1 := by
  unfold c
  linarith only [hx.2]

theorem turn_le (hx : Inside x) (hy : Inside y) (h : x ≤ y) : turn y ≤ turn x := by
  rw [turn, turn, div_le_div_iff₀ (turn_den hy) (turn_den hx)]
  have hc : a ≤ c := by norm_num [a, c]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr h)]

theorem turn_inj (hx : Inside x) (hy : Inside y) (h : turn x = turn y) : x = y := by
  have eq := (div_eq_div_iff (turn_den hx).ne' (turn_den hy).ne').mp h
  refine mul_left_cancel₀ (show a-c ≠ 0 by norm_num [a, c]) ?_
  linear_combination eq

theorem Inside.tick (hx : Inside x) : Inside (tick x) := by
  norm_num [Spindle.tick, v, u, d, Inside]
  constructor <;> linarith only [hx.1, hx.2]

theorem Inside.turn (hx : Inside x) : Inside (turn x) := by
  refine ⟨le_trans ?_ (turn_le hx (by norm_num [Inside]) hx.2),
    le_trans (turn_le (by norm_num [Inside]) hx hx.1) ?_⟩
  · norm_num [Spindle.turn, a, c]
  · norm_num [Spindle.turn, a, c]

theorem Inside.drift (hx : Inside x) : Inside (drift x) := hx.turn.turn

theorem Inside.hook (hx : Inside x) : Inside (hook x) := hx.turn.tick.drift

theorem Inside.bridge (hx : Inside x) : Inside (bridge x) := hx.tick.drift.tick.turn

theorem hook_inj (hx : Inside x) (hy : Inside y) (h : hook x = hook y) : x = y :=
  turn_inj hx hy (tick_inj (turn_inj hx.turn.tick hy.turn.tick
    (turn_inj hx.turn.tick.turn hy.turn.tick.turn h)))

/-- Leading coefficient of YY. -/
def gain : ℚ := 798844189750756882491331/811606675108770467612131

/-- Translation of YY. -/
def shift : ℚ := 6382259985923996447094/811606675108770467612131

/-- Denominator coefficient of YY. -/
def warp : ℚ := c*shift

theorem drift_den (hx : Inside x) : 0 < warp*x+1 := by
  norm_num [warp, c, shift]
  linarith only [hx.2]

theorem turn_spec (hx : Inside x) : turn x * (c*x+1) = a*x+1 :=
  div_mul_cancel₀ _ (turn_den hx).ne'

theorem drift_eq (hx : Inside x) : drift x = (gain*x+shift)/(warp*x+1) := by
  rw [drift, turn, div_eq_div_iff (turn_den hx.turn).ne' (drift_den hx).ne']
  refine mul_right_cancel₀ (turn_den hx).ne' ?_
  rw [mul_right_comm, mul_assoc _ (c*turn x+1), add_mul, add_mul (c*turn x),
    mul_assoc a, mul_assoc c, turn_spec hx]
  norm_num [a, c, gain, warp, shift]
  ring

theorem drift_mono (hx : Inside x) (hy : Inside y) (h : x ≤ y) : drift x ≤ drift y :=
  turn_le hy.turn hx.turn (turn_le hx hy h)

theorem drift_inj (hx : Inside x) (hy : Inside y) (h : drift x = drift y) : x = y :=
  turn_inj hx hy (turn_inj hx.turn hy.turn h)

theorem hooked (hx : Inside x) :
    hook x * (gain-warp*(x/v)) = q*(x/v-shift) := by
  rw [hook, drift_eq hx.turn.tick]
  have hv := v_ne
  have hz := (drift_den hx.turn.tick).ne'
  rw [div_mul_eq_mul_div, div_eq_iff hz]
  refine mul_right_cancel₀ (turn_den hx).ne' ?_
  rw [mul_right_comm, mul_assoc _ (warp*tick (turn x)+1), add_mul, add_mul (warp*tick (turn x)),
    mul_assoc gain, mul_assoc warp]
  unfold tick
  rw [mul_assoc v, turn_spec hx]
  field_simp [hv]
  norm_num [gain, warp, shift, a, c, q, v, u, d]
  ring

theorem latch (hx : Inside x) : hook (tick (drift x)) = q*x := by
  have key := hooked hx.drift.tick
  have den : gain-warp*drift x ≠ 0 := by
    norm_num [gain, warp, c, shift]
    linarith only [hx.drift.1]
  refine mul_right_cancel₀ den ?_
  have eq : tick (drift x) / v = drift x := mul_div_cancel_left₀ _ v_ne
  have reduced : hook (tick (drift x)) * (gain-warp*drift x) = q*(drift x-shift) := by
    simpa only [eq] using key
  have hd := (div_eq_iff (drift_den hx).ne').mp (drift_eq hx).symm
  linear_combination reduced - q * hd

theorem Inside.latch (hx : Inside x) : Inside (q*x) :=
  (Spindle.latch hx) ▸ hx.drift.tick.hook

theorem square (hx : Inside x) : bridge (bridge x) = turn (tick (tick (q*x))) := by
  have commute : q*tick x = tick (q*x) := by unfold tick; ring
  change turn (tick (hook (tick (drift (tick x))))) = _
  rw [latch hx.tick, commute]

end MatrixMortality.Spindle
