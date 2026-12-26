import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Opposite readings at five and seven

A row of the decoder lists the possible residues of the input
of a forward cut. The list of heights is the cut's name. Even
when two rows meet, at most one has a translated letter.
-/

namespace MatrixMortality.Counterread

/-- A bounded reading with n cuts, real endpoints x and y
and forward slope r. The initial point is the image of the
terminal point. -/
inductive Reading : ℕ → ℚ → ℚ → ℚ → Prop where
  | stop {y : ℚ} (pos : 0 ≤ y) : Reading 0 y y 1
  | cut {n : ℕ} {s b x y r : ℚ} (slope : 0 < s) (gap : s ≤ b+3/10)
      (cap : b+s*x ≤ 11) (tail : Reading n x y r) :
      Reading (n+1) (b+s*x) y (s*r)

/-- Contraction along a bounded reading including expanding pieces. -/
theorem shrink {n : ℕ} {x y r : ℚ} (word : Reading n x y r) :
    r * (1+y) ≤ (19/20:ℚ)^n * (1+x) := by
  induction word with
  | stop => simp
  | @cut n s b x y r slope gap cap _ ih =>
    have step : s * (1+x) ≤ 19/20 * (1+(b+s*x)) := by
      linarith only [cap, gap]
    calc
      s*r*(1+y) = s*(r*(1+y)) := mul_assoc _ _ _
      _ ≤ s*((19/20:ℚ)^n*(1+x)) := mul_le_mul_of_nonneg_left ih slope.le
      _ = (19/20:ℚ)^n*(s*(1+x)) := mul_left_comm _ _ _
      _ ≤ (19/20:ℚ)^n*(19/20*(1+(b+s*x))) :=
        mul_le_mul_of_nonneg_left step (by positivity)
      _ = (19/20:ℚ)^(n+1)*(1+(b+s*x)) := by rw [pow_succ, mul_assoc]

/-- A decoder associates each cut with the permitted residue codes. -/
abbrev Decoder := List (List ℕ × List ℕ)

/-- Codes of 7x modulo 343. -/
def seven : Decoder :=
  [([], [0,49,91,196]), ([0], [98,294]), ([1,0], [182,280]),
   ([0,1,0], [35,84]), ([2,1,0], [289,338])]

/-- Codes of 5x modulo 625. -/
def five : Decoder :=
  [([], [0,25,100,125,200,225,250,310,350,375,400,500]),
   ([0], [0,200,250,300,325,375,575]), ([1,0], [105,130,230,255,355,480]),
   ([0,1,0], [30,280,405,605]), ([1,1,0], [120,320,370,620]),
   ([2,2,1,0], [218,343,468])]

/-- A code permits a particular list of heights. -/
def Reads (book : Decoder) (c : ℕ) (h : List ℕ) : Prop :=
  ∃ row ∈ book, row.1 = h ∧ c ∈ row.2

variable {c : ℕ} {g h : List ℕ}

/-- At seven the whole cut is forced. -/
theorem unique (a : Reads seven c g) (b : Reads seven c h) : g = h := by
  have disjoint : ∀ x ∈ seven, ∀ y ∈ seven, ∀ i ∈ x.2, i ∈ y.2 → x.1 = y.1 := by
    decide
  obtain ⟨x, hx, rfl, cx⟩ := a
  obtain ⟨y, hy, rfl, cy⟩ := b
  exact disjoint x hx y hy c cx cy

/-- At five only the two shortest cuts can be confused. -/
theorem fork (a : Reads five c g) (b : Reads five c h) :
    g = h ∨ (g = [] ∧ h = [0]) ∨ (g = [0] ∧ h = []) := by
  have choices : ∀ x ∈ five, ∀ y ∈ five, ∀ i ∈ x.2, i ∈ y.2 →
      x.1 = y.1 ∨ (x.1 = [] ∧ y.1 = [0]) ∨ (x.1 = [0] ∧ y.1 = []) := by
    decide
  obtain ⟨x, hx, rfl, cx⟩ := a
  obtain ⟨y, hy, rfl, cy⟩ := b
  exact choices x hx y hy c cx cy

/-- A balanced prefix would append all its translated slots on
the outside of the cut. A nonempty chosen cut absorbs none. -/
theorem lock {book : Decoder} {slots : List ℕ} (which : book = five ∨ book = seven)
    (chosen : Reads book c h) (active : h ≠ []) (actual : Reads book c (slots ++ h)) :
    slots = [] := by
  have same : slots ++ h = h := by
    rcases which with rfl | rfl
    · rcases fork actual chosen with hit | blank | blank
      · exact hit
      · exact False.elim (active (List.append_eq_nil_iff.mp blank.1).2)
      · exact False.elim (active blank.2)
    · exact unique actual chosen
  exact List.append_cancel_right (same.trans (List.nil_append h).symm)

end MatrixMortality.Counterread
