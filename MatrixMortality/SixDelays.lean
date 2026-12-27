import Mathlib.Data.Int.Basic

/-!
# The six-delay obstruction

The schedule 1,1,1,2,2,1 gives three possible leading-term
histories in a transfer from degree two to degree three. None
of the resulting valuation systems is consistent at a prime
where every integral bridge reduces to a translation.
-/

namespace MatrixMortality.SixDelays

/-- Valuations of a nonzero off-diagonal entry and the lower right
entry, respectively. Here e is the valuation of 2. -/
def Side (e : ℤ) (b d : ℤ) : Prop :=
  (d < 0 ∧ b = d) ∨ (0 < d ∧ b = 0) ∨ (d = 0 ∧ e ≤ b)

/-- Valuation of the lower right entry when the upper left vanishes. -/
def Drop (e : ℤ) (d : ℤ) : Prop := (e = 1 ∧ 0 < d) ∨ (e = 0 ∧ d = 0)

variable {e : ℤ} {d₀ d₁ d₂ d₃ d₄ b₂ b₃ b₄ h₀ h₁ h₂ x z : ℤ}

/-- The common constraints from reading the last three delays backwards.
Here dᵢ, bᵢ are valuations of the raw lower right and upper right
entries. The mark has valuation z; the middle linear factor is 1+uX
with u of valuation x. -/
structure Tail (e : ℤ) (d₀ d₁ d₂ d₃ d₄ b₂ b₃ b₄ x z : ℤ) : Prop where
  second : Side e b₂ d₂
  third : Side e b₃ d₃
  fourth : Side e b₄ d₄
  join : b₃+d₃ = b₂-d₂-x
  fork : 2*b₄ < b₃-d₃
  mark : b₄-d₄ = z
  peak : d₄ < 0 → 2*x = b₃-d₃
  balance : d₀+d₁+d₂+d₃+d₄ = 0

/-- A middle bridge with BC = −2 and AD = −1 has unit upper
right entry, and residue characteristic two is impossible. -/
theorem middle (nonneg : 0 ≤ e) (top : Side e b₃ 0) (bottom : Side e h₂ 0)
    (product : b₃+h₂ = e) :
    e = 0 ∧ b₃ = 0 := by
  unfold Side at top bottom
  omega

/-- The first bridge preserves the leading term. -/
theorem late (tail : Tail e d₀ d₁ d₂ 0 d₄ b₂ 0 b₄ x z)
    (first : Side e h₀ d₀) (loss : Drop e d₁)
    (left : x = -d₁-h₀-d₀) (right : x = -d₁-b₂-d₂) : False := by
  obtain ⟨second, third, fourth, _, fork, _, peak, balance⟩ := tail
  unfold Side at first second third fourth
  unfold Drop at loss
  have singular : d₄ < 0 := by omega
  have zero := peak singular
  have nonpos : d₀ ≤ 0 ∧ d₂ ≤ 0 := by omega
  omega

/-- The first and third bridges both lose the leading term. -/
theorem double (tail : Tail e d₀ d₁ d₂ d₃ d₄ 0 b₃ b₄ x z)
    (first : Drop e d₀) (second : Drop e d₂)
    (root : x = h₁-d₁-d₀) (input : z = 2*x+d₀)
    (crossing : d₀ = 2*h₁+d₂) : False := by
  obtain ⟨_, third, fourth, join, fork, mark, peak, balance⟩ := tail
  unfold Drop at first second
  have nonneg : 0 ≤ e ∧ 0 ≤ d₀ ∧ 0 ≤ d₂ := by omega
  have pair : 2*(b₃+d₃) = d₀-d₂+2*d₁ := by omega
  have output : z = -2*d₁-d₂ := by omega
  unfold Side at third fourth
  have singular : d₄ < 0 := by omega
  have zero : z = 0 := by omega
  have twice := peak singular
  omega

/-- The first bridge loses the leading term; the second fixes zero. -/
theorem early (tail : Tail e d₀ 0 d₂ d₃ d₄ b₂ 0 b₄ x z)
    (first : Drop e d₀) (close : 0 < h₁) (side : Side e h₂ d₂)
    (middleLoss : Drop e d₃) (root : x = h₁-d₀)
    (input : z = h₂-d₂) (crossing : d₀ = 2*h₁+b₂+d₂) : False := by
  obtain ⟨second, _, fourth, join, _, mark, peak, balance⟩ := tail
  unfold Side at side second fourth
  unfold Drop at first middleLoss
  have central : d₃ = h₁+2*b₂ := by omega
  have dyadic : e = 1 := by omega
  have singular : d₄ < 0 := by omega
  have zero : z = 0 := by omega
  have both : d₂ < 0 ∧ x = -d₃ := by omega
  have twice := peak singular
  omega

end MatrixMortality.SixDelays
