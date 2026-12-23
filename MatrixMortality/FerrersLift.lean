import MatrixMortality.FerrersCut
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Lifting a local choice to an exact cut

One axis spends a power of a and divides by b. Its modular
coordinate needs one more base-b digit. On the other axis the
real residual changes but the residue is unchanged. Swapping
axes gives the column rule with the very same proof.
-/

namespace MatrixMortality.Ferrers

/-- Real sizes in the two bases and unit residues in the opposite bases. -/
abbrev Board := ℚ → ℚ → ℕ → ℕ → Prop

/-- All four coordinates come from the same value and bounds. -/
def Mark (s : Board) (a b h k n P Q : ℕ) : Prop :=
  ∃ (x y : ℚ) (u v : ℕ),
    (n:ℚ) = a^P*x ∧ (n:ℚ) = b^Q*y ∧
    n ≡ a^P*u [MOD b^h] ∧ n ≡ b^Q*v [MOD a^k] ∧
    s x y (u % b^h) (v % a^k)

/-- A move verified using only a box and one extra residue digit.
The first inequality on the amount keeps the opposite residue intact;
the second keeps the child above the bottom of the checked range. -/
inductive Cut (s : Board) (a b h k : ℕ) (x y : ℚ) (u v : ℕ) : Prop
  | skip : s (a*x) y (a*u % b^h) (v % a^k) → Cut s a b h k x y u v
  | strip (d r : ℕ) (digit : a^d*u = 1 + b*r)
      (small : a^k * ((a:ℚ)^d*x) ≤ 2097152)
      (large : 20000*b*((a:ℚ)^d*x) ≤ 2097152*(a^d*x-1))
      (next : s ((a^d*x-1)/b) (y*((a:ℚ)^d*x-1)/(a^d*x)) (r % b^h) (v % a^k)) :
      Cut s a b h k x y u v

variable {a b h k n P Q u v d r : ℕ} {s : Board} {x y : ℚ}

private theorem height (base : 1 < a) (high : 2097152 ≤ n)
    (hx : (n:ℚ) = a^P*x) (small : a^k * ((a:ℚ)^d*x) ≤ 2097152) :
    d+k ≤ P := by
  have ap : 0 < (a:ℚ) := by exact_mod_cast Nat.zero_lt_of_lt base
  have bound : (2097152:ℚ) ≤ n := by exact_mod_cast high
  have pos : 0 < (a:ℚ)^P*x := by rw [← hx]; linarith only [bound]
  have xp := pos_of_mul_pos_right pos (pow_pos ap P).le
  have le : (a:ℚ)^(d+k) ≤ a^P := by
    refine le_of_mul_le_mul_right ?_ xp
    rw [← hx, pow_add, mul_comm ((a:ℚ)^d), mul_assoc]
    exact small.trans bound
  exact (Nat.pow_le_pow_iff_right base).mp (by exact_mod_cast le)

private theorem bill (high : 2097152 ≤ n)
    (above : d ≤ P) (hx : (n:ℚ) = a^P*x)
    (large : 20000*b*((a:ℚ)^d*x) ≤ 2097152*(a^d*x-1)) :
    a^(P-d) + b*20000 ≤ n := by
  have split : (n:ℚ) = a^(P-d)*((a:ℚ)^d*x) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel above, hx]
  have combine := mul_le_mul_of_nonneg_left large (pow_nonneg (Nat.cast_nonneg (α := ℚ) a) (P-d))
  have high' : (2097152:ℚ) ≤ n := by exact_mod_cast high
  have pay : (a:ℚ)^(P-d) + b*20000 ≤ n := by
    have funded := mul_le_mul_of_nonneg_left (high'.trans_eq split)
      (show 0 ≤ (20000:ℚ)*b by positivity)
    rw [split]
    linarith only [combine, funded]
  exact_mod_cast pay

private theorem settlement (base : 0 < b) (above : d ≤ P)
    (due : a^(P-d) + b*20000 ≤ n) (hu : n ≡ a^P*u [MOD b*b^h])
    (digit : a^d*u = 1 + b*r) :
    ∃ m : ℕ, 20000 ≤ m ∧ n = a^(P-d) + b*m ∧ m ≡ a^(P-d)*r [MOD b^h] := by
  let p := a^(P-d)
  have rhs : a^P*u = p + b*(p*r) := by
    rw [show a^P = p*a^d by unfold p; rw [← pow_add, Nat.sub_add_cancel above],
      mul_assoc, digit]
    ring
  have match' : n ≡ p + b*(p*r) [MOD b*b^h] := rhs ▸ hu
  have pay : p + b*20000 ≤ n := due
  have baseMod : p ≡ n [MOD b] := by
    refine Nat.ModEq.trans ?_ (match'.of_mul_right _).symm
    rw [add_comm]
    exact Nat.ModEq.modulus_mul_add.symm
  obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd' (by omega : p ≤ n)).mp baseMod
  have hn : n = p + b*m := by omega
  have long : 20000 ≤ m := Nat.le_of_mul_le_mul_left (by omega : b*20000 ≤ b*m) base
  refine ⟨m, long, hn, Nat.ModEq.mul_left_cancel' base.ne' ?_⟩
  exact Nat.ModEq.add_left_cancel (Nat.ModEq.refl p) (hn ▸ match')

private theorem passive {m : ℕ} (cop : a.Coprime b) (free : Q ≠ 0)
    (ge : k ≤ P-d) (hv : n ≡ b^Q*v [MOD a^k])
    (hn : n = a^(P-d) + b*m) :
    m ≡ b^(Q-1)*v [MOD a^k] := by
  have unit : (a^k).gcd b = 1 := cop.pow_left k
  refine Nat.ModEq.cancel_left_of_coprime unit ?_
  have zero : a^(P-d) ≡ 0 [MOD a^k] := Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow a ge)
  have fixed : a^(P-d) + b*m ≡ b*m [MOD a^k] := by simpa using zero.add_right (b*m)
  rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr free)]
  exact fixed.symm.trans (hn ▸ hv)

/-- Tighten the active bound, or strip one edge, keeping the orientation. -/
def Step (s : Board) (a b h k n P Q : ℕ) : Prop :=
  Mark s a b h k n (P-1) Q ∨ ∃ j m, j ≤ P ∧ 20000 ≤ m ∧
    n = a^j+b*m ∧ Mark s a b h k m j (Q-1)

/-- Read a box move at arbitrarily large exponents. -/
theorem Cut.step (rule : Cut s a b h k x y u v) (base : 1 < a) (bp : 0 < b)
    (cop : a.Coprime b) (high : 2097152 ≤ n) (pp : 0 < P) (qp : 0 < Q)
    (hx : (n:ℚ) = a^P*x) (hy : (n:ℚ) = b^Q*y)
    (hu : n ≡ a^P*u [MOD b*b^h]) (hv : n ≡ b^Q*v [MOD a^k]) :
    Step s a b h k n P Q := by
  have past : a^(P-1)*a = a^P := by rw [← pow_succ, Nat.sub_add_cancel pp]
  cases rule with
  | skip next =>
    refine Or.inl ⟨_, _, a*u, v, ?_, hy, ?_, hv, next⟩
    · rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel pp, hx]
    · rw [← mul_assoc, past]
      exact hu.of_mul_left b
  | strip d r digit small large next =>
    have budget := height base high hx small
    have above : d ≤ P := by omega
    have due := bill high above hx large
    obtain ⟨m, floor, hn, left⟩ := settlement bp above due hu digit
    have right := passive cop qp.ne' (show k ≤ P-d by omega) hv hn
    have sum : (n:ℚ) = a^(P-d)+b*m := by exact_mod_cast hn
    have split : (n:ℚ) = a^(P-d)*((a:ℚ)^d*x) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel above, hx]
    have pos : 0 < (b:ℚ) := by exact_mod_cast bp
    have total : 0 < (n:ℚ) := by exact_mod_cast (show 0 < n by omega)
    have xp := pos_of_mul_pos_right (split ▸ total : 0 < (a:ℚ)^(P-d)*(a^d*x))
      (pow_nonneg (Nat.cast_nonneg _) _)
    refine Or.inr ⟨P-d, m, Nat.sub_le _ _, floor, hn, _, _, r, v, ?_, ?_, left, right, next⟩
    · rw [← mul_div_assoc, eq_div_iff pos.ne']
      linarith only [sum, split]
    · have prev : (b:ℚ)^(Q-1)*y = (n:ℚ)/b := by
        rw [eq_div_iff pos.ne', mul_right_comm, ← pow_succ, Nat.sub_add_cancel qp, hy]
      rw [← mul_div_assoc, ← mul_assoc _ y, prev, div_mul_eq_mul_div,
        eq_div_iff xp.ne', eq_div_iff pos.ne']
      linarith only [congrArg (· * ((a:ℚ)^d*x)) sum, split]

/-- Read one more residue digit without changing the recorded coordinates. -/
theorem refineResidue {i : ℕ} (unit : a*i ≡ 1 [MOD b*b^h]) (bp : 0 < b)
    (cop : a.Coprime b) (hu : n ≡ a^P*u [MOD b^h]) :
    ∃ z < b*b^h, z % b^h = u % b^h ∧ n ≡ a^P*z [MOD b*b^h] := by
  let m := b*b^h
  have power : a^P*i^P ≡ 1 [MOD m] := by simpa [mul_pow] using unit.pow P
  have large : n ≡ a^P*((i^P*n)%m) [MOD m] := by
    refine Nat.ModEq.trans ?_ ((Nat.mod_modEq _ m).symm.mul_left _)
    rw [← mul_assoc]
    simpa using (power.mul_right n).symm
  have reduced : a^P*((i^P*n)%m) ≡ a^P*u [MOD b^h] :=
    (large.of_mul_left b).symm.trans hu
  exact ⟨_, Nat.mod_lt _ (Nat.mul_pos bp (Nat.pow_pos bp)),
    Nat.ModEq.cancel_left_of_coprime ((cop.pow_left P).pow_right h).symm reduced, large⟩

end MatrixMortality.Ferrers
