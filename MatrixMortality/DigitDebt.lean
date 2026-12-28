import MatrixMortality.DigitShot

/-!
# Borrowing expansion steps

A digit at height t is a conjugate by a possibly negative power.
Adjacent heights need only rise by at most e. A nonnegative
last height repays the debt and yields a positive word.
-/

namespace MatrixMortality.DigitDebt

open PositiveBasis

local notation "Map" => Equiv.Perm ℚ

/-- A geometric sum extended to negative indices. -/
def gap (n : ℚ) (s : ℤ) : ℚ := (n^s-1)/(n-1)

/-- The first digit has the lowest weight. The state is the preceding
height, and the last height must be nonnegative. -/
inductive Path (n r : ℚ) (e : ℕ) : ℤ → ℕ → ℚ → Prop
  | stop {s : ℤ} : 0 ≤ s → Path n r e s 0 0
  | pay {s t : ℤ} {k : ℕ} {a : ℚ} : t ≤ s+e → Path n r e t k a →
      Path n r e s (k+1) (gap n t+r*a)

variable {n r b a : ℚ} {s : ℤ} {e k : ℕ} {T C : Map}

/-- The normalized expansion and the contraction after e expansions. -/
structure Pair (T C : Map) (n r b : ℚ) (e : ℕ) : Prop where
  nz : n ≠ 0
  one : n ≠ 1
  live : r ≠ 0
  unit : (r-1)*b = 1
  expand : ∀ z : ℚ, T z = n*z+b
  divide : ∀ z : ℚ, (C*T^e : Map) z = z/r

private theorem gap_step (f : Pair T C n r b e) (t : ℤ) :
    gap n (t+1) = n*gap n t+1 := by
  unfold gap
  rw [zpow_add₀ f.nz, zpow_one]
  field_simp [sub_ne_zero.mpr f.one]
  ring

private theorem shift (f : Pair T C n r b e) (s : ℤ) (z : ℚ) :
    (T^s : Map) (z/r) = ((T^s : Map) z + gap n s)/r := by
  have step (i : ℤ) :
      (T^(i+1) : Map) (z/r) = ((T^(i+1) : Map) z + gap n (i+1))/r ↔
        (T^i : Map) (z/r) = ((T^i : Map) z + gap n i)/r := by
    rw [add_comm i, zpow_add, zpow_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      f.expand, f.expand, add_comm 1 i, gap_step f]
    rw [eq_div_iff f.live, eq_div_iff f.live]
    constructor
    · intro h
      exact mul_left_cancel₀ f.nz (by linear_combination h - f.unit)
    · intro h
      linear_combination n*h + f.unit
  induction s using Int.induction_on with
  | zero => simp [gap]
  | succ i ih => exact (step _).mpr ih
  | pred i ih => exact (step _).mp (by simpa using ih)

private theorem link (f : Pair T C n r b e) {t : ℤ} {j : ℕ}
    (count : (j : ℤ) = s+e-t) (z : ℚ) :
    (T^t : Map) ((C*T^j : Map) z) = ((T^s : Map) z + gap n t)/r := by
  have eq : C*T^j = C*T^e*T^(s-t) := by
    rw [mul_assoc, ← zpow_natCast T e, ← zpow_add, show (e:ℤ)+(s-t) = j by omega,
      zpow_natCast]
  rw [eq, Equiv.Perm.mul_apply, f.divide, shift f, ← Equiv.Perm.mul_apply,
    ← zpow_add, show t+(s-t) = s by omega]

/-- A signed starting height changes only the total expansion count. -/
theorem spellSigned (f : Pair T C n r b e) (p : Path n r e s k a) :
    ∃ m : ℕ, ∃ W, (m:ℤ) = k*e+s ∧ Spell T C m k W ∧
      ∀ z : ℚ, W z = ((T^s : Map) z + a)/r^k := by
  induction p with
  | @stop s good =>
    refine ⟨s.toNat, T^s.toNat, by simp [good], ?_, fun z => ?_⟩
    · simpa using (Spell.left : Spell T C 1 0 T).pow s.toNat
    · rw [← zpow_natCast, Int.toNat_of_nonneg good]
      simp
  | @pay s t k a bound _ ih =>
    obtain ⟨m,W,hm,word,act⟩ := ih
    let j := (s+e-t).toNat
    have hj : (j:ℤ) = s+e-t := Int.toNat_of_nonneg (by omega)
    have first : Spell T C j 1 (C*T^j) := by
      simpa using (Spell.right : Spell T C 0 1 C).mul ((Spell.left : Spell T C 1 0 T).pow j)
    refine ⟨m+j, W*(C*T^j), ?_, word.mul first, fun z => ?_⟩
    · push_cast
      rw [hm, hj]
      ring
    · rw [Equiv.Perm.mul_apply, act, link f hj, pow_succ]
      field_simp [f.live]
      ring

/-- An initial reserve is paid for by exactly that many extra expansions. -/
theorem spellFrom (f : Pair T C n r b e) {i : ℕ} (p : Path n r e i k a) :
    ∃ W, Spell T C (k*e+i) k W ∧ ∀ z : ℚ, W z = ((T^i : Map) z+a)/r^k := by
  obtain ⟨m,W,hm,word,act⟩ := spellSigned f p
  have eq : m = k*e+i := by exact_mod_cast hm
  exact ⟨W, eq ▸ word, by simpa using act⟩

/-- A settled path spells exactly its affine action, with prescribed
counts, even when intermediate heights are negative. -/
theorem spell (f : Pair T C n r b e) (p : Path n r e 0 k a) :
    ∃ W, Spell T C (k*e) k W ∧ ∀ z : ℚ, W z = (z+a)/r^k := by
  simpa using spellFrom f (i := 0) (by simpa using p : Path n r e (↑(0:ℕ)) k a)

end MatrixMortality.DigitDebt
