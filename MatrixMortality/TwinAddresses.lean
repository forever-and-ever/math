import MatrixMortality.DigitDebt

/-!
# Two addresses in a single affine word

One address uses powers of a, the other geometric sums. Read the
outermost translated letter first. The first height is at least
the initial reserve d and each following height can drop by one.
Subtracting d would give the actual count differences, which may
be negative. All exponents here are natural.
-/

namespace MatrixMortality.TwinAddresses

open PositiveBasis

local notation "Map" => Equiv.Perm ℚ

/-- Geometric sum through exponent h−1. -/
def digit (a : ℚ) (h : ℕ) : ℚ := (a^h-1)/(a-1)

/-- The binary coordinate when the first map is centred at zero. -/
def binary (a x : ℚ) : ℚ := (x+1)/(a-1)

/-- From previous height s, finish at height K after v translated letters.
The last two indices are the power sum and the geometric-sum address. -/
inductive Read (a : ℚ) (K : ℕ) : ℕ → ℕ → ℚ → ℚ → Prop where
  | stop {s : ℕ} : s ≤ K+1 → Read a K s 0 0 0
  | take {s h v : ℕ} {w y : ℚ} : s ≤ h+1 → Read a K h v w y →
      Read a K s (v+1) (a^h+2*w) (digit a h+2*y)

variable {a w y : ℚ} {s K v : ℕ} {A B : Map}

private theorem powers (f : ∀ x, A x = a*x) (j : ℕ) (x : ℚ) :
    (A^j : Map) x = a^j*x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, f, ih, mul_assoc]

private theorem word (live : a ≠ 0) (f : ∀ x, A x = a*x)
    (g : ∀ x, B x = 2/a*x+1) (r : Read a K s v w y) :
    ∃ u W, s+u = K+1+v ∧ Spell A B u v W ∧
      ∀ x : ℚ, a^s * W x = a * (w + 2^v * a^K * x) := by
  induction r with
  | @stop s paid =>
    let u := K+1-s
    have count : s+u = K+1 := Nat.add_sub_of_le paid
    refine ⟨u, A^u, count, ?_, fun x => ?_⟩
    · simpa using (Spell.left : Spell A B 1 0 A).pow u
    · rw [powers f, ← mul_assoc, ← pow_add, count, pow_succ']
      simp only [pow_zero, one_mul, zero_add, mul_assoc]
  | @take s h v w y paid _ ih =>
    obtain ⟨u,W,count,tail,act⟩ := ih
    let j := h+1-s
    have rise : s+j = h+1 := Nat.add_sub_of_le paid
    have head : Spell A B j 1 (A^j * B) := by
      simpa using ((Spell.left : Spell A B 1 0 A).pow j).mul Spell.right
    refine ⟨j+u, A^j * B * W, by omega, ?_, fun x => ?_⟩
    · simpa only [Nat.add_comm 1] using head.mul tail
    · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, powers f, g,
        ← mul_assoc, ← pow_add, rise, pow_succ, pow_succ]
      field_simp [live]
      linear_combination 2 * act x

private theorem offsets (one : a ≠ 1) (r : Read a K s v w y) :
    w = 2^v - 1 + (a-1)*y := by
  induction r with
  | stop _ => simp
  | @take s h v w y _ _ ih =>
    have addr : (a-1)*digit a h = a^h-1 :=
      mul_div_cancel₀ _ (sub_ne_zero.mpr one)
    rw [pow_succ]
    linear_combination 2 * ih - addr

/-- Both addresses work simultaneously. The reserve scales the first
target and makes an affine change to the second; the counts do not
depend on it. -/
theorem spell (live : a ≠ 0) (one : a ≠ 1) (f : ∀ x, A x = a*x)
    (g : ∀ x, B x = 2/a*x+1) {k d : ℕ} (r : Read a (k+d) (d+1) v w y) :
    ∃ W, Spell A B (k+v) v W ∧ ∀ x : ℚ,
      a^d * W x = w + 2^v * a^(k+d) * x ∧
      a^d * binary a (W x) - digit a d =
        y + 2^v * (a^(k+d) * binary a x - digit a (k+d)) := by
  obtain ⟨u,W,count,letters,act⟩ := word live f g r
  have total : u = k+v := by omega
  refine ⟨W, total ▸ letters, fun x => ?_⟩
  have scale : a^d * W x = w + 2^v * a^(k+d) * x :=
    mul_left_cancel₀ live (by rw [← mul_assoc, ← pow_succ', act])
  refine ⟨scale, ?_⟩
  unfold binary digit
  field_simp [sub_ne_zero.mpr one]
  linear_combination scale + offsets one r

section Stretch

variable {R : Type*} [CommRing R]

/-- After expanding the delayed terms, a column contributes a binary
coefficient minus the requested bit, and a weight in the odd ring. -/
structure Column (R : Type*) where
  /-- Chosen letter height. -/
  height : ℕ
  /-- Effective binary coefficient minus the input bit. -/
  error : ℤ
  /-- Power address summand before multiplication by its place value. -/
  weight : R

/-- Process a block, with input carry and residual odd address.
There is no condition on the final binary carry. -/
inductive Run (K : ℕ) : List (Column R) → ℕ → ℤ → R → Prop where
  | stop {s : ℕ} {c : ℤ} : s ≤ K+1 → Run K [] s c 0
  | next {z : Column R} {zs : List (Column R)} {s : ℕ} {c d : ℤ} {t : R} :
      s ≤ z.height+1 → c + z.error = 2*d → Run K zs z.height d t →
      Run K (z::zs) s c (z.weight + 2*t)

/-- The carry entering the first column after a prefix. -/
def carry (c : ℤ) (xs : List (Column R)) : ℤ :=
  xs.foldl (fun d z => (d+z.error)/2) c

variable {z : Column R} {xs ys : List (Column R)} {c : ℤ} {t : R}

private theorem fill (run : Run K ys z.height z.error t) (p : ℕ) :
    Run K (List.replicate p z ++ ys) z.height z.error
      ((2^p-1)*z.weight + 2^p*t) := by
  induction p with
  | zero => simpa using run
  | succ p ih =>
    rw [List.replicate_succ, List.cons_append,
      show (2^(p+1)-1)*z.weight + 2^(p+1)*t =
        z.weight + 2*((2^p-1)*z.weight + 2^p*t) by ring]
    exact .next (Nat.le_succ _) (by omega) ih

/-- Duplicate a stationary column through a whole period of two.
This preserves the height constraints, binary carries and odd address.
Apply at both copies of a paired position, the later one first. -/
theorem stretch {p : ℕ} (period : (2 : R)^p = 1)
    (run : Run K (xs ++ z::ys) s c t) (still : carry c xs = z.error) :
    Run K (xs ++ z :: (List.replicate p z ++ ys)) s c t := by
  induction xs generalizing s c t with
  | nil =>
    have start : c = z.error := still
    cases run with
    | @next _ _ _ _ d _ down paid tail =>
      have fixed : d = z.error := by omega
      have extra := fill (z := z) (fixed ▸ tail) p
      exact .next down paid (fixed.symm ▸ (by simpa only [period, sub_self, zero_mul,
        one_mul, zero_add] using extra))
  | cons a xs ih =>
    cases run with
    | @next _ _ _ _ d _ down paid tail =>
      have same : (c+a.error)/2 = d := by omega
      have rest : carry d xs = z.error := by
        simpa only [carry, List.foldl_cons, same] using still
      exact .next down paid (ih tail rest)

end Stretch

end MatrixMortality.TwinAddresses
