import MatrixMortality.RationalBlockFused

/-! # A short interval of pulse counts represents at most two distinct blocks -/

namespace MatrixMortality.RationalBlock.PowerWord

private def blend (a c : ℕ) (x y : List TagLetter) : List ℕ :=
  List.zipWith (fun l r => a * digit l + c * digit r) x y

private theorem blend_value (b a c : ℕ) (x y : List TagLetter) (size : x.length = y.length) :
    value (radix b) (blend a c x y) = a * letterValue b x + c * letterValue b y := by
  induction x generalizing y with
  | nil =>
    have hy : y = [] := List.length_eq_zero_iff.mp size.symm
    simp [hy, blend, value, letterValue]
  | cons l ls ih =>
    cases y with
    | nil => simp at size
    | cons r rs =>
      have h := ih rs (by simpa using size)
      simp only [blend] at h
      simp [blend, value, letterValue, h, List.map_cons]
      ring

private theorem blend_forces_middle (a c : ℕ) (ha : 0 < a) (hc : 0 < c)
    (x y z : List TagLetter) (sizes : x.length = z.length)
    (eqn : blend a c x z = y.map (fun l => (a+c) * digit l)) : x = y := by
  induction x generalizing y z with
  | nil =>
    cases y with
    | nil => rfl
    | cons _ _ => simp [blend] at eqn
  | cons l ls ih =>
    cases z with
    | nil => simp at sizes
    | cons r rs =>
      cases y with
      | nil => simp [blend] at eqn
      | cons m ms =>
        obtain ⟨first, rest⟩ := List.cons.inj eqn
        have letter : l = m := by
          cases l <;> cases m <;> cases r <;> simp [digit, Nat.mul_two] at first ⊢ <;> omega
        rw [letter, ih ms rs (by simpa using sizes) rest]

/-- If three distinct pulse counts match three block digits, the extreme
counts differ by at least half the radix numerator. This bound uses only
binary letters and remains true for arbitrary affine digit offset/spacing. -/
theorem three_counts_separated (b offset : ℕ) (spacing : ℕ+) (i j k : ℕ)
    (x y z : Stroke TagLetter (b+1)) (ij : i < j) (jk : j < k)
    (left : full b x = offset + spacing*i) (mid : full b y = offset + spacing*j)
    (right : full b z = offset + spacing*k) : num b ≤ 2*(k-i) := by
  by_contra! small
  let a := k-j
  let c := j-i
  have ha : 0 < a := Nat.sub_pos_of_lt jk
  have hc : 0 < c := Nat.sub_pos_of_lt ij
  have ac : a+c = k-i := by dsimp [a,c]; omega
  have weighted : a * full b x + c * full b z = (a+c) * full b y := by
    rw [left, mid, right]
    have ai : a+j = k := Nat.sub_add_cancel jk.le
    have ci : c+i = j := Nat.sub_add_cancel ij.le
    rw [← ai, ← ci]
    ring
  let lows := blend a c x.letters z.letters
  let highs := blend a c y.letters y.letters
  have height : highs = y.letters.map (fun l => (a+c)*digit l) := by
    simp [highs, blend, List.zipWith_self, Nat.add_mul]
  have eqn : value (radix b) lows = value (radix b) highs := by
    rw [blend_value b a c _ _ (by simp), blend_value b a c _ _ rfl]
    have sc : (0 : ℚ) < scale b := by exact_mod_cast pow_pos (den_pos b) b
    have wq : (a : ℚ)*full b x + c*full b z = (a+c)*full b y := by exact_mod_cast weighted
    simp only [full_eq] at wq
    exact mul_left_cancel₀ sc.ne' (by linear_combination wq)
  have bound (d : ℕ) (hd : d ∈ highs) : d < num b ∧ d < den b := by
    rw [height] at hd
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hd
    have hden := den_eq b
    cases l <;> simp [digit, ac, Nat.mul_two] <;> omega
  have recover := isolated (lt_of_lt_of_le (by decide) (num_large b)) (den_pos b)
    (coprime_base b) bound eqn
  have equal : lows = highs := by
    refine List.ext_getElem (by simp [lows, highs, blend]) (fun t hlow hhigh => ?_)
    have matched := recover t
    rwa [List.getD_eq_getElem _ _ hlow, List.getD_eq_getElem _ _ hhigh] at matched
  have words := blend_forces_middle a c ha hc x.letters y.letters z.letters (by simp)
    (equal.trans height)
  have same : full b x = full b y :=
    congrArg (fun l : List TagLetter => block b (l.map digit)) words
  rw [left, mid] at same
  have lt := Nat.mul_lt_mul_of_pos_left ij spacing.pos
  omega

end MatrixMortality.RationalBlock.PowerWord
