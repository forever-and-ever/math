import MatrixMortality.TransitSigns

/-!
# Two laps of a reciprocal cycle

One large prime per coordinate. The other factors and the low prime
residues repeat halfway around. Reciprocity determines the last
quadratic character even though all the primes can be distinct.

Astra 6.3, elicited by @eternalism_4eva.
-/

namespace MatrixMortality.PolynomialCycles

open scoped NumberTheorySymbols

section Reciprocity

variable {α : Type*} [Fintype α]

/-- The forward and backward edge products agree. The permutation may
even consist of several cycles. -/
private theorem edges (σ : Equiv.Perm (α × Bool)) (p : α × Bool → ℕ)
    (odd : ∀ i, Odd (p i))
    (low : ∀ a, p (a,true) % 4 = p (a,false) % 4)
    (next : ∀ a, p (σ (a,true)) % 4 = p (σ (a,false)) % 4) :
    ∏ i, J(p (σ i) | p i) = ∏ i, J(p (σ.symm i) | p i) := by
  calc
    _ = ∏ i, J(p i | p (σ i)) := by
      rw [Fintype.prod_prod_type, Fintype.prod_prod_type (fun i => J(p i | p (σ i)))]
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [Fintype.prod_bool, Fintype.prod_bool]
      exact Transit.pairedSwap (odd _) (odd _) (odd _) (odd _) (next a) (low a)
    _ = _ := by
      simpa only [Equiv.symm_apply_apply] using
        Equiv.prod_comp σ (fun i => J(p (σ.symm i) | p i))

/-- The fixed parts of the arguments only need to agree in character. -/
private theorem vertices (p : α × Bool → ℕ) (c : α × Bool → ℤ)
    (odd : ∀ i, Odd (p i)) (same : ∀ a, c (a,true) = c (a,false))
    (slot : ∀ a, p (a,true) % (4 * (c (a,false)).natAbs) =
      p (a,false) % (4 * (c (a,false)).natAbs)) :
    ∏ i, J(c i | p i) = (∏ a, J(c (a,false) | p (a,false))) ^ 2 := by
  rw [Fintype.prod_prod_type, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Fintype.prod_bool, same a, jacobiSym.mod_right _ (odd (a,true)),
    jacobiSym.mod_right _ (odd (a,false)), slot a, sq]

/-- In a doubled row every symbol but one is supplied by the adjacent
divisibilities. The remaining argument must still be a unit. -/
theorem closingSign (σ : Equiv.Perm (α × Bool)) (p : α × Bool → ℕ)
    (c : α × Bool → ℤ) (last : α × Bool)
    (odd : ∀ i, Odd (p i))
    (low : ∀ a, p (a,true) % 4 = p (a,false) % 4)
    (next : ∀ a, p (σ (a,true)) % 4 = p (σ (a,false)) % 4)
    (same : ∀ a, c (a,true) = c (a,false))
    (slot : ∀ a, p (a,true) % (4 * (c (a,false)).natAbs) =
      p (a,false) % (4 * (c (a,false)).natAbs))
    (unit : IsCoprime (c last * p (σ last) * p (σ.symm last)) (p last : ℤ))
    (rest : ∀ i, i ≠ last → J(c i * p (σ i) * p (σ.symm i) | p i) = 1) :
    J(c last * p (σ last) * p (σ.symm last) | p last) = 1 := by
  have pair := edges σ p odd low next
  have square := vertices p c odd same slot
  have sign : 0 ≤ J(c last * p (σ last) * p (σ.symm last) | p last) := by
    rw [← Fintype.prod_eq_single last rest]
    simp only [jacobiSym.mul_left, Finset.prod_mul_distrib, pair, square, mul_assoc]
    exact mul_nonneg (sq_nonneg _) (mul_self_nonneg _)
  rcases jacobiSym.eq_one_or_neg_one (Int.isCoprime_iff_gcd_eq_one.mp unit) with pos | neg
  · exact pos
  · omega

end Reciprocity

section Return

variable {s h m r a b c x y : ℤ} {k : ℕ}

/-- One legal quotient for three successive entries. -/
def Gap (s h m a b c : ℤ) : Prop :=
  ∃ i : ℕ, (h + s*i)*b - m*a = c

/-- Split the quotient test between the step primes and one fresh prime. -/
theorem Gap.ofSplit {u p : ℤ} (hs : 0 < s) (hb : 0 < b) (shape : b = u*p)
    (free : IsCoprime (s*u) p) (size : h*b ≤ m*a + c)
    (low : s*u ∣ m*a + c - h*b) (high : p ∣ m*a + c) :
    Gap s h m a b c := by
  have dp : p ∣ b := shape ▸ dvd_mul_left p u
  have div := free.mul_dvd low (dvd_sub high (dvd_mul_of_dvd_right dp h))
  have whole : s*b ∣ m*a + c - h*b := by
    simpa only [mul_assoc s u p, ← shape] using div
  obtain ⟨i,hi⟩ := whole
  have nn := Int.nonneg_of_mul_nonneg_right (hi ▸ sub_nonneg.mpr size : 0 ≤ s*b*i)
    (mul_pos hs hb)
  exact ⟨i.toNat, by rw [Int.toNat_of_nonneg nn]; linear_combination -hi⟩

/-- A chain from one odd index to another, counting pairs of turns.
The actual shift is r*h. Even quotients use h, then scale by r. -/
inductive Chain (s h r m : ℤ) : ℕ → ℤ → ℤ → ℤ → ℤ → Prop
  | start (a b : ℤ) : Chain s h r m 0 a b a b
  | pair {k : ℕ} {a b x y z t : ℤ} : Chain s h r m k a b x y →
      Gap s h m x y z → Gap s (r*h) m y z t → Chain s h r m (k+1) a b z t

/-- Unnormalized action of the two original matrices, rightmost first. -/
def run (s H N : ℤ) (v : ℤ × ℤ) : List Bool → ℤ × ℤ
  | [] => v
  | false :: w => let (a,b) := run s H N v w; (a + s*b,b)
  | true :: w => let (a,b) := run s H N v w; (H*a - N*b,a)

private def block (i : ℕ) (w : List Bool) := List.replicate i false ++ true :: w

private theorem raw (s H N : ℤ) (v : ℤ × ℤ) (i : ℕ) (w : List Bool) :
    let d := run s H N v w
    run s H N v (block i w) = ((H+s*i)*d.1-N*d.2,d.1) := by
  induction i with
  | zero => simp [run, block]
  | succ i ih =>
    have eq : block (i+1) w = false :: block i w := by simp [block, List.replicate_succ]
    rw [eq]
    simp only [run, ih, Nat.cast_add, Nat.cast_one]
    exact Prod.ext (by dsimp; ring) rfl

/-- Each pair contributes exactly r to the scale on raw columns. -/
theorem Chain.spell (hr : 0 < r) (row : Chain s h r m k a b x y) :
    ∃ w, w.count true = 2*k ∧ run s (r*h) (r*m) (b,a) w = (r^k*y,r^k*x) := by
  induction row with
  | start a b => exact ⟨[], by simp, by simp [run]⟩
  | @pair k a b x y z t _ even odd ih =>
    obtain ⟨w,length,hit⟩ := ih
    obtain ⟨i,hi⟩ := even
    obtain ⟨j,hj⟩ := odd
    refine ⟨block j (block (r.toNat*i) w), ?_, ?_⟩
    · simp [block, List.count_replicate, length]
      omega
    · have middle : run s (r*h) (r*m) (b,a) (block (r.toNat*i) w) = (r^(k+1)*z,r^k*y) := by
        simp only [raw, hit, Nat.cast_mul, Int.toNat_of_nonneg hr.le]
        exact Prod.ext (by dsimp; rw [← hi]; ring) rfl
      simp only [raw, middle]
      exact Prod.ext (by dsimp; rw [← hj]; ring) rfl

/-- The prefix starts at infinity; the second word fixes the exact
column (b,a) up to the indicated scale. -/
theorem returnWords {l : ℕ} (hr : 0 < r) (first : Gap s (r*h) m 0 1 c)
    (entry : Chain s h r m l 1 c a b) (cycle : Chain s h r m k a b a b) :
    ∃ v w, run s (r*h) (r*m) (1,0) v = (r^l*b,r^l*a) ∧
      w.count true = 2*k ∧ run s (r*h) (r*m) (b,a) w = (r^k*b,r^k*a) := by
  obtain ⟨i,hi⟩ := first
  obtain ⟨v,_,hv⟩ := entry.spell hr
  obtain ⟨w,len,hw⟩ := cycle.spell hr
  have start : run s (r*h) (r*m) (1,0) (block i []) = (c,1) := by
    simp only [raw, run]
    exact Prod.ext (by simpa using hi) rfl
  have enter (z : List Bool) :
      run s (r*h) (r*m) (1,0) (z ++ block i []) = run s (r*h) (r*m) (c,1) z := by
    induction z with
    | nil => exact start
    | cons letter z ih => cases letter <;> simp only [List.cons_append, run, ih]
  exact ⟨v ++ block i [], w, (enter v).trans hv, len, hw⟩

end Return

end MatrixMortality.PolynomialCycles
