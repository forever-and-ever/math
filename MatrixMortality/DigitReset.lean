import MatrixMortality.DigitPack

/-!
# From pairs of digit addresses to intervals

Write a block from least significant to most significant. A pair
of blocks with prescribed difference lets one extend a common
translation to one more carry. Synchronizing finitely many carries
then fills a positive fraction of every longer address space.
-/

namespace MatrixMortality.DigitWindow

/-- The integer offset of an n-digit word in base v. -/
inductive Block (v : ℕ) (D : ℤ → Prop) : ℕ → ℤ → Prop
  | nil : Block v D 0 0
  | cons {n : ℕ} {a d : ℤ} : D d → Block v D n a → Block v D (n+1) (d+v*a)

/-- Bounded representatives of every residue. -/
def Full (v : ℕ) (D : ℤ → Prop) (B : ℤ) : Prop :=
  ∀ t : ℤ, ∃ d k : ℤ, D d ∧ |d| ≤ B ∧ t = d+v*k

/-- Any prescribed difference occurs between two words of equal length. -/
def Differences (v : ℕ) (D : ℤ → Prop) : Prop :=
  ∀ z : ℤ, ∃ n a, Block v D n a ∧ Block v D n (a+z)

variable {v n k : ℕ} {D : ℤ → Prop} {B a b : ℤ}

private theorem Block.append (p : Block v D n a) (q : Block v D k b) :
    Block v D (n+k) (a+v^n*b) := by
  induction p with
  | nil => simpa using q
  | @cons i x d hd _ ih =>
    rw [Nat.succ_add, pow_succ, show d+v*x+(v:ℤ)^i*v*b = d+v*(x+v^i*b) by ring]
    exact .cons hd ih

private theorem Block.read (vp : 0 < v) (p : Block v D n a) (x : ℚ) :
    Write v D x n ((x+a)/v^n) := by
  induction p generalizing x with
  | nil => simpa using (Write.empty : Write v D x 0 x)
  | @cons i t d hd _ ih =>
    have path := ih ((x+d)/v)
    convert Write.before hd path using 1
    push_cast
    rw [pow_succ]
    field_simp
    ring

private theorem representative (wide : 1 < v) (bp : 0 ≤ B) (full : Full v D B) (n : ℕ) (t : ℤ) :
    ∃ a m : ℤ, Block v D n a ∧ t = a+v^n*m ∧ |a| ≤ ((v:ℤ)^n-1)*B := by
  induction n generalizing t with
  | zero => exact ⟨0, t, .nil, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨d, k, hd, bound, eq⟩ := full t
    obtain ⟨a, m, ha, rep, small⟩ := ih k
    have enough : B ≤ (v-1:ℤ)*B :=
      le_mul_of_one_le_left bp (by omega)
    refine ⟨_, m, Block.cons hd ha, ?_, ?_⟩
    · rw [eq, rep, pow_succ]
      ring
    · calc
        |d+v*a| ≤ |d| + |(v:ℤ)*a| := abs_add_le _ _
        _ ≤ ((v:ℤ)^(n+1)-1)*B := by
          rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _), pow_succ]
          linarith only [bound, enough, mul_le_mul_of_nonneg_left small (Int.natCast_nonneg v)]

/-- A common translate of an arbitrary finite set occurs at one length. -/
theorem reset (wide : 1 < v) (bp : 0 ≤ B) (full : Full v D B)
    (diff : Differences v D) (S : Finset ℤ) :
    ∃ n c, ∀ t ∈ S, Block v D n (c+t) := by
  let W : Unit → Unit → ℕ → ℤ → Prop := fun _ _ => Block v D
  have sys : DigitPack.System v W (fun _ _ => True) := by
    refine ⟨fun {_ _ _ _ _ _ _} p q => Block.append p q, ?_, ?_⟩
    · intro _ n t _
      obtain ⟨a,m,h,eq,_⟩ := representative wide bp full n t
      exact ⟨(),a,m,h,eq⟩
    · intro _ _ t
      obtain ⟨n,a,u,w⟩ := diff t
      exact ⟨n,(),a,u,w⟩
  obtain ⟨n, _, c, _, pack⟩ := DigitPack.pack (L := 0) sys (by simp) ()
    (S.image fun t => ((),t)) (by simp)
  refine ⟨n, c, fun t ht => ?_⟩
  simpa [W, add_comm] using pack ((),t) (Finset.mem_image.mpr ⟨t,ht,rfl⟩)

private theorem carry (wide : 1 < v) (bp : 0 ≤ B) (full : Full v D B)
    {c : ℤ} (pack : ∀ t ∈ Finset.Icc (-B) (B+1), Block v D k (c+t))
    (lo : c*(v:ℤ)^n < a) (hi : a < (c+1)*v^n) :
    Block v D (n+k) a := by
  obtain ⟨t, m, ht, eq, bound⟩ := representative wide bp full n (a-c*v^n)
  have pos : 0 < (v:ℤ)^n := by positivity
  have left : -B ≤ m := le_of_mul_le_mul_left (a := (v:ℤ)^n)
    (by linarith only [lo, eq, (abs_le.mp bound).2, bp]) pos
  have right : m ≤ B+1 := le_of_mul_le_mul_left (a := (v:ℤ)^n)
    (by linarith only [hi, eq, (abs_le.mp bound).1, bp]) pos
  rw [show a = t+v^n*(c+m) by linarith only [eq]]
  exact ht.append (pack m (Finset.mem_Icc.mpr ⟨left, right⟩))

/-- A bounded complete residue set and the difference property give
a fixed open interval at every sufficiently large scale. -/
theorem interval (wide : 1 < v) (bp : 0 ≤ B) (full : Full v D B)
    (diff : Differences v D) : ∃ l h N, l < h ∧ Solid v D l h N := by
  obtain ⟨k, c, pack⟩ := reset wide bp full diff (Finset.Icc (-B) (B+1))
  have pos : 0 < (v:ℚ)^k := by positivity
  refine ⟨c/(v:ℚ)^k, (c+1)/(v:ℚ)^k, k, div_lt_div_of_pos_right (by linarith) pos, ?_⟩
  intro j hj x y a eq lo hi
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [pow_add, mul_right_comm, mul_div_cancel₀ _ pos.ne'] at lo hi
  have block := carry (a := a) (n := n) wide bp full pack
    (by exact_mod_cast lo) (by exact_mod_cast hi)
  rw [add_comm n] at block
  have dest : (x+a)/(v:ℚ)^(k+n) = y := by
    rw [div_eq_iff (by positivity), ← eq]
    ring
  exact dest ▸ block.read (by omega) x

end MatrixMortality.DigitWindow
