import Mathlib.RingTheory.Coprime.Lemmas
import MatrixMortality.DigitReset

/-!
# Resetting carries in a rational radix

An n-letter block acts by z ↦ (aⁿz − x)/bⁿ. To merge two incoming
carries one needs a difference multiplied by bⁿ. A common reset
then produces an arithmetic progression with fixed step bⁿ.
-/

namespace MatrixMortality.RationalReset

/-- Integer offset, with the low digit modulo a on the left. -/
inductive Block (a b : ℤ) (D : ℤ → Prop) : ℕ → ℤ → Prop
  | nil : Block a b D 0 0
  | cons {n : ℕ} {x d : ℤ} : D d → Block a b D n x → Block a b D (n+1) (a*x+b^n*d)

/-- Each residue modulo the numerator has a digit. -/
structure Alphabet (a b : ℤ) (D : ℤ → Prop) (B : ℤ) : Prop where
  pos : 0 < b
  grow : b < a
  cop : IsCoprime a b
  bound : 0 ≤ B
  full : ∀ z : ℤ, ∃ d k : ℤ, D d ∧ |d| ≤ B ∧ z = d + a*k

/-- The two words putting an incoming carry at zero. -/
def Differences (a b : ℤ) (D : ℤ → Prop) : Prop :=
  ∀ c : ℤ, ∃ n x, Block a b D n x ∧ Block a b D n (x+b^n*c)

variable {a b B x y : ℤ} {n m : ℕ} {D : ℤ → Prop}

theorem Block.join (p : Block a b D n x) (q : Block a b D m y) :
    Block a b D (n+m) (a^n*y+b^m*x) := by
  induction p with
  | nil => simpa using q
  | @cons i u d hd _ ih =>
    rw [Nat.succ_add, pow_succ, show a^i*a*y+b^m*(a*u+b^i*d) =
      a*(a^i*y+b^m*u)+b^(i+m)*d by rw [pow_add]; ring]
    exact .cons hd ih

private theorem representative (alph : Alphabet a b D B) (n : ℕ) (t : ℤ) :
    ∃ x k, Block a b D n x ∧ t = x+a^n*k ∧ |x| ≤ (a^n-b^n)*B := by
  induction n generalizing t with
  | zero => exact ⟨0, t, .nil, by simp, by simp⟩
  | succ i ih =>
    obtain ⟨r,s,h⟩ : IsCoprime a (b^i) := alph.cop.pow_right
    obtain ⟨d,l,hd,db,rem⟩ := alph.full (s*t)
    obtain ⟨u,k,p,rep,ub⟩ := ih (r*t+b^i*l)
    have bp : 0 ≤ b^i := pow_nonneg alph.pos.le _
    have ap := alph.pos.trans alph.grow
    refine ⟨_, k, Block.cons hd p, ?_, ?_⟩
    · rw [pow_succ]
      linear_combination a*rep + b^i*rem - t*h
    · calc
        |a*u+b^i*d| ≤ |a*u| + |b^i*d| := abs_add_le _ _
        _ ≤ a*((a^i-b^i)*B) + b^i*B := by
          rw [abs_mul, abs_mul, abs_of_pos ap, abs_of_nonneg bp]
          exact add_le_add (mul_le_mul_of_nonneg_left ub ap.le)
            (mul_le_mul_of_nonneg_left db bp)
        _ ≤ (a^(i+1)-b^(i+1))*B := by
          rw [pow_succ, pow_succ]
          have diff : 0 ≤ a-b-1 := by have := alph.grow; omega
          linarith only [mul_nonneg (mul_nonneg bp diff) alph.bound]

/-- A single word clears every carry in a prescribed finite set. -/
theorem reset (alph : Alphabet a b D B) (diff : Differences a b D) (S : Finset ℤ) :
    ∃ n x, ∀ t ∈ S, Block a b D n (x+b^n*t) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,0,by simp⟩
  | insert t S _ ih =>
    obtain ⟨m,x,pack⟩ := ih
    obtain ⟨u,w,low,eq,_⟩ := representative alph m (x+b^m*t)
    obtain ⟨n,y,left,right⟩ := diff w
    refine ⟨m+n, a^m*y+b^n*x, fun s hs => ?_⟩
    rcases Finset.mem_insert.mp hs with rfl | old
    · rw [show a^m*y+b^n*x+b^(m+n)*s = a^m*(y+b^n*w)+b^n*u by
        rw [pow_add]
        linear_combination b^n*eq]
      exact low.join right
    · rw [show a^m*y+b^n*x+b^(m+n)*s = a^m*y+b^n*(x+b^m*s) by rw [pow_add]; ring]
      exact (pack s old).join left

/-- At every greater length the offsets fill a progression of the
full numerator scale, with a step independent of the length. -/
theorem strip (alph : Alphabet a b D B) (diff : Differences a b D) :
    ∃ n x, ∀ (m : ℕ) (t : ℤ), 0 ≤ t → t < a^m →
      Block a b D (m+n) (a^m*x+b^n*t) := by
  obtain ⟨n,x,pack⟩ := reset alph diff (Finset.Icc (-(B+1)) (B+1))
  refine ⟨n,x,fun m t lo hi => ?_⟩
  obtain ⟨u,w,low,eq,bound⟩ := representative alph m t
  have ap : 0 < a^m := pow_pos (alph.pos.trans alph.grow) _
  have small : |w| ≤ B+1 := by
    refine le_of_mul_le_mul_left ?_ ap
    calc
      a^m*|w| = |t-u| := by rw [eq, add_sub_cancel_left, abs_mul, abs_of_pos ap]
      _ ≤ |t|+|u| := abs_sub _ _
      _ ≤ a^m*(B+1) := by
        rw [abs_of_nonneg lo]
        linarith only [hi, bound, mul_nonneg (pow_nonneg alph.pos.le m) alph.bound]
  rw [show a^m*x+b^n*t = a^m*(x+b^n*w)+b^n*u by rw [eq]; ring]
  exact low.join (pack w (Finset.mem_Icc.mpr (abs_le.mp small)))

variable {G : Type*} [Group G] {u v : G} {p q : ℕ}

private theorem recover (cop : p.Coprime q) (hp : u^p = v^p) (hq : u^q = v^q) : u = v := by
  have h := Nat.gcd_eq_gcd_ab p q
  rw [cop.gcd_eq_one, Nat.cast_one] at h
  calc
    u = u ^ ((p:ℤ) * p.gcdA q + (q:ℤ) * p.gcdB q) := by rw [← h, zpow_one]
    _ = v ^ ((p:ℤ) * p.gcdA q + (q:ℤ) * p.gcdB q) := by
      rw [zpow_add, zpow_add, zpow_mul, zpow_mul, zpow_mul, zpow_mul,
        zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast, hp, hq]
    _ = v := by rw [← h, zpow_one]

/-- In a finite set of minima, at most one p-th root can have its
q-th power back in the set. Two branches would force pairs first
coinciding under arbitrarily late iterations of the p-th power. -/
theorem uniqueRoot {S : Set G} (finite : S.Finite) (cop : p.Coprime q)
    (step : ∀ x ∈ S, ∃ z : G, z^p = x ∧ z^q ∈ S)
    (same : u^p = v^p) (hu : u^q ∈ S) (hv : v^q ∈ S) : u = v := by
  by_contra apart
  have depth (k : ℕ) : ∃ x y : S, (x:G)^(p^k) ≠ (y:G)^(p^k) ∧
      (x:G)^(p^(k+1)) = (y:G)^(p^(k+1)) := by
    induction k with
    | zero =>
      refine ⟨⟨_,hu⟩, ⟨_,hv⟩, ?_, ?_⟩
      · simpa only [pow_zero, pow_one] using mt (recover cop same) apart
      · change (u^q)^(p^1) = (v^q)^(p^1)
        rw [pow_one, pow_right_comm, pow_right_comm v, same]
    | succ k ih =>
      obtain ⟨x,y,ne,eq⟩ := ih
      obtain ⟨r,hr,sr⟩ := step x x.property
      obtain ⟨s,hs,ss⟩ := step y y.property
      refine ⟨⟨_,sr⟩, ⟨_,ss⟩, ?_, ?_⟩
      · intro agree
        have collision : (x:G)^(p^k) = (y:G)^(p^k) := by
          refine recover cop ?_ ?_
          · rw [← pow_mul, ← pow_mul, ← pow_succ]
            exact eq
          · change (r^q)^(p^(k+1)) = (s^q)^(p^(k+1)) at agree
            simpa only [pow_succ', pow_mul, pow_right_comm r q p, pow_right_comm s q p,
              hr, hs, pow_right_comm (x:G) q, pow_right_comm (y:G) q] using agree
        exact ne collision
      · change (r^q)^(p^(k+1+1)) = (s^q)^(p^(k+1+1))
        rw [pow_succ' p (k+1), pow_mul, pow_mul, pow_right_comm r q p,
          pow_right_comm s q p, hr, hs, pow_right_comm (x:G), pow_right_comm (y:G), eq]
  choose x y h using depth
  have distinct {i j : ℕ} (lt : i < j) (eq : (x i, y i) = (x j, y j)) : False := by
    obtain ⟨ex,ey⟩ := Prod.mk.inj eq
    obtain ⟨m,hm⟩ := pow_dvd_pow p lt
    exact (h j).1 (by rw [← ex, ← ey, hm, pow_mul, pow_mul, (h i).2])
  let := finite.to_subtype
  obtain ⟨i,j,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k => (x k, y k))
  exact (lt_or_gt_of_ne ne).elim (fun lt => distinct lt eq) (fun lt => distinct lt eq.symm)

end MatrixMortality.RationalReset
