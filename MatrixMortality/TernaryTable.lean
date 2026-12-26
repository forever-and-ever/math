import Mathlib.RingTheory.Coprime.Lemmas
import MatrixMortality.TernaryDebt

/-!
# From a finite ternary reserve table to exact positive words

The lookup is at height d x. A reader with more credit raises
the next height by the surplus. Above the cap, reduce by six and
replace the next residue. It need only agree at the precision
deciding membership, not at the precision deciding its cost.
-/

namespace MatrixMortality.TernaryDebt

open DigitWindow DigitDebt PositiveBasis

/-- The transition at x chooses a new height k. Its increment
k − d x can be negative. -/
structure Table (n r : ℤ) (ν L D : ℕ) (valid : ℤ → Prop) (d : ℤ → ℕ) : Prop where
  low : ∀ {x y}, x ≡ y [ZMOD r^ν] → valid x → valid y
  cost : ∀ {x y}, x ≡ y [ZMOD r^L] → valid x → valid y ∧ d y = d x
  bound : ∀ x, valid x → d x ≤ D
  move : ∀ x, valid x → ∃ (k : ℕ) (y : ℤ), k ≤ d x + 2 ∧ valid y ∧ d y ≤ k ∧
    n^k * (1+r*y) ≡ n^(d x)*x [ZMOD r^(L+1)]

variable {n r x t : ℤ} {ν L D : ℕ} {i : Level D} {valid : ℤ → Prop} {d : ℤ → ℕ}

private theorem turn (base : r = 3 ∨ r = -3) (depth : 0 < ν)
    (delay : r^ν ∣ n+1) : r^(ν+1) ∣ n^6-1 := by
  have first : r^ν ∣ n^2-1 := by
    rw [show n^2-1 = (n+1)*(n-1) by ring]
    exact dvd_mul_of_dvd_left delay _
  have second : r ∣ n^4+n^2+1 := by
    have unit := (dvd_pow_self r depth.ne').trans first
    have three : r ∣ 3 := by rcases base with h | h <;> simp [h]
    rw [show n^4+n^2+1 = (n^2-1)*(n^2+2)+3 by ring]
    exact dvd_add (dvd_mul_of_dvd_left unit _) three
  rw [pow_succ, show n^6-1 = (n^2-1)*(n^4+n^2+1) by ring]
  exact mul_dvd_mul first second

private theorem advance (tab : Table n r ν L D valid d) (six : r^(ν+1) ∣ n^6-1)
    (i : Level D) (good : valid x) (enough : d x ≤ i.val) :
    ∃ (j : Level D) (y : ℤ), j.val ≤ i.val+2 ∧ valid y ∧ d y ≤ j.val ∧
      n^j.val*(1+r*y) ≡ n^i.val*x [ZMOD r^(L+1)] := by
  obtain ⟨k,y,step,ok,paid,hit⟩ := tab.move x good
  let h := i.val - d x + k
  have lift : n^h*(1+r*y) ≡ n^i.val*x [ZMOD r^(L+1)] := by
    have up := hit.mul_left (n^(i.val-d x))
    simpa only [← mul_assoc, ← pow_add, Nat.sub_add_cancel enough] using up
  by_cases high : h < D+6
  · exact ⟨⟨h, high⟩, y, by change h ≤ _; unfold h; omega, ok,
      paid.trans (Nat.le_add_left _ _), lift⟩
  obtain ⟨a, eq⟩ := six
  let z := y+r^ν*a*(1+r*y)
  have same : y ≡ z [ZMOD r^ν] := Int.modEq_iff_add_fac.mpr
    ⟨a*(1+r*y), by unfold z; ring⟩
  have inside := tab.low same ok
  have hi : h ≤ i.val+2 := by unfold h; omega
  refine ⟨⟨h-6, by omega⟩, z, ?_, inside, (tab.bound z inside).trans ?_, ?_⟩
  · change h-6 ≤ _
    omega
  · change D ≤ h-6
    omega
  · change n^(h-6)*(1+r*z) ≡ _ [ZMOD _]
    have scaled : 1+r*z = n^6*(1+r*y) := by
      unfold z
      rw [pow_succ] at eq
      linear_combination -(1+r*y)*eq
    rw [scaled, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega : 6 ≤ h)]
    exact lift

private theorem extra (k : ℕ) {q u : ℤ} (unit : IsCoprime q r) (eq : q*x ≡ u [ZMOD r^L]) :
    ∃ z, x ≡ z [ZMOD r^L] ∧ q*z ≡ u [ZMOD r^(L+k)] := by
  obtain ⟨a,b,id⟩ := (unit.pow_right : IsCoprime q (r^k))
  obtain ⟨s, hs⟩ := Int.modEq_iff_add_fac.mp eq
  refine ⟨x+r^L*(s*a), Int.modEq_iff_add_fac.mpr ⟨_,rfl⟩,
    Int.modEq_iff_add_fac.mpr ⟨s*b, ?_⟩⟩
  rw [hs, pow_add]
  linear_combination -r^L*s*id

private def address (n r : ℤ) (D : ℕ) (t : ℤ) : ℤ :=
  n^D+(1-r)*(n-1)*t

private def Funded (n r : ℤ) (L D : ℕ) (valid : ℤ → Prop) (d : ℤ → ℕ)
    (i : Level D) (t : ℤ) : Prop :=
  ∃ x, valid x ∧ d x ≤ i.val ∧ n^i.val*(1-r)*x ≡ address n r D t [ZMOD r^L]

private theorem shift (c : ℤ) (ok : Funded n r L D valid d i t) :
    Funded n r L D valid d i (t+r^L*c) := by
  obtain ⟨x, hx, money, eq⟩ := ok
  refine ⟨x, hx, money, eq.trans (Int.modEq_iff_add_fac.mpr ⟨(1-r)*(n-1)*c, ?_⟩)⟩
  unfold address
  ring

private theorem peel {j : Level D} {y : ℤ} (nz : r ≠ 0)
    (unit : IsCoprime r ((1-r)*(n-1)))
    (hit : n^j.val*(1-r)*(1+r*y) ≡ address n r D t [ZMOD r^(L+1)]) :
    ∃ w, t = digit n D j + r*w ∧ n^j.val*(1-r)*y ≡ address n r D w [ZMOD r^L] := by
  obtain ⟨a, eq⟩ := Int.modEq_iff_add_fac.mp hit
  have id : (1-r)*(n-1)*(t-digit n D j) = r*(n^j.val*(1-r)*y + r^L*a - n^D) := by
    unfold digit
    unfold address at eq
    rw [pow_succ] at eq
    linear_combination eq - (1-r) * (geometric n j.val - geometric n D)
  obtain ⟨w, hw⟩ := unit.dvd_of_dvd_mul_left ⟨_, id⟩
  refine ⟨w, sub_eq_iff_eq_add'.mp hw, Int.modEq_iff_add_fac.mpr ⟨a, ?_⟩⟩
  refine mul_left_cancel₀ nz ?_
  unfold address
  linear_combination id - (1-r)*(n-1)*hw

private theorem local_unit (depth : 0 < ν) (delay : r^ν ∣ n+1) (m : ℕ) :
    IsCoprime (n^m*(1-r)) r := by
  obtain ⟨u, hu⟩ := (dvd_pow_self r depth.ne').trans delay
  have first : IsCoprime r n := ⟨u,-1,by linear_combination -hu⟩
  exact (first.pow_right.mul_right (show IsCoprime r (1-r) from ⟨1,1,by ring⟩)).symm

private theorem carry (base : r = 3 ∨ r = -3) (depth : 0 < ν) (delay : r^ν ∣ n+1)
    (tab : Table n r ν L D valid d) (i : Level D) (ok : Funded n r L D valid d i t) :
    ∃ j w, j.val ≤ i.val+2 ∧ t = digit n D j + r*w ∧ Funded n r L D valid d j w := by
  have nz : r ≠ 0 := by omega
  obtain ⟨u, hu⟩ := (dvd_pow_self r depth.ne').trans delay
  have second : IsCoprime r (1-r) := ⟨1,1,by ring⟩
  have third : IsCoprime r (n-1) := by
    rcases base with h | h
    · exact ⟨1-u,1,by rw [h] at hu ⊢; omega⟩
    · exact ⟨-1-u,1,by rw [h] at hu ⊢; omega⟩
  obtain ⟨x, good, money, eq⟩ := ok
  obtain ⟨z, same, fine⟩ := extra 1 (local_unit depth delay i.val) eq
  obtain ⟨ready, price⟩ := tab.cost same good
  obtain ⟨j,y,rise,live,paid,hit⟩ := advance tab (turn base depth delay) i ready
    (price.trans_le money)
  have aligned : n^j.val*(1-r)*(1+r*y) ≡ n^i.val*(1-r)*z [ZMOD r^(L+1)] := by
    simpa only [mul_assoc, mul_left_comm (1-r)] using hit.mul_left (1-r)
  obtain ⟨w, cut, next⟩ := peel nz (second.mul_right third) (aligned.trans fine)
  exact ⟨j,w,rise,cut,y,live,paid,next⟩

/-- The admissible classes of unscaled integer offsets. -/
def Allowed (n r : ℤ) (ν : ℕ) (valid : ℤ → Prop) (w : ℤ) : Prop :=
  ∃ x, valid x ∧ (1-r)*x ≡ 1+(1-r)*(n-1)*w [ZMOD r^ν]

private theorem initial (depth : 0 < ν) (delay : r^ν ∣ n+1)
    (tab : Table n r ν L D valid d) {m : ℕ} (long : ν ≤ m) (c : ℤ)
    (low : Allowed n r ν valid t) :
    Funded n r L D valid d ⟨D, by omega⟩ (n^D*t-r^m*c) := by
  obtain ⟨x, good, eq⟩ := low
  obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le long
  have coarse : n^D*(1-r)*x ≡ address n r D (n^D*t-r^(ν+h)*c) [ZMOD r^ν] := by
    rw [mul_assoc]
    refine (eq.mul_left (n^D)).trans (Int.modEq_iff_add_fac.mpr
      ⟨-(1-r)*(n-1)*r^h*c, ?_⟩)
    unfold address
    ring
  obtain ⟨z, same, fine⟩ := extra L (local_unit depth delay D) coarse
  have ready := tab.low same good
  exact ⟨z, ready, tab.bound z ready, fine.of_dvd (pow_dvd_pow _ (Nat.le_add_left L ν))⟩

/-- All admissible offsets on a growing interval have positive
spellings with the exact counts at a common length. -/
theorem settle {e : ℕ} {T C : Equiv.Perm ℚ} {b : ℚ} (maps : DigitDebt.Pair T C n r b e)
    (budget : 2 ≤ e) (base : r = 3 ∨ r = -3) (depth : 0 < ν) (delay : r^ν ∣ n+1)
    (tab : Table n r ν L D valid d) :
    ∃ (k : ℕ) (c : ℤ), ∀ m ≥ ν, ∀ w : ℤ, Allowed n r ν valid w →
      |n^D*w - r^m*c| ≤ |r|^m →
      ∃ W, Spell T C ((m+k)*e) (m+k) W ∧ ∀ z : ℚ, W z = (z+w)/(r:ℚ)^(m+k) := by
  obtain ⟨k,c,batch⟩ := band maps.nz maps.one base budget (Funded n r L D valid d)
    (fun _ _ u => shift u) (fun i _ => carry base depth delay tab i)
  refine ⟨k,c,fun m long w low small => ?_⟩
  have p := batch m _ (initial depth delay tab long c low) small
  have q : Path n r e 0 (m+k) w := by
    simpa only [sub_add_cancel, Int.cast_mul, Int.cast_pow, mul_div_cancel_left₀ _
      (pow_ne_zero D maps.nz)] using p
  exact DigitDebt.spell maps q

end MatrixMortality.TernaryDebt
