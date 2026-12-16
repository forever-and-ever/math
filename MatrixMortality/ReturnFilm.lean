import MatrixMortality.ReturnCredit

/-!
# Finite coefficient windows with a controlled remainder

Only the uninspected tail needs a real bound. At the place it need
only be integral, with no assumption on any of its subsequent digits.
-/

namespace MatrixMortality.ReturnHinge

open ReturnSpelling

/-- Drop the constant coefficient. -/
def skip (p : Jet) : Jet := fun j => p (j+1)

/-- A joint real and local expansion. B bounds each integer coefficient
and the remaining quotient, not the whole number. -/
inductive Film {q : ℚ} (s : Place q) (B : ℕ) : ℕ → ℚ → Jet → Prop where
  | endAt {x : ℚ} (p : Jet) (inside : x ∈ s.ring) (size : |x| ≤ B) : Film s B 0 x p
  | next {n : ℕ} {x : ℚ} {p : Jet} (size : (p 0).natAbs ≤ B)
      (tail : Film s B n x (skip p)) : Film s B (n+1) (p 0+q*x) p

variable {q x y : ℚ} {s : Place q} {g : Dial q} {n m B C : ℕ} {p r : Jet}

theorem int_cap {a : ℤ} (h : a.natAbs ≤ B) : |(a:ℚ)| ≤ B := by
  have le : (a.natAbs:ℚ) ≤ B := by exact_mod_cast h
  simpa using le

namespace Film

theorem split (h : Film s B (n+1) x p) :
    (p 0).natAbs ≤ B ∧ ∃ y, Film s B n y (skip p) ∧ x = p 0+q*y := by
  cases h with
  | next b t => exact ⟨b,_,t,rfl⟩

theorem integral (h : Film s B n x p) : x ∈ s.ring := by
  induction h with
  | endAt _ hz => exact hz
  | next _ _ ih => exact s.ring.add_mem (s.cast _) (s.ring.mul_mem s.small ih)

theorem bound (h : Film s B n x p) (j : ℕ) (hj : j < n) : (p j).natAbs ≤ B := by
  induction h generalizing j with
  | endAt => omega
  | next b _ ih =>
    cases j with
    | zero => exact b
    | succ j => exact ih j (by omega)

theorem relax (h : Film s B n x p) (le : B ≤ C) : Film s C n x p := by
  induction h with
  | endAt p hz hb => exact .endAt p hz (hb.trans (by exact_mod_cast le))
  | next b _ ih => exact .next (b.trans le) ih

theorem change (h : Film s B n x p) (e : ∀ j < n, p j = r j) :
    Film s B n x r := by
  induction h generalizing r with
  | endAt _ i b => exact .endAt r i b
  | next b _ ih =>
    have base := e 0 (by omega)
    rw [base]
    exact .next (base ▸ b) (ih fun j hj => e (j+1) (by omega))

theorem total (h : Film s B n x p) (small : |q| ≤ 1/2) : |x| ≤ 2*B := by
  induction h with
  | endAt _ _ hb => linarith
  | @next k y a b _ ih =>
    have step : Cap (a 0+q*y) (B+1/2*(2*B)) :=
      (Cap.add (int_cap b) (Cap.mul small ih))
    exact step.relax (by linarith)

theorem lower (h : Film s B n x p) (small : |q| ≤ 1/2) (le : m ≤ n) :
    Film s (2*B) m x p := by
  induction m generalizing n x p with
  | zero => exact .endAt p h.integral (by simpa using h.total small)
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨a,y,hy,rfl⟩ := h.split
      exact .next (by omega) (ih hy (by omega))

theorem visible (h : Film s B (n+1) x p) (small : |q| ≤ 1/2)
    (sharp : |q| * B ≤ 1/4) (head : (p 0).natAbs = 1) : 1/2 ≤ |x| := by
  obtain ⟨_,y,t,rfl⟩ := h.split
  have tail : |q*y| ≤ 1/2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (t.total small) (abs_nonneg _)).trans
      (by linarith only [sharp])
  have eq : |(p 0:ℚ)|=1 := by
    simpa using (show ((p 0).natAbs:ℚ) = 1 by exact_mod_cast head)
  have dist := abs_sub (p 0+q*y) (q*y)
  rw [add_sub_cancel_right,eq] at dist
  linarith

theorem add (h : Film s B n x p) (k : Film s C n y r) :
    Film s (B+C) n (x+y) (fun i => p i+r i) := by
  induction h generalizing y r with
  | endAt _ _ b =>
    cases k with
    | endAt _ _ d =>
      exact .endAt _ (s.ring.add_mem (by assumption) (by assumption))
        (by rw [Nat.cast_add]; exact Cap.add b d)
  | @next m x p b _ ih =>
    obtain ⟨c,z,t,rfl⟩ := k.split
    have limit := (Int.natAbs_add_le _ _).trans (Nat.add_le_add b c)
    rw [show (p 0:ℚ)+q*x+(r 0+q*z) = ↑(p 0+r 0)+q*(x+z) by push_cast; ring]
    exact Film.next (p := fun i => p i+r i) limit (ih t)

theorem neg (h : Film s B n x p) : Film s B n (-x) (fun i => -p i) := by
  induction h with
  | endAt _ i b => exact .endAt _ (s.ring.neg_mem i) (by rwa [abs_neg])
  | @next m x p b _ ih =>
    rw [show -((p 0:ℚ)+q*x) = ↑(-p 0)+q*(-x) by push_cast; ring]
    exact Film.next (p := fun i => -p i) (by simpa using b) ih

theorem sub (h : Film s B n x p) (k : Film s C n y r) :
    Film s (B+C) n (x-y) (fun i => p i-r i) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

theorem scale (h : Film s B n x p) {a : ℤ} (b : a.natAbs ≤ C) :
    Film s (C*B) n (a*x) (fun i => a*p i) := by
  induction h with
  | endAt _ i d =>
    exact .endAt _ (s.ring.mul_mem (s.cast a) i)
      (by rw [Nat.cast_mul]; exact Cap.mul (int_cap b) d)
  | @next m x p d _ ih =>
    rw [show (a:ℚ)*(p 0+q*x) = ↑(a*p 0)+q*(a*x) by push_cast; ring]
    exact Film.next (p := fun i => a*p i) (by rw [Int.natAbs_mul]; exact Nat.mul_le_mul b d) ih

theorem strip (h : Film s B (n+1) (q*x) p) (hq : q ≠ 0) (e : p 0 = 0) :
    Film s B n x (skip p) := by
  obtain ⟨_,y,t,eq⟩ := h.split
  rw [e,Int.cast_zero,zero_add] at eq
  exact (mul_left_cancel₀ hq eq).symm ▸ t

end Film
end MatrixMortality.ReturnHinge
