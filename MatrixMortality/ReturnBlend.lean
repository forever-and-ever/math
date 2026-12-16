import MatrixMortality.ReturnDigits

/-!
# Arithmetic of finite windows

The preimage tests involve division by a known power of the radix
and then a unit. Multiplication and exact removal of leading zeros
suffice to check the proposed quotients.
-/

namespace MatrixMortality.ReturnHinge

open ReturnSpelling

/-- Cauchy product in increasing order of degree. -/
def blend (p r : Jet) : ℕ → ℤ
  | 0 => p 0*r 0
  | i+1 => p 0*r (i+1)+blend (skip p) r i

/-- An upper bound for the losses on successive truncations. -/
def drain : ℕ → ℕ
  | 0 => 1
  | n+1 => 1+2*drain n

namespace Film

variable {q x y : ℚ} {s : Place q} {m n B C : ℕ} {p r : Jet}

theorem mul (h : Film s B n x p) (k : Film s C n y r) (small : |q| ≤ 1/2) :
    Film s (B*C*drain n) n (x*y) (blend p r) := by
  induction n generalizing x p C with
  | zero =>
    cases h with
    | endAt _ i u =>
      cases k with
      | endAt _ j v =>
        rw [drain,mul_one]
        exact .endAt _ (s.ring.mul_mem i j) (by rw [Nat.cast_mul]; exact Cap.mul u v)
  | succ n ih =>
    obtain ⟨a,z,t,rfl⟩ := h.split
    have lead := k.scale a
    have tail := (ih t (k.lower small (by omega))).push 1
    rw [Nat.add_comm 1,pow_one] at tail
    have step := lead.add tail
    rw [show (p 0:ℚ)*y+q*(z*y) = (p 0+q*z)*y by ring] at step
    have line : B*C+B*(2*C)*drain n = B*C*drain (n+1) := by rw [drain]; ring
    rw [line] at step
    refine step.change ?_
    intro j _
    cases j with
    | zero => simp [delay,blend]
    | succ j => simp [delay,blend]

theorem remove (h : Film s B (m+n) (q^m*x) p) (hq : q ≠ 0)
    (lead : ∀ j < m, p j = 0) : Film s B n x (fun i => p (m+i)) := by
  induction m generalizing p with
  | zero => simpa using h
  | succ m ih =>
    rw [Nat.succ_add,pow_succ',mul_assoc] at h
    have t := h.strip hq (lead 0 (by omega))
    exact (ih t (fun j hj => lead (j+1) (by omega))).change
      (fun j _ => by simp only [skip]; rw [Nat.succ_add])

theorem remainder (h : Film s B n x p) (lead : ∀ j < n, p j = 0) :
    ∃ t ∈ s.ring, |t| ≤ B ∧ x = q^n*t := by
  induction h with
  | endAt _ h u => exact ⟨_,h,u,by simp⟩
  | @next n z r _ _ ih =>
    obtain ⟨t,ht,bt,eq⟩ := ih (fun j hj => lead _ (by omega))
    exact ⟨t,ht,bt,by rw [lead 0 (by omega),Int.cast_zero,zero_add,eq,pow_succ',mul_assoc]⟩

end Film
end MatrixMortality.ReturnHinge
