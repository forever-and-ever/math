import MatrixMortality.PacketSteering

/-!
# One determinant budget for several local directions

In a local frame the packet acts by (x,y) ↦ (x−wy,K²y).
An auxiliary line need not have the same content as the actual
one. Choose one exponent for all primes, away from the transition
zones. If a joint return is impossible at the first exponent, the
surplus at a single repelling prime pays for a change of line.
-/

namespace MatrixMortality.PacketProjection

section Local

variable {R : Type*} [CommRing R]

/-- The shear w aims the kernel; q is the unit part of K². -/
def aim (p q w : R) (h : ℕ) (z : R × R) : R × R :=
  (z.1-w*z.2, p^h*q*z.2)

/-- The first output coordinate is a unit after the smaller division. -/
theorem image {p q w x y u : R} {l h e : ℕ}
    (first : x-w*y = p^l*u) (unit : IsUnit u) (early : l+e ≤ h) :
    ∃ a b : R, aim p q w h (x,y) = (p^l*a, p^l*b) ∧ IsUnit a ∧ p^e ∣ b := by
  refine ⟨u, p^(h-l)*q*y, ?_, unit, ?_⟩
  · unfold aim
    refine Prod.ext first ?_
    dsimp
    rw [← mul_assoc, ← mul_assoc, ← pow_add, show l+(h-l) = h by omega]
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) _) _

/-- The second coordinate is a unit after the full division. -/
theorem kernel {p q w x y : R} {h e : ℕ}
    (late : p^(h+e) ∣ x-w*y) (unit : IsUnit y) (scale : IsUnit q) :
    ∃ a b : R, aim p q w h (x,y) = (p^h*a, p^h*b) ∧ p^e ∣ a ∧ IsUnit b := by
  obtain ⟨a, first⟩ := late
  refine ⟨p^e*a, q*y, ?_, dvd_mul_right _ _, scale.mul unit⟩
  unfold aim
  dsimp
  rw [first, pow_add, mul_assoc, mul_assoc]

end Local

section Selection

open Finset

/-- A residue lies on a definite side after division. Infinite
orders may be truncated beyond the largest tested precision. -/
def Split (h e l : ℕ) : Prop := l+e ≤ h ∨ h+e ≤ l

variable {s : Finset ℕ} {h e l : ℕ → ℕ}

/-- Each prime can spoil at most one length in this interval. -/
theorem common (s : Finset ℕ) (h e l : ℕ → ℕ)
    (wide : ∀ p ∈ s, 2*e p ≤ h p) :
    ∃ j, 2 ≤ j ∧ j ≤ s.card+2 ∧ ∀ p ∈ s, Split (j*h p) (e p) (l p) := by
  by_contra! none
  have fail (i : Fin (s.card+1)) : ∃ p ∈ s, ¬ Split ((i.val+2)*h p) (e p) (l p) :=
    none (i.val+2) (by omega) (by omega)
  choose bad mem gap using fail
  have unique (i j : Fin (s.card+1)) (eq : bad i = bad j) : i ≤ j := by
    have left := gap i
    have right := gap j
    rw [← eq] at right
    unfold Split at left right
    by_contra! before
    have le : (j.val+2)+1 ≤ i.val+2 := by omega
    have bound := Nat.mul_le_mul_right (h (bad i)) le
    rw [Nat.add_mul, one_mul] at bound
    have margin := wide (bad i) (mem i)
    omega
  have count := card_le_card_of_injOn (s := univ) (t := s) bad (fun i _ => mem i)
    (fun i _ j _ eq => le_antisymm (unique i j eq) (unique j i eq.symm))
  simp at count

/-- Common content of the auxiliary line on the repelling side. -/
def content (s : Finset ℕ) (h l : ℕ → ℕ) (j : ℕ) :=
  ∏ p ∈ s, p ^ min (l p) (j*h p)

/-- The actual input loses the entire determinant part on this side. -/
def full (s : Finset ℕ) (h : ℕ → ℕ) (j : ℕ) :=
  ∏ p ∈ s, p ^ (j*h p)

/-- A single short order at the first length buys any prescribed
fixed change cost F once the scale is large enough. -/
theorem change {F p j : ℕ} (primes : ∀ q ∈ s, 1 < q) (here : p ∈ s)
    (short : l p < h p + e p) (room : F + e p ≤ h p) (long : 2 ≤ j) :
    F * content s h l j < full s h j := by
  have big := primes p here
  have gap : F + min (l p) (j*h p) ≤ j*h p := by
    have twice := Nat.mul_le_mul_right (h p) long
    omega
  have pay : F * p^min (l p) (j*h p) < p^(j*h p) := by
    have cost : F < p^F :=
      Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left big _)
    calc
      _ < p^F * p^min (l p) (j*h p) := Nat.mul_lt_mul_of_pos_right cost (by positivity)
      _ = _ := (pow_add p _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) gap
  have tail : content (s.erase p) h l j ≤ full (s.erase p) h j := by
    refine prod_le_prod (fun _ _ => Nat.zero_le _) fun q hq => ?_
    have ok := primes q (mem_of_mem_erase hq)
    exact Nat.pow_le_pow_right (by omega) (min_le_right _ _)
  have live : 0 < full (s.erase p) h j := by
    refine prod_pos fun q hq => ?_
    have ok := primes q (mem_of_mem_erase hq)
    positivity
  unfold content full
  rw [← mul_prod_erase s _ here, ← mul_prod_erase s (fun q => q^(j*h q)) here, ← mul_assoc]
  exact (Nat.mul_le_mul_left _ tail).trans_lt (Nat.mul_lt_mul_of_pos_right pay live)

end Selection

end MatrixMortality.PacketProjection
