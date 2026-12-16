import MatrixMortality.ReturnShift

/-!
# Realization of the signed-power table

The loss of precision is uniform at fixed exponent bound. This is used
only after the separate degree-eight comparison has bounded the exponent.
-/

namespace MatrixMortality.ReturnHinge

open ReturnSpelling

/-- Enough initial ones in the programmable mask for the entire census. -/
def Tape {q : ℚ} (g : Dial q) (s : Place q) (T : ℕ) :=
  ∃ t ∈ s.ring, |t| ≤ T ∧ (1-q^7)*g.mask = 1+q^29*t

/-- A uniform tail bound for exponents of both signs. -/
def reel (T : ℕ) : ℕ → ℕ
  | 0 => 1
  | m+1 => cascade (4*(T+1)*reel T m) 37

theorem reel_mono (T : ℕ) : Monotone (reel T) := by
  refine monotone_nat_of_le_succ ?_
  intro m
  rw [reel]
  exact (Nat.le_mul_of_pos_left _ (by omega)).trans (cascade_ge _ _)

variable {q x y : ℚ} {s : Place q} {g : Dial q} {T B : ℕ} {p r : Jet}

theorem Dial.Fit.small (f : g.Fit s) : |q| ≤ 1/2 := f.size.trans (by norm_num)

theorem Tape.armed (a : Tape g s T) (f : g.Fit s) : g.Armed s := by
  obtain ⟨t,ht,_,eq⟩ := a
  refine ⟨s.ring.one_mem,_,s.ring.add_mem
    (s.ring.mul_mem (s.ring.pow_mem s.small 5) f.maskAt)
    (s.ring.mul_mem (s.ring.pow_mem s.small 27) ht),?_⟩
  linear_combination eq

private theorem Tape.transfer (a : Tape g s T) (f : g.Fit s)
    (h : Film s B 37 y p)
    (pivot : x = g.v*y ∧ (∀ i < 37, r i+p i =
      delay 7 (fun j => r j+p j) i + delay 8 p i) ∨
      y = g.v*x ∧ ∀ i < 37, p i+r i =
      delay 7 (fun j => p j+r j) i + delay 8 r i) :
    Film s (cascade (4*(T+1)*B) 37) 37 x r := by
  obtain ⟨t,ht,bt,line⟩ := a
  have rule (z : ℚ) : g.v*z+z = q^7*(g.v*z+z)+q^8*z+q^37*(t*z) := by
    rw [Dial.v]
    linear_combination q^8*z*line
  have le : B ≤ 4*(T+1)*B := Nat.le_mul_of_pos_left _ (by omega)
  have loose (z : ℚ) (cap : |z| ≤ 4*B) : |z| ≤ ((4*(T+1)*B:ℕ):ℚ) ∧
      |t*z| ≤ ((4*(T+1)*B:ℕ):ℚ) := by
    have mul := Cap.mul bt cap
    have big := mul_nonneg (show (0:ℚ) ≤ T by positivity) (show (0:ℚ) ≤ B by positivity)
    unfold Cap at mul
    push_cast
    constructor <;> linarith
  have val := h.total f.small
  rcases pivot with ⟨eq,recurs⟩|⟨eq,recurs⟩
  · subst x
    have lim := Cap.mul f.cap val
    have big := loose _ (lim.relax (by linarith))
    have cap := (loose y (by linarith)).2
    exact cascade_film f.small (h.relax le) (s.ring.mul_mem f.localV.integral h.integral)
      big.1 (s.ring.mul_mem ht h.integral) cap (.inr ⟨rfl,rfl⟩) (rule y) recurs le_rfl
  · have back : x = g.v⁻¹*y := by rw [eq,inv_mul_cancel_left₀ f.vneg.ne]
    have inv := (f.localV.inv (by decide) (by norm_num) (by norm_num)).integral
    have mem : x ∈ s.ring := back.symm ▸ s.ring.mul_mem inv h.integral
    have big := loose x (by rw [back]; exact (Cap.mul f.inverse val).relax (by linarith))
    refine cascade_film f.small (h.relax le) mem big.1 (s.ring.mul_mem ht mem) big.2
      (.inl ⟨rfl,rfl⟩) ?_ ?_ le_rfl
    · rw [add_comm x y,eq]
      exact rule x
    · intro i hi
      simpa only [add_comm (p _) (r _)] using recurs i hi

private theorem Tape.both (a : Tape g s T) (f : g.Fit s) (m : ℕ) :
    Film s (reel T m) 37 (g.v^(m:ℤ)) (power m) ∧
    Film s (reel T m) 37 (g.v^(-(m:ℤ))) (power (-(m:ℤ))) := by
  induction m with
  | zero =>
    have start : Film s 1 37 1 (power 0) := by
      have one := Film.const (s := s) 1 37
      rw [Int.cast_one] at one
      refine one.change ?_
      intro j hj
      interval_cases j <;> decide
    simpa only [Nat.cast_zero,neg_zero,zpow_zero,reel] using And.intro start start
  | succ m ih =>
    rw [Nat.cast_succ,reel]
    constructor
    · exact a.transfer f ih.1 (.inl ⟨by rw [zpow_add₀ f.vneg.ne,zpow_one,mul_comm],pascal _⟩)
    · refine a.transfer f ih.2 (.inr ⟨?_,?_⟩)
      · have eq := zpow_add₀ f.vneg.ne (-(↑m+1)) 1
        rw [show -((m:ℤ)+1)+1 = -m by omega,zpow_one,mul_comm] at eq
        exact eq
      · simpa only [show -((m:ℤ)+1)+1 = -m by omega] using pascal (-(↑m+1))

theorem Tape.power_film (a : Tape g s T) (f : g.Fit s) {e : ℤ} {m : ℕ}
    (bound : e.natAbs ≤ m) : Film s (reel T m) 37 (g.v^e) (power e) := by
  obtain ⟨left,right⟩ := a.both f e.natAbs
  have sign : (e.natAbs:ℤ) = e ∨ -(e.natAbs:ℤ) = e := by omega
  rcases sign with line|line
  · rw [line] at left
    exact left.relax (reel_mono T bound)
  · rw [line] at right
    exact right.relax (reel_mono T bound)

end MatrixMortality.ReturnHinge
