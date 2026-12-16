import MatrixMortality.ReturnRoute

/-!
# Interpreting the preimage test

A trap admits no route, even if every gate counts as an escape. Before
applying the short traps the monotonicity of the exponents cuts the
unknown digit down to two possibilities.
-/

namespace MatrixMortality.ReturnHinge

open ReturnSpelling

variable {q x : ℚ} {s : Place q} {g : Dial q} {m : ℕ} {p : Jet} {h e b lo : ℤ}

theorem Seen.face (u : Seen p e h) : ReturnSpelling.face p = true := by
  simpa only [ReturnSpelling.face,Bool.and_eq_true,beq_iff_eq,and_assoc] using u.signs

theorem Seen.high (u : Seen p e h) (low : 0 ≤ h) : e ≤ (p 8).natAbs + 1 := by
  have rule := u.equation
  rcases turn_sign e with h|h <;> rw [u.parity,h] at rule <;>
    simp only [neg_mul,one_mul] at rule <;> omega

theorem Seen.denied (u : Seen p e h) (bad : p 1 ≠ p 0) : False := bad u.signs.1

theorem Route.ceiling (a : Route g s (m+1) b lo x p) : lo ≤ 1-p 0*p 8 := by
  obtain ⟨_,e,floor,_,_,read|stop⟩ := a
  · have rule := read.1
    omega
  · obtain ⟨_,_,_,_,_,_,_,d,u,_⟩ := stop
    have h := d.high
    have k := u.equation
    omega

theorem Route.bound (a : Route g s (m+1) b lo x p) : lo ≤ (p 8).natAbs + 1 := by
  obtain ⟨_,e,floor,par,_,read|stop⟩ := a
  · have rule := read.1
    rcases turn_sign e with h|h <;> rw [par,h] at rule <;>
      simp only [neg_mul,one_mul] at rule <;> omega
  · obtain ⟨_,_,_,_,_,_,_,d,u,_⟩ := stop
    exact floor.trans (u.high (by have := d.high; omega))

theorem Route.untrapped (a : Route g s m b lo x p) : trapped m lo p ≠ true := by
  induction m generalizing b lo x p with
  | zero => exact Bool.false_ne_true
  | succ m ih =>
    obtain ⟨signed,e,le,par,_,out⟩ := a
    rw [trapped,signed,Bool.not_true,Bool.false_or,ne_eq,Bool.and_eq_true]
    rintro ⟨gate,reset⟩
    have openAt : (decide (lo ≤ e) && power e 0 == p 0) = true := by
      simp [le,par,power_zero]
    rcases out with ⟨bit,y,_,t⟩|⟨_,_,_,_,_,h,_,face,seen,_⟩
    · have mem : e+p 0*p 8 ∈ ([-1,1] : List ℤ) := by simpa using bit
      have val := List.all_eq_true.mp reset _ mem
      dsimp only at val
      rw [add_sub_cancel_right,openAt,Bool.not_true,Bool.false_or] at val
      exact ih t val
    · rw [seen.face,Bool.not_true,Bool.false_or] at gate
      have mem : h ∈ ([0,1,2,4] : List ℤ) := by simpa using face.high
      have val := List.all_eq_true.mp gate h mem
      dsimp only at val
      rw [← seen.equation,openAt] at val
      exact Bool.false_ne_true val

/-- An alternating pair forces a reset, whatever the exponent. -/
theorem Route.reset (a : Route g s (m+1) b lo x p) (bad : p 1 ≠ p 0) :
    ∃ e, lo ≤ e ∧ p 0 = turn e ∧ (e+p 0*p 8 = -1 ∨ e+p 0*p 8 = 1) ∧
      ∃ y, Route g s m (b-2) (e-1) y (shave p e) := by
  obtain ⟨_,e,le,par,_,⟨bit,y,_,t⟩|⟨_,_,_,_,_,_,_,_,seen,_⟩⟩ := a
  · exact ⟨e,le,par,bit,y,t⟩
  · exact (seen.denied bad).elim

theorem Route.long_empty (a : Route g s 2 b 0 x (fun i => long[i]?.getD 0)) : False :=
  a.untrapped blocked_preimages.2.2

private theorem short_limit {d : ℤ}
    (a0 : Route g s 11 b 0 x (fun i => (short d)[i]?.getD 0)) : d = 1 ∨ d = 2 := by
  obtain ⟨e0,l0,_,t0,_,a1⟩ := a0.reset (by norm_num [shave,power,short])
  obtain ⟨e1,l1,_,_,_,a2⟩ := a1.reset (by norm_num [shave,power,short])
  obtain ⟨e2,l2,_,_,_,a3⟩ := a2.reset (by norm_num [shave,power,short])
  obtain ⟨e3,l3,_,_,_,a4⟩ := a3.reset (by norm_num [shave,power,short])
  obtain ⟨e4,l4,_,_,_,a5⟩ := a4.reset (by norm_num [shave,power,short])
  obtain ⟨e5,l5,_,t5,_,a6⟩ := a5.reset (by norm_num [shave,power,short])
  have t6 := a6.ceiling
  norm_num [shave,power,short] at t0 t5 t6
  omega

theorem Route.short_empty {d : ℤ}
    (a : Route g s 11 b 0 x (fun i => (short d)[i]?.getD 0)) : False := by
  rcases short_limit a with rfl|rfl
  · exact a.untrapped blocked_preimages.1
  · exact a.untrapped blocked_preimages.2.1

end MatrixMortality.ReturnHinge
