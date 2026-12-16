import MatrixMortality.ReturnMachine

/-!
# Cutting a path at the first nontoggle

Subtract the pending toggles from the path length as well as from the
running exponent. The resulting signed budget falls by two at a reset.
-/

namespace MatrixMortality.ReturnHinge.Dial

variable {q : ℚ} {g : Dial q} {s : Place q} {n m : ℕ} {lo b e : ℤ} {x y z : ℚ}

/-- The path under study, in the coordinates of the device. -/
abbrev Trail (g : Dial q) (s : Place q) := Path g.device s g.t g.d

/-- A gate consumes a reflection, a later return, or the endpoint. -/
inductive Gate (g : Dial q) (s : Place q) : ℕ → ℚ → Prop where
  | stop : Gate g s 0 (1-1/g.edge)
  | reflect {m : ℕ} {x : ℚ} (nz : x ≠ 0) (tail : g.Trail s m (g.t+g.d*(1-1/x))) :
      Gate g s (m+1) (1+(g.device.delta-x))
  | late {n m : ℕ} {z y : ℚ} (tail : g.Trail s n z) (later : 4 ≤ m)
      (fault : Fault s y) (shot : Shot g.device m z (g.device.jump (g.t+g.d*(1+y)))) :
      Gate g s (n+1) (1+y)

/-- The first nontoggle, including its suffix. -/
inductive Front (g : Dial q) (s : Place q) : ℕ → ℚ → Prop where
  | reset {n : ℕ} {z : ℚ} (tail : g.Trail s n z) : Front g s (n+1) (1+g.device.u*z)
  | gate {n : ℕ} {z : ℚ} (edge : g.Gate s n z) : Front g s n (g.device.jump (g.t+g.d*z))

/-- The exponent may be negative. The budget includes it. -/
def Run (g : Dial q) (s : Place q) (b lo : ℤ) (x : ℚ) :=
  ∃ e : ℤ, lo ≤ e ∧ ∃ n : ℕ, e+n ≤ b ∧ ∃ y, g.Front s n y ∧ x = g.v^e*y

theorem Gate.trail (h : g.Gate s n x) :
    g.Trail s n (g.device.jump (g.t+g.d*x)) := by
  cases h with
  | stop => exact .stop
  | reflect hx tail => exact .reflect hx tail
  | late t l f u => exact .late t l f u

theorem Front.trail (h : g.Front s n x) : g.Trail s n x := by
  cases h with
  | reset t => exact .reset t
  | gate edge => exact edge.trail

theorem peel (f : g.Fit s) (h : g.Trail s n x) (lo : ℤ) :
    g.Run s (lo+n) lo (g.v^lo*x) := by
  have start {m : ℕ} {z : ℚ} (a : g.Front s m z) (l : ℤ) :
      g.Run s (l+m) l (g.v^l*z) := ⟨l,le_rfl,m,le_rfl,z,a,rfl⟩
  induction h generalizing lo with
  | stop => exact start (.gate .stop) lo
  | @toggle k z _ ih =>
    change g.Run s (lo+↑(k+1)) lo (g.v^lo*(g.v*z))
    obtain ⟨i,hi,j,hj,w,t,eq⟩ := ih (lo+1)
    exact ⟨i,by omega,j,by omega,w,t,by rw [← eq,zpow_add₀ f.vneg.ne,zpow_one,mul_assoc]⟩
  | reset t => exact start (.reset t) lo
  | reflect hx t => exact start (.gate (.reflect hx t)) lo
  | late t l a u => exact start (.gate (.late t l a u)) lo

theorem enter (f : g.Fit s) (h : g.Trail s n (g.v^m*x)) :
    g.Run s (n-m) (-(m:ℤ)) x := by
  have a := peel f h (-(m:ℤ))
  rw [show -(m:ℤ)+n=n-m by omega,zpow_neg,zpow_natCast,inv_mul_cancel_left₀
    (pow_ne_zero m f.vneg.ne)] at a
  exact a

theorem toggles (h : g.Trail s n x) (k : ℕ) : g.Trail s (n+k) (g.v^k*x) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    exact .toggle ih

theorem Front.restore (h : g.Front s n y) (he : 0 ≤ e) (hb : e+n ≤ b)
    (eq : x = g.v^e*y) : ∃ m : ℕ, m ≤ b ∧ g.Trail s m x := by
  obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le he
  rw [zpow_natCast] at eq
  exact ⟨n+k,by omega,eq.symm ▸ toggles h.trail k⟩

theorem continueReset (f : g.Fit s) (h : g.Trail s n z) (hb : e+↑(n+1) ≤ b)
    (eq : x = g.v^e*(1+g.device.u*z)) :
    ∃ y, x = g.v^e+q*y ∧ g.Run s (b-2) (e-1) y := by
  refine ⟨g.v^(e-1)*z,?_,?_⟩
  · rw [eq,f.slope,zpow_sub₀ f.vneg.ne,zpow_one,div_eq_mul_inv,
      show g.u = q/g.v from rfl,div_eq_mul_inv]
    ring
  · obtain ⟨i,hi,j,hj,w,t,eq'⟩ := peel f h (e-1)
    exact ⟨i,hi,j,by omega,w,t,eq'⟩

end MatrixMortality.ReturnHinge.Dial
