import MatrixMortality.ReturnImages

/-!
# The two preimages at constant one

After the common radix power is removed the short division has
divisor minus two, the long division ten. In the latter, multiply
the candidate preimage by five before comparing its signed digits.
-/

namespace MatrixMortality.ReturnHinge

open ReturnSpelling

variable {q x y z : ℚ} {s : Place q} {g : Dial q} {T D n : ℕ} {p : Jet}

private theorem ink_scale (q : ℚ) (d : ℤ) (p : Jet) (n : ℕ) :
    (d:ℚ)*ink q n p = ink q n (fun i => d*p i) := by
  induction n generalizing p with
  | zero => simp [ink]
  | succ n ih =>
    rw [ink,ink,Int.cast_mul,mul_add,mul_left_comm (d:ℚ) q,ih]
    rfl

theorem Signs.cut (h : Signs s 8 x) (le : n ≤ 8) : Signs s n x := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le le
  have clip {m : ℕ} (t : Signs s (n+m) x) : Signs s n x := by
    induction m with
    | zero => exact t
    | succ m ih => exact ih t.shorter
  exact clip (hk ▸ h : Signs s (n+k) x)

theorem Glass.mismatch (a : Glass g s T D) (sig : Signs s 8 x) (le : n ≤ 8)
    {d : ℤ} (small : d.natAbs ≤ 5) (cap : ∀ i : Fin n, (p i).natAbs ≤ 7)
    (bad : ∃ i : Fin n, (p i).natAbs ≠ d.natAbs)
    (val : Reads s n (d*x) (ink q n p)) : False := by
  obtain ⟨r,head,read⟩ := (sig.cut le).print
  have scaled := (Reads.exact_of (s.cast d)).mul read
  rw [ink_scale] at scaled
  have film := ink_film (s := s) cap
  obtain ⟨i,hi⟩ := bad
  have lim (j : ℕ) (hj : j < n) : (p j - d*r j).natAbs < 4*(D+10) := by
    have bound : (d*r j).natAbs ≤ 5 := by rw [Int.natAbs_mul,head j hj,mul_one]; exact small
    have other : (p j).natAbs ≤ 7 := cap ⟨j,hj⟩
    omega
  have eq := film.identify a.fit.sign.ne le_rfl (val.symm.trans scaled) lim a.clear i i.isLt
  exact hi (by rw [eq,Int.natAbs_mul,head i i.isLt,mul_one])

theorem Reads.pull {m : ℕ} {a : ℚ} (nz : x ≠ 0) (inv : x⁻¹ ∈ s.ring)
    (v : Reads s m (x*y) a) (w : Reads s m (x*z) a) : Reads s m y z := by
  have aux := (Reads.exact_of inv).mul (v.trans w.symm)
  simpa only [inv_mul_cancel_left₀ nz] using aux

private theorem relation (g : Dial q) (nz : x ≠ 0) (e : ℤ) :
    gap g e (1+(g.device.delta-x))*((g.t+g.d*(1-1/x))-(g.t+g.d)) =
      q^6*(-(lever g e*weight g)) := by
  rw [gap,show 1+g.device.delta-(1+(g.device.delta-x))=x by ring,weight_eq]
  field_simp
  ring

namespace Glass

theorem refuse_short (a : Glass g s T D) (nz : x ≠ 0)
    (sig : Signs s 8 (g.t+g.d*(1-1/x)))
    (data : Pane s (stock T D) 22 3 (gap g (-5) (1+(g.device.delta-x))) (row [0,-2,2])) :
    False := by
  obtain ⟨r,line,low⟩ := data.film.read.alter
    (show ink q 3 (row [0,-2,2]) = q^1*(-2+2*q) by norm_num [ink,skip,row]; left; ring)
    |>.factor (n := 1) (m := 2)
      (s.ring.add_mem (by simp) (s.ring.mul_mem (by simp) s.small))
  have base : Reads s 1 r (-2) := low.coarsen (by decide)
    ⟨by simp,2,by simp,by ring⟩
  have inv := (base.inv le_rfl (by norm_num) (by simpa using s.ring.neg_mem s.half)).integral
  have nonzero : r ≠ 0 := left_ne_zero_of_mul ((base.mul (Reads.exact_of
    (show (-2:ℚ)⁻¹ ∈ s.ring by simpa using s.ring.neg_mem s.half))).alter
      (by norm_num : (-2:ℚ)*(-2)⁻¹ = 1)).unit.1
  have num := ((a.numerator (-5) (by decide)).lower a.fit.small
    (show 2 ≤ 13 by decide)).film.read.alter (b := -4)
    (by norm_num [ink,blend,skip,ReturnSpelling.power,weightRow,row])
  have eq := relation g nz (-5)
  rw [line,pow_one,mul_assoc,pow_succ' q 5,mul_assoc] at eq
  have val := mul_left_cancel₀ a.fit.sign.ne eq
  have read := num.shift 5
  rw [← val] at read
  have ref : Reads s 7 (r*(q^5*(2+2*q))) (q^5*(-4)) := by
    have test := low.mul (Reads.exact_of (s.ring.add_mem (show (2:ℚ) ∈ s.ring by simp)
      (s.ring.mul_mem (by simp : (2:ℚ) ∈ s.ring) s.small)))
    have endAt := test.trans (b := -4) ⟨by simp,4,by simp,by ring⟩
    rw [mul_left_comm]
    exact endAt.shift 5
  have pole := (a.pole.lower a.fit.small (show 7 ≤ 19 by decide)).film.read
  have seen := (read.pull nonzero inv ref).add pole
  rw [sub_add_cancel] at seen
  refine a.mismatch (d := 1) (p := row [1,-1,1,-1,1,1,5]) (n := 7) sig (by decide)
    (by decide) (by decide) ⟨⟨6,by decide⟩,by decide⟩ ?_
  rw [Int.cast_one,one_mul]
  exact seen.alter (by norm_num [ink,row,skip,crestRow]; ring)

theorem refuse_long (a : Glass g s T D) (nz : x ≠ 0)
    (sig : Signs s 8 (g.t+g.d*(1-1/x)))
    (data : Pane s (stock T D) 22 4 (gap g (-2) (1+(g.device.delta-x))) (lateRow 1)) :
    False := by
  have read := (data.lower a.fit.small (show 3 ≤ 4 by decide)).film.read
  obtain ⟨r,line,low⟩ := (read.alter
    (show ink q 3 (lateRow 1) = q^2*10 by norm_num [ink,skip,row,lateRow,spike]; ring)).factor
      (n := 2) (m := 1) (by simp)
  have tens : (10:ℚ)⁻¹ ∈ s.ring := by
    simpa using a.clear 10 (by decide) (by change 10 < _; omega)
  have inv := (low.inv le_rfl (by norm_num) tens).integral
  have nonzero := left_ne_zero_of_mul
    ((low.mul (Reads.exact_of tens)).alter (by norm_num : (10:ℚ)*10⁻¹=1)).unit.1
  have num := (a.numerator (-2) (by decide)).film.leading.alter (b := 4) (by decide)
  have eq := relation g nz (-2)
  rw [line,mul_assoc,show q^6=q^2*q^4 by ring,mul_assoc] at eq
  have val := mul_left_cancel₀ (pow_ne_zero 2 a.fit.sign.ne) eq
  have actual := (Reads.exact_of (show (5:ℚ) ∈ s.ring by simp)).mul (num.shift 4)
  rw [← val,mul_left_comm] at actual
  have ref : Reads s 5 (r*(q^4*2)) (5*(q^4*4)) := by
    rw [mul_left_comm]
    exact ((low.mul (Reads.exact_of (show (2:ℚ) ∈ s.ring by simp))).shift 4).alter (by ring)
  have pole := (a.pole.lower a.fit.small (show 5 ≤ 19 by decide)).film.read
  have seen := (actual.pull nonzero inv ref).add
    ((Reads.exact_of (show (5:ℚ) ∈ s.ring by simp)).mul pole)
  rw [← mul_add,sub_add_cancel] at seen
  refine a.mismatch (d := 5) (p := row [5,-5,5,-5,7]) (n := 5) sig (by decide)
    (by decide) (by decide) ⟨⟨4,by decide⟩,by decide⟩ ?_
  rw [Int.cast_ofNat]
  exact seen.alter (by norm_num [ink,row,skip,crestRow]; ring)

end Glass
end MatrixMortality.ReturnHinge
