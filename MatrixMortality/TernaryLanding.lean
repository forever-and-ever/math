import MatrixMortality.TernaryClose

/-!
# Buying ternary digits with the initial expansion

A block of k steps spends at most d levels, not necessarily zero.
The price of a level is exponential in the height. If |n|^d < 3^k
the total price stays bounded after dividing by the final scale.
-/

namespace MatrixMortality.TernaryLanding

open DigitBand DigitDebt DigitWindow TernaryDebt

/-- Nonnegative heights while reading the long prefix. -/
def slide (n : ℤ) (e i j : ℕ) (a : ℤ) : Prop := j ≤ i+e ∧ a = offset n j

/-- A finite test. Read at one starting height. Membership depends
only on the low L trits and is invariant under changing the origin
of the height scale. The input to block can be reduced modulo r^(k+L). -/
structure Block (n r : ℤ) (e h d k L : ℕ) (B : ℤ) (ok : ℤ → Prop) : Prop where
  steps : 0 < k
  cheap : |n|^d < |r|^k
  bound : 0 ≤ B
  low : ∀ {x y}, x ≡ y [ZMOD r^L] → ok x → ok y
  origin : ∀ x, ok (n*x+offset r L) ↔ ok x
  block : ∀ t, ok t → ∃ j ≥ h, ∃ a u,
    Run r (slide n e) (h+d) j k a ∧ |a| ≤ B ∧ t = a+r^k*u ∧ ok u

variable {n r a B : ℤ} {e h d k L i j m : ℕ} {ok : ℤ → Prop}

private theorem shift (p : Run r (slide n e) i j k a) (g : ℕ) :
    Run r (slide n e) (g+i) (g+j) k (n^g*a+offset n g*offset r k) := by
  induction p with
  | empty => simpa [offset] using Run.empty _
  | @step i j l k a b edge _ ih =>
    obtain ⟨rise,rfl⟩ := edge
    rw [offset]
    have addr : n^g*(offset n j+r*b)+offset n g*(1+r*offset r k) =
        offset n (g+j)+r*(n^g*b+offset n g*offset r k) := by
      rw [offset_add n g]
      ring
    rw [addr]
    exact .step ⟨by omega,rfl⟩ ih

private theorem extend (p : Run r (slide n e) i j k a) (h : i ≤ m) :
    ∃ l ≥ j, Run r (slide n e) m l k a := by
  cases p with
  | empty => exact ⟨_,h,.empty _⟩
  | step edge tail => exact ⟨_,le_rfl,.step ⟨by have := edge.1; omega,edge.2⟩ tail⟩

private theorem growth (big : 1 < |n|) (g : ℕ) : |offset n g| ≤ |n|^g := by
  suffices |offset n g|+1 ≤ |n|^g by omega
  induction g with
  | zero => simp [offset]
  | succ g ih =>
    have left := abs_add_le 1 (n*offset n g)
    rw [offset, pow_succ']
    have small : |1+n*offset n g| ≤ 1+|n| * |offset n g| := by
      simpa only [abs_one,abs_mul] using left
    linarith only [big,small,mul_le_mul_of_nonneg_left ih (abs_nonneg n)]

private theorem changeOrigin (p : Block n r e h d k L B ok) (g : ℕ) (x : ℤ) :
    ok (n^g*x+offset n g*offset r L) ↔ ok x := by
  induction g with
  | zero => simp [offset]
  | succ g ih =>
    rw [pow_succ',offset,show n*n^g*x+(1+n*offset n g)*offset r L =
      n*(n^g*x+offset n g*offset r L)+offset r L by ring,p.origin]
    exact ih

private theorem originAt (p : Block n r e h d k L B ok) (g M : ℕ) (big : L ≤ M)
    (x : ℤ) (good : ok x) : ok (n^g*x+offset n g*offset r M) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le big
  have eq : n^g*x+offset n g*offset r L ≡ n^g*x+offset n g*offset r (L+j) [ZMOD r^L] :=
    Int.modEq_iff_add_fac.mpr ⟨offset n g*offset r j, by rw [offset_add r L]; ring⟩
  exact p.low eq ((changeOrigin p g x).mpr good)

private theorem liftBlock (p : Block n r e h d k L B ok) (big : 1 < |n|)
    (unit : IsCoprime n r) (g : ℕ) (t : ℤ) (valid : ok t) :
    ∃ j ≥ g+h, ∃ a u, Run r (slide n e) (g+(h+d)) j k a ∧
      |a| ≤ (B+|offset r k|)*|n|^g ∧ t = a+r^k*u ∧ ok u := by
  obtain ⟨v,w,coprime⟩ := unit.pow (m := g) (n := k+L)
  let y := t-offset n g*offset r (k+L)
  let x := v*y
  let z := w*y
  have eq : t = n^g*x+offset n g*offset r (k+L)+r^(k+L)*z := by
    unfold x z y
    linear_combination -(t-offset n g*offset r (k+L))*coprime
  have same : n^g*x+offset n g*offset r L ≡ t [ZMOD r^L] := by
    refine Int.modEq_iff_add_fac.mpr ⟨offset n g*offset r k+r^k*z, ?_⟩
    rw [eq, Nat.add_comm k L, offset_add r L, pow_add]
    ring
  have good := (changeOrigin p g x).mp (p.low same.symm valid)
  obtain ⟨j,high,a,u,walk,small,rep,last⟩ := p.block x good
  refine ⟨_,Nat.add_le_add_left high g,_,n^g*u+offset n g*offset r L+r^L*z,
    shift walk g,?_,?_,?_⟩
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_pow]
    linarith only [mul_le_mul_of_nonneg_left small (pow_nonneg (abs_nonneg n) g),
      mul_le_mul_of_nonneg_right (growth big g) (abs_nonneg (offset r k))]
  · rw [eq,rep,offset_add r k,pow_add]
    ring
  · exact p.low (Int.modEq_iff_add_fac.mpr ⟨z,rfl⟩) ((changeOrigin p g u).mpr last)

private theorem cost (p : Block n r e h d k L B ok) {m : ℕ} {a b : ℤ}
    (first : |a| ≤ (B+|offset r k|)*|n|^(d*m))
    (tail : |b| ≤ (B+|offset r k|)*(|r|^(k*m)-|n|^(d*m))) :
    |a+r^k*b| ≤ (B+|offset r k|)*(|r|^(k*(m+1))-|n|^(d*(m+1))) := by
  let C := B+|offset r k|
  have pos : 0 ≤ C := add_nonneg p.bound (abs_nonneg _)
  have room := mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt p.cheap)
    (mul_nonneg pos (pow_nonneg (abs_nonneg n) (d*m)))
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_pow,Nat.mul_succ,Nat.mul_succ,pow_add,pow_add]
  unfold C at room
  linarith only [first,room,mul_le_mul_of_nonneg_left tail (pow_nonneg (abs_nonneg r) k)]

private theorem front (p : Block n r e h d k L B ok) (big : 1 < |n|)
    (unit : IsCoprime n r) (m : ℕ) (t : ℤ) (valid : ok t) :
    ∃ j ≥ h, ∃ a u, Run r (slide n e) (h+d*m) j (k*m) a ∧
      |a| ≤ (B+|offset r k|)*(|r|^(k*m)-|n|^(d*m)) ∧ t = a+r^(k*m)*u ∧ ok u := by
  induction m generalizing t with
  | zero => exact ⟨h,le_rfl,0,t,by simp; exact .empty _,by simp,by simp,valid⟩
  | succ m ih =>
    obtain ⟨j,hi,a,u,w,small,eq,good⟩ := liftBlock p big unit (d*m) t valid
    obtain ⟨l,hl,b,z,v,rest,rep,last⟩ := ih u good
    obtain ⟨i,long,tail⟩ := extend v (show h+d*m ≤ j by omega)
    rw [Nat.mul_succ,Nat.mul_succ,Nat.add_comm (k*m),show h+(d*m+d) = d*m+(h+d) by omega]
    refine ⟨i,hl.trans long,_,z,w.append tail,?_,?_,last⟩
    · simpa only [Nat.mul_succ,Nat.add_comm (k*m)] using cost p small rest
    · rw [eq,rep,pow_add]
      ring

private theorem follow (nz : (n:ℚ) ≠ 0) (one : (n:ℚ) ≠ 1)
    (p : Run r (slide n e) i j k a) {D : ℕ} {x : ℚ}
    (q : Path n r e (-(D:ℤ)) m x) :
    Path n r e ((i:ℤ)-D) (k+m)
      ((((a-offset n D*offset r k:ℤ):ℚ)/n^D)+(r:ℚ)^k*x) := by
  induction p with
  | empty i =>
    simpa [offset] using raise q (show -(D:ℤ) ≤ i-D by omega)
  | @step i j l k a b edge _ ih =>
    obtain ⟨rise,rfl⟩ := edge
    have split : offset n j+r*b-offset n D*offset r (k+1) =
        offset n j-offset n D+r*(b-offset n D*offset r k) := by
      rw [offset]
      ring
    rw [Nat.succ_add,split,Int.cast_add,Int.cast_mul,add_div,digitValue nz one,
      mul_div_assoc,pow_succ',add_assoc,mul_assoc (r:ℚ),← mul_add]
    exact .pay (by omega) ih

/-- Read to arbitrary precision at height zero by lowering an
entire funded prefix, with its digits, below height zero. -/
theorem reads (p : Block n r e h d k L B ok) (big : 1 < |n|)
    (unit : IsCoprime n r) : Reads n r e ok := by
  have outside := lt_abs.mp big
  have nz : (n:ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have one : (n:ℚ) ≠ 1 := by exact_mod_cast (show n ≠ 1 by omega)
  intro t good l
  let m := l+L
  let D := h+d*m
  have long : l+L ≤ k*m := Nat.le_mul_of_pos_left m p.steps
  have valid := originAt p D (k*m) (by omega) t good
  obtain ⟨j,_,a,z,w,_,eq,_⟩ := front p big unit m _ valid
  refine ⟨k*m,by omega,D,z,fun i b tail => ?_⟩
  have enough := follow nz one w tail
  have id : a-offset n D*offset r (k*m)+r^(k*m)*(b+z) = n^D*t+r^(k*m)*b := by
    linear_combination -eq
  have scaled : (((a-offset n D*offset r (k*m):ℤ):ℚ)/n^D)+
      (r:ℚ)^(k*m)*(((b+z:ℤ):ℚ)/n^D) = t+(r:ℚ)^(k*m)*(b/n^D) := by
    rw [← mul_div_assoc,← add_div,← Int.cast_pow,← Int.cast_mul,← Int.cast_add,id,
      Int.cast_add,Int.cast_mul,Int.cast_pow,add_div,mul_div_cancel_left₀ _ (pow_ne_zero D nz),
      Int.cast_mul,mul_div_assoc]
  rw [← scaled]
  simpa only [show ((h+d*m:ℕ):ℤ)-D = 0 by unfold D; omega] using enough

/-- A block whose worst height loss beats the real scale gives
every allowed integer in an interval, with exact letter counts. -/
theorem settle (p : Block n r e h d k L B ok) (big : 1 < |n|)
    (unit : IsCoprime n r) (base : r = 3 ∨ r = -3) (budget : 1 ≤ e)
    {T C : Equiv.Perm ℚ} {b : ℚ} (pair : Pair T C n r b e) :
    ∃ (s : ℕ) (c : ℤ), ∀ (m i : ℕ), h+d*m ≤ i → ∀ t : ℤ, ok t → |t| ≤ |r|^(k*m) →
      ∃ W, PositiveBasis.Spell T C ((k*m+s)*e+i) (k*m+s) W ∧
        ∀ x : ℚ, W x = ((T^i : Equiv.Perm ℚ) x+((t+r^(k*m)*c:ℤ):ℚ))/r^(k*m+s) := by
  classical
  let A := B+|offset r k|+1
  let S := (Finset.Icc (-A) A).filter ok
  have stable (t u : ℤ) : ok t → ok (t+r^L*u) :=
    p.low (Int.modEq_iff_add_fac.mpr ⟨u,rfl⟩)
  obtain ⟨s,_,c,batch⟩ := pack pair.nz pair.one unit base budget stable (reads p big unit) S
    (fun _ mem => (Finset.mem_filter.mp mem).2)
  refine ⟨s,r^L*c,fun m i high t good small => ?_⟩
  obtain ⟨j,_,a,u,w,price,eq,last⟩ := front p big unit m t good
  have bound : |u| ≤ A := by
    have pos : 0 < |r| := by rcases base with hr | hr <;> rw [hr] <;> decide
    refine le_of_mul_le_mul_left ?_ (pow_pos pos (k*m))
    rw [← abs_pow,← abs_mul,show r^(k*m)*u = t-a by linarith only [eq],abs_pow]
    refine (abs_sub t a).trans ?_
    unfold A
    have tax := mul_nonneg (add_nonneg p.bound (abs_nonneg (offset r k)))
      (pow_nonneg (abs_nonneg n) (d*m))
    linarith only [tax,price,small]
  have mem : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp bound),last⟩
  have tail : Path n r e (-(↑(0:ℕ):ℤ)) s ((u+r^L*c:ℤ):ℚ) := by simpa using batch u mem
  have joined := follow pair.nz pair.one w tail
  have rep : t+r^(k*m)*(r^L*c) = a+r^(k*m)*(u+r^L*c) := by rw [eq]; ring
  refine spellFrom pair (raise ?_ (by exact_mod_cast high : ((h+d*m:ℕ):ℤ) ≤ i))
  rw [rep,Int.cast_add,Int.cast_mul,Int.cast_pow]
  simpa only [Int.natCast_zero, sub_zero, offset, zero_mul, pow_zero, div_one] using joined

end MatrixMortality.TernaryLanding
