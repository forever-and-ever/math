import Mathlib.RingTheory.Coprime.Lemmas
import MatrixMortality.TernaryDebt

/-!
# One ending for a finite set of ternary carries

Reading the low part can leave a negative height and a denominator
n^D. A balanced difference at that scale makes two paths agree up
to the prescribed gap. Repetition makes the common shift integral.
-/

namespace MatrixMortality.TernaryLanding

open DigitDebt DigitWindow TernaryDebt

variable {n r b a : ℤ} {s t : ℤ} {e k m D L : ℕ} {x y : ℚ}

/-- Raise only the starting height, leaving the digits unchanged. -/
theorem raise (p : Path n r e s k x) (le : s ≤ t) : Path n r e t k x := by
  cases p with
  | stop paid => exact .stop (paid.trans le)
  | pay bound q => exact .pay (by omega) q

/-- Append a settled path from zero. -/
theorem append (p : Path n r e s k x) (q : Path n r e 0 m y) :
    Path n r e s (k+m) (x+(r:ℚ)^k*y) := by
  induction p with
  | stop paid => simpa using raise q paid
  | @pay i j l u step _ ih =>
    rw [Nat.succ_add, pow_succ, show gap n j+r*u+(r:ℚ)^l*r*y =
      gap n j+r*(u+r^l*y) by ring]
    exact .pay step ih

private theorem pad (p : Path n r e s k x) (le : k ≤ m) : Path n r e s m x := by
  induction m, le using Nat.le_induction with
  | base => exact p
  | succ m _ ih =>
    have last : Path n r e 0 1 0 := by
      have ord : (0:ℤ) ≤ 0+e := by omega
      simpa [gap] using Path.pay (n := n) (r := r) ord (.stop le_rfl)
    simpa using append ih last

theorem offset_add (r : ℤ) (i j : ℕ) :
    offset r (i+j) = offset r i+r^i*offset r j := by
  induction i with
  | zero => simp [offset]
  | succ i ih =>
    rw [Nat.succ_add, offset, ih, offset, pow_succ]
    ring

private theorem period (nz : n ≠ 0) (unit : IsCoprime n b) :
    ∃ j, n ∣ offset b (j+1) := by
  let _ : NeZero n.natAbs := ⟨Int.natAbs_ne_zero.mpr nz⟩
  let f (i : ℕ) : ZMod n.natAbs := offset b i
  obtain ⟨u,v,ne,same⟩ := Finite.exists_ne_map_eq_of_infinite f
  have shifted : ∃ i j, f i = f (i+(j+1)) := by
    rcases ne.lt_or_gt with lt | gt
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_lt lt
      exact ⟨u,j,by simpa [Nat.add_assoc] using same⟩
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_lt gt
      exact ⟨v,j,by simpa [Nat.add_assoc] using same.symm⟩
  obtain ⟨i,j,eq⟩ := shifted
  have dvd := Int.modEq_iff_dvd.mp
    ((ZMod.intCast_eq_intCast_iff (offset b i) (offset b (i+(j+1))) n.natAbs).mp eq)
  refine ⟨j, (unit.pow_right (n := i)).dvd_of_dvd_mul_left ?_⟩
  simpa only [Int.natCast_natAbs, abs_dvd, offset_add b i, add_sub_cancel_left] using dvd

private theorem copies (p : Path n r e 0 k x) (j : ℕ) :
    Path n r e 0 (k*j) ((offset (r^k) j:ℚ)*x) := by
  induction j with
  | zero => simpa [offset] using (Path.stop (n := n) (r := r) (e := e) (le_refl 0))
  | succ j ih =>
    rw [Nat.mul_succ, Nat.add_comm, offset, Int.cast_add, Int.cast_one, Int.cast_mul,
      Int.cast_pow, add_mul, one_mul, mul_assoc]
    exact append p ih

private theorem clear (nz : (n:ℚ) ≠ 0) (unit : IsCoprime n r)
    (p : Path n r e 0 k ((a:ℚ)/n^D)) :
    ∃ (l : ℕ) (c : ℤ), Path n r e 0 l c ∧
      ∀ (m : ℕ) (x : ℚ), Path n r e 0 (m+k) (x+(r:ℚ)^m*(a/n^D)) →
        Path n r e 0 (m+l) (x+(r:ℚ)^m*c) := by
  obtain ⟨j,b,eq⟩ := period (pow_ne_zero D (show n ≠ 0 by exact_mod_cast nz))
    (unit.pow (n := k))
  let y : ℚ := (a:ℚ)/n^D
  have clean : y+(r:ℚ)^k*((offset (r^k) j:ℚ)*y) = ((b*a:ℤ):ℚ) := by
    have mult : ((1+(r:ℚ)^k*offset (r^k) j):ℚ) = n^D*(b:ℚ) := by
      exact_mod_cast (show 1+r^k*offset (r^k) j = n^D*b from eq)
    rw [show y+(r:ℚ)^k*((offset (r^k) j:ℚ)*y) = (1+r^k*offset (r^k) j)*y by ring,
      mult, Int.cast_mul]
    unfold y
    field_simp
  refine ⟨k+k*j,b*a,clean ▸ append p (copies p j),fun m x q => ?_⟩
  rw [← clean, ← Nat.add_assoc, mul_add, ← add_assoc, ← mul_assoc ((r:ℚ)^m), ← pow_add]
  exact append q (copies p j)

/-- After reading k low digits of t, the remaining carry is z/n^D
and the height is at least −D. It suffices to have such reads at
unbounded lengths for each allowed integer. -/
def Reads (n r : ℤ) (e : ℕ) (ok : ℤ → Prop) : Prop :=
  ∀ t, ok t → ∀ l : ℕ, ∃ k ≥ l, ∃ (D : ℕ) (z : ℤ), ∀ (m : ℕ) (a : ℤ),
    Path n r e (-(D:ℤ)) m (((a+z:ℤ):ℚ)/n^D) →
      Path n r e 0 (k+m) (t+(r:ℚ)^k*(a/n^D))

/-- Common integral translation, length and starting height. -/
theorem pack (nz : (n:ℚ) ≠ 0) (one : (n:ℚ) ≠ 1) (unit : IsCoprime n r)
    (base : r = 3 ∨ r = -3) (budget : 1 ≤ e) {ok : ℤ → Prop}
    (stable : ∀ t c, ok t → ok (t+r^L*c)) (read : Reads n r e ok)
    (S : Finset ℤ) (good : ∀ t ∈ S, ok t) :
    ∃ l ≥ L, ∃ c : ℤ, ∀ t ∈ S, Path n r e 0 l ((t+r^L*c:ℤ):ℚ) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨L,le_rfl,0,by simp⟩
  | @insert t S _ ih =>
    obtain ⟨l,large,c,batch⟩ := ih (fun u h => good u (Finset.mem_insert_of_mem h))
    have ok' := stable t c (good t (Finset.mem_insert_self _ _))
    obtain ⟨k,long,D,z,join⟩ := read _ ok' l
    obtain ⟨m,a,p,q⟩ := difference nz one base budget D z
    obtain ⟨s,b,old,fresh⟩ := clear nz unit p
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (large.trans long)
    refine ⟨L+j+s, by omega, c+r^j*b, fun u hu => ?_⟩
    rw [show u+r^L*(c+r^j*b) = (u+r^L*c)+r^(L+j)*b by ring,
      Int.cast_add, Int.cast_mul, Int.cast_pow]
    rcases Finset.mem_insert.mp hu with eq | mem
    · rw [eq]
      exact fresh _ _ (join m a q)
    · exact append (pad (batch u mem) long) old

end MatrixMortality.TernaryLanding
