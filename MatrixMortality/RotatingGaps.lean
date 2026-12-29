import MatrixMortality.DenseMisses

/-!
# A return to the image of infinity

A row begins with 1 and ends at 1. The middle entries record signed
coordinates, not digits. Divisibility prescribes the next translation
count. A last turn closes the row with no change of scale.

Astra 6.3, elicited by @eternalism_4eva.
-/

namespace MatrixMortality.RotatingGaps

open DenseMisses

/-- A chain of overlapping triples ending at a positive entry followed by one. -/
inductive Row (test : ℤ → ℤ → ℤ → Prop) : ℤ → ℤ → Prop
  | last {a : ℤ} : 0 < a → Row test a 1
  | step {a b c : ℤ} : test a b c → Row test b c → Row test a b

/-- A turn followed by a nonnegative number of translations. -/
def Gap (q h a b c : ℤ) : Prop :=
  ∃ i : ℕ, (h + 4*i)*b - q^2*a = c

/-- A word using the turn fixes the raw column (h,1). -/
def Return (q h : ℤ) : Prop :=
  ∃ w, true ∈ w ∧ run q h (h,1) w = (h,1)

variable {q h a b c x : ℤ}

private theorem grow {w : List Bool} (hit : run q h (h,1) w = (b,a))
    (gap : Gap q h a b c) :
    ∃ v, true ∈ v ∧ run q h (h,1) v = (c,b) := by
  obtain ⟨i,eq⟩ := gap
  refine ⟨List.replicate i false ++ (true :: w), List.mem_append_right _ (by simp), ?_⟩
  rw [translateRun]
  simp only [run, hit]
  exact Prod.ext (by dsimp; linear_combination eq) rfl

/-- A signed row certifies a raw return for the original binary letters. -/
theorem Row.close (four : 4 ∣ q^2) (start : h ≤ x) (slot : h ≡ x [ZMOD 4])
    (row : Row (Gap q h) 1 x) : Return q h := by
  have finish {y z : ℤ} (tail : Row (Gap q h) y z)
      (entry : ∃ w, run q h (h,1) w = (z,y)) : Return q h := by
    induction tail with
    | @last y pos =>
      obtain ⟨w,hw⟩ := entry
      have dn : 4 ∣ q^2*y := dvd_mul_of_dvd_left four y
      obtain ⟨i,hi⟩ := dn
      have nn : 0 ≤ i := by
        have lo := mul_nonneg (sq_nonneg q) pos.le
        omega
      exact grow hw ⟨i.toNat, by rw [Int.toNat_of_nonneg nn]; linarith only [hi]⟩
    | step gap _ ih =>
      obtain ⟨w,hw⟩ := entry
      obtain ⟨v,_,hv⟩ := grow hw gap
      exact ih ⟨v,hv⟩
  obtain ⟨i,hi⟩ := Int.modEq_iff_add_fac.mp slot
  refine finish row ⟨List.replicate i.toNat false ++ [], ?_⟩
  rw [translateRun, Int.toNat_of_nonneg (show 0 ≤ i by omega)]
  simp only [run, mul_one, hi]

/-- At a positive odd middle entry, divisibility, size and the last two
bits suffice to recover the gap. -/
theorem Gap.ofDvd (four : 4 ∣ q^2) (pos : 0 < b) (unit : IsCoprime 4 b)
    (size : h*b ≤ q^2*a + c) (slot : h*b ≡ c [ZMOD 4])
    (div : b ∣ q^2*a + c) : Gap q h a b c := by
  have low : 4 ∣ q^2*a + c - h*b := by
    rw [add_sub_assoc]
    exact dvd_add (dvd_mul_of_dvd_left four a) slot.dvd
  have high := dvd_sub div (dvd_mul_left b h)
  obtain ⟨i,hi⟩ := unit.mul_dvd low high
  have nn : 0 ≤ i := Int.nonneg_of_mul_nonneg_right
    (hi ▸ sub_nonneg.mpr size : 0 ≤ 4*b*i) (by omega)
  exact ⟨i.toNat, by rw [Int.toNat_of_nonneg nn]; linear_combination -hi⟩

/-- Finite tests on three consecutive coordinates, independent of the
exponent except for its residue r modulo m. -/
structure Tile (h B : ℤ) (m r : ℕ) (a b c : ℤ) : Prop where
  prev : 0 < a
  pos : 0 < b
  bound : b ≤ B
  next : 0 < c
  unit : IsCoprime 4 b
  slot : h*b ≡ c [ZMOD 4]
  period : (4:ℤ)^m ≡ 1 [ZMOD b]
  seam : b ∣ 4^r*a + c

private theorem residue {m : ℕ} (e : ℕ) (period : (4:ℤ)^m ≡ 1 [ZMOD b]) :
    (4:ℤ)^e ≡ 4^(e%m) [ZMOD b] := by
  calc
    (4:ℤ)^e = 4^(e%m) * (4^m)^(e/m) := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ 4^(e%m) * 1^(e/m) [ZMOD b] := (period.pow _).mul_left _
    _ = _ := by rw [one_pow, mul_one]

private theorem square (e : ℕ) : ((2:ℤ)^e)^2 = 4^e := by
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

/-- One row covers all sufficiently large exponents in its residue class. -/
theorem Row.periodic {e m : ℕ} {B : ℤ} (he : 0 < e) (hh : 0 < h)
    (room : h*B ≤ 4^e) (start : h ≤ x) (slot : h ≡ x [ZMOD 4])
    (row : Row (Tile h B m (e % m)) 1 x) : Return (2^e) h := by
  have four : 4 ∣ ((2:ℤ)^e)^2 := square e ▸ dvd_pow_self 4 he.ne'
  have lift {u v : ℤ} (tail : Row (Tile h B m (e % m)) u v) :
      Row (Gap (2^e) h) u v := by
    induction tail with
    | last pos => exact .last pos
    | @step a b c tile _ ih =>
      have same := residue e tile.period
      have space : h*b ≤ ((2:ℤ)^e)^2*a+c := by
        rw [square]
        have ha : (4:ℤ)^e*1 ≤ 4^e*a :=
          mul_le_mul_of_nonneg_left tile.prev (by positivity)
        have hb := (mul_le_mul_of_nonneg_left tile.bound hh.le).trans room
        linarith only [ha, hb, tile.next]
      have div : b ∣ ((2:ℤ)^e)^2*a + c := by
        rw [square]
        exact ((same.mul_right a).add_right c).dvd_iff.mpr tile.seam
      exact .step (Gap.ofDvd four tile.pos tile.unit space tile.slot div) ih
  exact (lift row).close four start slot

/-- A divisor d of the same residue as h can be visited on both sides
of t when t divides q²+1, t is −1 modulo d and q² is 1 modulo d. -/
theorem folded {d t : ℤ} (four : 4 ∣ q^2) (hd : h ≤ d) (hpos : 0 < h)
    (width : h*d ≤ q^2) (dp : IsCoprime 4 d) (tp : IsCoprime 4 t)
    (ht : h ≡ d [ZMOD 4]) (ds : h*d ≡ 1 [ZMOD 4]) (ts : 1 ≡ t [ZMOD 4])
    (pos : 0 < t) (part : t ∣ q^2+1) (base : q^2 ≡ 1 [ZMOD d])
    (lift : d ∣ t+1) : Return q h := by
  have tmax : t ≤ q^2+1 := Int.le_of_dvd (by positivity) part
  have lower : 1 ≤ t := pos
  have dpos := hpos.trans_le hd
  have side : q^2*1 + t ≡ 1+t [ZMOD d] := by
    rw [mul_one]
    exact base.add_right t
  have cap : q^2*t+1 ≡ t+1 [ZMOD d] := by
    simpa only [one_mul] using (base.mul_right t).add_right 1
  have cost : h*t ≤ q^2*d+d := by
    calc
      h*t ≤ d*(q^2+1) := mul_le_mul hd tmax pos.le dpos.le
      _ = _ := by ring
  have first : Gap q h 1 d t := Gap.ofDvd four dpos dp
    (by linarith only [width, pos]) (ds.trans ts)
    (side.dvd_iff.mpr (add_comm t 1 ▸ lift))
  have middle : Gap q h d t d := by
    have mark : h*t ≡ d [ZMOD 4] := by
      have eq : h*1 ≡ d [ZMOD 4] := by simpa using ht
      exact (ts.symm.mul_left h).trans eq
    have div : t ∣ q^2*d+d := by
      rw [show q^2*d+d = (q^2+1)*d by ring]
      exact dvd_mul_of_dvd_left part d
    exact Gap.ofDvd four pos tp cost mark div
  have last : Gap q h t d 1 := Gap.ofDvd four dpos dp
    (by linarith only [width, mul_le_mul_of_nonneg_left lower (sq_nonneg q)]) ds
    (cap.dvd_iff.mpr lift)
  have row : Row (Gap q h) 1 d :=
    .step first (.step middle (.step last (.last dpos)))
  exact row.close four hd ht

/-- The two anchors 171 and 513 divide both 4⁹−1 and 4⁵+2. -/
theorem exceptional {e j f : ℕ} (big : 513^2 ≤ (4:ℤ)^e)
    (period : e % 9 = 0) (slot : j % 9 = 5) (cut : e = j*f) (odd : Odd f) :
    Return (2^e) 61 ∧ Return (2^e) 63 := by
  have posJ : 0 < j := by omega
  have posE : 0 < e := by
    by_contra! zero
    have small : e = 0 := by omega
    exact (by decide : ¬ (513:ℤ)^2 ≤ 4^0) (small ▸ big)
  have four : 4 ∣ ((2:ℤ)^e)^2 := square e ▸ dvd_pow_self 4 posE.ne'
  have span : (513:ℤ)^2 ≤ ((2:ℤ)^e)^2 := by rw [square]; exact big
  let t : ℤ := 4^j+1
  have pos : 0 < t := by dsimp [t]; positivity
  have ts : 1 ≡ t [ZMOD 4] := by
    refine Int.modEq_iff_dvd.mpr ?_
    simpa [t] using (dvd_pow_self (4:ℤ) posJ.ne')
  have tp : IsCoprime 4 t := by
    obtain ⟨r,hr⟩ := Int.modEq_iff_add_fac.mp ts
    exact ⟨-r,1,by linarith⟩
  have part : t ∣ ((2:ℤ)^e)^2+1 := by
    rw [square, cut, pow_mul]
    simpa [t] using odd.add_dvd_pow_add_pow ((4:ℤ)^j) 1
  have order : (4:ℤ)^9 ≡ 1 [ZMOD 513] := by decide
  have base : ((2:ℤ)^e)^2 ≡ 1 [ZMOD 513] := by
    rw [square]
    simpa only [period, pow_zero] using residue e order
  have lift : (513:ℤ) ∣ t+1 := by
    have rem : (4:ℤ)^j ≡ 4^5 [ZMOD 513] := by simpa only [slot] using residue j order
    exact ((rem.add_right 1).add_right 1).dvd_iff.mpr (by decide)
  have small : (171:ℤ) ∣ 513 := by decide
  exact ⟨folded four (by decide) (by decide) (by linarith) ⟨-128,1,by decide⟩ tp
      (by decide) (by decide) ts pos part base lift,
    folded four (d := 171) (by decide) (by decide) (by linarith) ⟨43,-1,by decide⟩ tp
      (by decide) (by decide) ts pos part (base.of_dvd small) (small.trans lift)⟩

private theorem selectDivisor (k n : ℕ) (choice : k = 455 ∨ k = 595) (unit : n % 3 ≠ 0) :
    ∃ d, d ∣ k ∧ (d*n)%9 = 5 := by
  let r : Fin 9 := ⟨n%9, by omega⟩
  have free : r.val % 3 ≠ 0 := by
    change n%9%3 ≠ 0
    omega
  have pick : ∃ d, d ∣ k ∧ (d*r.val)%9 = 5 := by
    rcases choice with small | large
    · have table : ∀ i : Fin 9, i.val % 3 ≠ 0 →
          ∃ d ∈ [1,5,7,13,35,65,91,455], d ∣ 455 ∧ (d*i.val)%9 = 5 := by decide
      obtain ⟨d,_,hd⟩ := table r free
      exact ⟨d,small.symm ▸ hd⟩
    · have table : ∀ i : Fin 9, i.val % 3 ≠ 0 →
          ∃ d ∈ [1,5,7,17,35,85,119,595], d ∣ 595 ∧ (d*i.val)%9 = 5 := by decide
      obtain ⟨d,_,hd⟩ := table r free
      exact ⟨d,large.symm ▸ hd⟩
  obtain ⟨d,hd,res⟩ := pick
  exact ⟨d,hd,by simpa only [r, Nat.mul_mod_mod] using res⟩

private theorem split (k n : ℕ) (choice : k = 455 ∨ k = 595) (pos : 0 < n) :
    ∃ j f, k*n = j*f ∧ j%9 = 5 ∧ Odd f := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases div : 3 ∣ n
    · obtain ⟨m,hm⟩ := div
      obtain ⟨j,f,cut,slot,odd⟩ := ih m (by omega) (by omega)
      exact ⟨j,f*3,by rw [hm, mul_comm 3, ← mul_assoc, cut, mul_assoc],
        slot, odd.mul (by decide)⟩
    · obtain ⟨d,hd,slot⟩ := selectDivisor k n choice (fun eq => div (Nat.dvd_of_mod_eq_zero eq))
      obtain ⟨f,eq⟩ := hd
      have odd : Odd k := Nat.odd_iff.mpr (by omega)
      exact ⟨d*n,f,by rw [eq]; ring, slot, odd.of_dvd_nat ⟨d, by rw [eq, mul_comm]⟩⟩

/-- The two families omitted by the finite sieve require no bound on
the three-part of the exponent. -/
theorem skipped {e : ℕ} (big : 513^2 ≤ (4:ℤ)^e) (skip : 4095 ∣ e ∨ 5355 ∣ e) :
    Return (2^e) 61 ∧ Return (2^e) 63 := by
  have pos : e ≠ 0 := fun eq => (by decide : ¬ (513:ℤ)^2 ≤ 4^0) (eq ▸ big)
  have period : e%9 = 0 := by omega
  have pick : ∃ k, (k = 455 ∨ k = 595) ∧ k ∣ e := by
    rcases skip with a | b
    · exact ⟨455, Or.inl rfl, dvd_trans (by decide) a⟩
    · exact ⟨595, Or.inr rfl, dvd_trans (by decide) b⟩
  obtain ⟨k,hk,n,eq⟩ := pick
  have nn : 0 < n := Nat.pos_of_ne_zero (fun zero => pos (by rw [eq,zero,mul_zero]))
  obtain ⟨j,f,cut,slot,odd⟩ := split k n hk nn
  exact exceptional big period slot (eq.trans cut) odd

end MatrixMortality.RotatingGaps
