import MatrixMortality.FuseLanguage

/-!
# Compiling a finite subset of the counts

Choose the fractional parts backwards and the integral parts forwards.
Beyond the prescribed support the same dead displacement repeats forever.
-/

namespace MatrixMortality.Fuse

/-- Displacement of an isolated live count. -/
def pin : ℚ := -45441728/1081665

/-- Gap increase beyond multiplication by 16641. -/
def offset (b c : Bool) : ℕ :=
  (if b then 655556 else 1362852) - (if c then 1312 else 0)

/-- Displacement one place earlier. -/
def retreat (b c : Bool) (e : ℚ) := ((offset b c : ℚ)-1354660 + e)/16641

private def Mark (b : Bool) (e : ℚ) := if b then Armed e else Spent e

private theorem mark_retreat (b c : Bool) {e : ℚ} (h : Mark c e) :
    Mark b (retreat b c e) := by
  have low : Local ((e-(if c then 3392 else 2080))/4096) := by
    cases c with
    | false => exact Spent.low h
    | true => exact Armed.low h
  have lo : -43 ≤ e := by
    cases c with
    | false => linarith only [Spent.lo h]
    | true => exact Armed.lo h
  have hi : e ≤ 1 := by
    cases c with
    | false => exact Spent.hi h
    | true => linarith only [Armed.hi h]
  cases b with
  | false =>
    refine Spent.mk ?_ ?_ ?_
    · cases c <;> norm_num [retreat,offset] <;> linarith only [lo]
    · cases c <;> norm_num [retreat,offset] <;> linarith only [hi]
    · convert (low.sub (Local.num 8448)).ratio (d := 16641) (by decide) using 1
      cases c <;> norm_num [retreat,offset] <;> ring
  | true =>
    refine Armed.mk ?_ ?_ ?_
    · cases c <;> norm_num [retreat,offset] <;> linarith only [lo]
    · cases c <;> norm_num [retreat,offset] <;> linarith only [hi]
    · convert (low.sub (Local.num 13951)).ratio (d := 16641) (by decide) using 1
      cases c <;> norm_num [retreat,offset] <;> ring

private def unwind (f : ℕ → Bool) : ℕ → ℕ → ℚ
  | 0, _ => 32/65
  | k+1, i => retreat (f i) (f (i+1)) (unwind f k (i+1))

variable {f : ℕ → Bool} {n : ℕ}

private theorem marked (tail : ∀ i, n ≤ i → f i = false) (k i : ℕ) (h : n ≤ i+k) :
    Mark (f i) (unwind f k i) := by
  induction k generalizing i with
  | zero =>
    rw [tail i (by omega)]
    exact Spent.mk (by norm_num [unwind]) (by norm_num [unwind])
      ⟨-33,65,by decide,by norm_num [unwind]⟩
  | succ k ih => exact mark_retreat _ _ (ih (i+1) (by omega))

/-- Displacement for count i when the support lies below n. -/
def shift (f : ℕ → Bool) (n i : ℕ) := unwind f (n-i) i

private theorem shift_eq (tail : ∀ i, n ≤ i → f i = false) (i : ℕ) :
    shift f n i = retreat (f i) (f (i+1)) (shift f n (i+1)) := by
  unfold shift
  by_cases h : n ≤ i
  · rw [Nat.sub_eq_zero_of_le h, Nat.sub_eq_zero_of_le (by omega : n ≤ i+1),
      tail i h,tail (i+1) (by omega)]
    norm_num [unwind,retreat,offset]
  · rw [show n-i = n-(i+1)+1 by omega,unwind]

/-- Length of the compulsory run of additions. -/
def run (f : ℕ → Bool) (start : ℕ) : ℕ → ℕ
  | 0 => start
  | i+1 => 16641*run f start i + offset (f i) (f (i+1))

private theorem run_ok (f : ℕ → Bool) {j : ℕ} (l : 10000 ≤ j) (m : 4 ∣ j) (i : ℕ) :
    10000 ≤ run f j i ∧ 4 ∣ run f j i := by
  induction i with
  | zero => exact ⟨l,m⟩
  | succ i ih =>
    have d : 4 ∣ offset (f i) (f (i+1)) := by cases f i <;> cases f (i+1) <;> decide
    rw [run]
    omega

/-- The same initial slot works at every clock duration. -/
theorem compile (tail : ∀ i, n ≤ i → f i = false) {j : ℕ} (l : 10000 ≤ j) (m : 4 ∣ j) :
    ∃ p : ℕ → Slot, (∀ t, Ribbon p t) ∧ (∀ i, (p i).gap = run f j i) ∧
      (∀ i, (p i).shift = shift f n i) ∧ (∀ i, Armed (p i).shift ↔ f i = true) := by
  have tag (i : ℕ) : Mark (f i) (shift f n i) := marked tail (n-i) i (by omega)
  have mode (i : ℕ) : Armed (shift f n i) ∨ Spent (shift f n i) := by
    have h := tag i
    cases e : f i with
    | false => exact .inr (by rw [e] at h; exact h)
    | true => exact .inl (by rw [e] at h; exact h)
  let p (i : ℕ) : Slot :=
    ⟨run f j i,(run_ok f l m i).1,(run_ok f l m i).2,shift f n i,mode i⟩
  refine ⟨p,?_,fun _ => rfl,fun _ => rfl,?_⟩
  · intro t i _
    simp only [Slot.load, p, run, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [shift_eq tail i,retreat]
    ring
  · intro i
    have h := tag i
    change Armed (shift f n i) ↔ _
    cases e : f i with
    | false =>
      have dead : Spent (shift f n i) := by rw [e] at h; exact h
      exact ⟨fun a => False.elim (by linarith only [a.hi,dead.lo]), by simp⟩
    | true => exact iff_of_true (by rw [e] at h; exact h) rfl

/-- A single live count, with an infinite dead tail. -/
theorem isolate (k : ℕ) :
    ∃ p : ℕ → Slot, (∀ t, Ribbon p t) ∧ (∀ i, Armed (p i).shift ↔ i = k) ∧
      (p k).shift = pin := by
  let bits (i : ℕ) : Bool := decide (i = k)
  have tail : ∀ i, k+1 ≤ i → bits i = false := by
    intro i h
    simp [bits,show i ≠ k by omega]
  obtain ⟨p,hp,_,he,ha⟩ := compile tail (j := 10000) (by decide) (by decide)
  refine ⟨p,hp,fun i => by simpa [bits] using ha i,?_⟩
  rw [he,shift,show k+1-k = 1 by omega]
  norm_num [bits,unwind,retreat,offset,pin]

end MatrixMortality.Fuse
