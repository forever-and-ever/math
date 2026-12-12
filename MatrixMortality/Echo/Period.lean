import MatrixMortality.Echo.Streams

/-!
# Periodic programs

The denominator 1−rⁿ makes the last digit rotate to the beginning.
This is a rational identity, not convergence of an infinite real sum.
-/

namespace MatrixMortality.Echo.Scale
open RationalBlock
variable (s : Scale)

/-- Low-order value of n successive coefficients. -/
def window (f : ℕ → ℕ) (i : ℕ) : ℕ → ℚ
  | 0 => 0
  | n+1 => f i + s.r*window f (i+1) n

private theorem cleanWindow (f : ℕ → ℕ) (i n : ℕ) : s.Clean (s.window f i n) := by
  induction n generalizing i with
  | zero => exact Clean.zero _
  | succ n ih => exact (Clean.nat _ (f i)).add ((Clean.radix _).mul (ih _))

private theorem extend (f : ℕ → ℕ) (i n : ℕ) :
    s.window f i n + s.r^n*f (i+n) = s.window f i (n+1) := by
  induction n generalizing i with
  | zero => simp [window]
  | succ n ih =>
    rw [window, show i+(n+1)=i+1+n by omega,pow_succ]
    simp only [window] at ih ⊢
    linear_combination s.r*ih (i+1)

/-- One cyclic stream at any requested offset. -/
def periodic (f : ℕ → ℕ) (n : ℕ) (pos : 0<n)
    (cycle : ∀ i, f (i+n)=f i) (j : ℕ) : s.Stream where
  digit k := f (j+k)
  val k := s.window f (j+k) n/(1-s.r^n)
  step k := by
    have next := s.extend f (j+k) n
    rw [cycle, window] at next
    rw [← Nat.add_assoc,Int.cast_natCast]
    have unit := s.ne_one pos
    field_simp
    linear_combination next
  clean _ := (s.cleanWindow _ _ _).mul (Clean.period s pos)

/-- Low-order digits determine the contribution of the first whole block. -/
theorem Stream.take {s : Scale} (w : s.Stream) (i : ℕ) (xs : List ℕ)
    (known : ∀ t, t<xs.length → w.digit (i+t)=(xs.getD t 0 : ℤ)) :
    w.val i = value s.r xs + s.r^xs.length*w.val (i+xs.length) := by
  induction xs generalizing i with
  | nil => simp [value]
  | cons a xs ih =>
    have head : w.digit i=a := by simpa using known 0 (by simp)
    have tail := ih (i+1) (fun t ht => by
      simpa [show i+1+t=i+(t+1) by omega] using known (t+1) (by simp [ht]))
    rw [w.step i,head,tail,value,List.length_cons,pow_succ,
      show i+(xs.length+1)=i+1+xs.length by omega,Int.cast_natCast]
    ring

/-- One pulse every n ticks. -/
def train (n : ℕ) (pos : 0<n) :=
  s.periodic (fun i => if i%n=0 then 1 else 0) n pos (by intro i; simp) 0

theorem train_first (n : ℕ) (pos : 0<n) :
    (s.train n pos).val 0 = (1-s.r^n)⁻¹ := by
  let f : ℕ → ℕ := fun i => if i%n=0 then 1 else 0
  have empty (i k : ℕ) (lo : 0 < i) (hi : i+k≤n) : s.window f i k=0 := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      rw [window,ih _ (by omega) (by omega)]
      simp [f,Nat.mod_eq_of_lt (by omega : i<n),lo.ne']
  change s.window f 0 n/(1-s.r^n)=_
  have yes : s.window f 0 n=1 := by
    rw [show n=n-1+1 by omega]
    rw [window,empty _ _ (by decide) (by omega)]
    simp [f]
  rw [yes,one_div]

end MatrixMortality.Echo.Scale
