import Mathlib.Data.List.GetD
import MatrixMortality.Echo.Isolation
import MatrixMortality.Echo.Pulse

/-!
# Rational words with bounded tails

The observer need only recover a known prefix. The continuation, which
may contain pulses from an arbitrary control word, is required to be
bounded, not known.
-/

namespace MatrixMortality.Echo.Scale.Stream

open RationalBlock
variable {s : Scale}

/-- A uniform digit bound. -/
def Bound (w : s.Stream) (m : ℤ) := ∀ i, |w.digit i|≤m

/-- Addition and subtraction do not carry. -/
def add (u v : s.Stream) : s.Stream where
  digit i := u.digit i+v.digit i
  val i := u.val i+v.val i
  step i := by rw [u.step i,v.step i,Int.cast_add]; ring
  clean i := (u.clean i).add (v.clean i)

/-- Integral coefficients preserve the local denominator. -/
def times (a : ℤ) (w : s.Stream) : s.Stream where
  digit i := a*w.digit i
  val i := a*w.val i
  step i := by rw [w.step i,Int.cast_mul]; ring
  clean i := (Clean.int _ _).mul (w.clean i)

/-- Prefix n zeros. -/
def delay (n : ℕ) (w : s.Stream) : s.Stream where
  digit i := if i<n then 0 else w.digit (i-n)
  val i := s.r^(n-i)*w.val (i-n)
  step i := by
    by_cases h : i<n
    · rw [if_pos h,Nat.sub_eq_zero_of_le h.le,Nat.sub_eq_zero_of_le h,
        show n-i=n-(i+1)+1 by omega,pow_succ]
      simp
      ring
    · rw [if_neg h,Nat.sub_eq_zero_of_le (by omega : n ≤ i),
        Nat.sub_eq_zero_of_le (by omega : n ≤ i+1),pow_zero,one_mul,one_mul,
        show i+1-n=i-n+1 by omega]
      exact w.step _
  clean i := ((Clean.radix _).pow _).mul (w.clean _)

@[simp] theorem delay_zero (n : ℕ) (w : s.Stream) :
    (w.delay n).val 0 = s.r^n*w.val 0 := by simp [delay]

theorem Bound.add {u v : s.Stream} {a b : ℤ} (x : u.Bound a) (y : v.Bound b) :
    (u.add v).Bound (a+b) :=
  fun i => (abs_add_le _ _).trans (add_le_add (x i) (y i))

theorem Bound.times {w : s.Stream} {b : ℤ} (x : w.Bound b) (a : ℤ) :
    (w.times a).Bound (|a| * b) := by
  intro i
  simp only [Stream.times,abs_mul]
  exact mul_le_mul_of_nonneg_left (x _) (abs_nonneg _)

theorem Bound.delay {w : s.Stream} {b : ℤ} (x : w.Bound b) (n : ℕ) :
    (w.delay n).Bound b := by
  intro i
  simp only [Stream.delay]
  split
  · simpa using (abs_nonneg _).trans (x 0)
  · exact x _

/-- A finite list of natural digits, implicitly padded on the right. -/
def finite (s : Scale) (ds : List ℕ) : s.Stream where
  digit i := ds.getD i 0
  val i := value s.r (ds.drop i)
  step i := by
    induction ds generalizing i with
    | nil => simp [List.getD,value]
    | cons a ds ih =>
      cases i with
      | zero => simp [value]
      | succ i => simpa using ih i
  clean i := by
    generalize ds.drop i=l
    induction l with
    | nil => exact Clean.zero _
    | cons d ds ih => exact (Clean.nat _ d).add ((Clean.radix _).mul ih)

/-- One coefficient, followed by zeros. -/
def one (s : Scale) := finite s [1]

theorem single (s : Scale) (i : ℕ) :
    (one s).digit i = if i=0 then 1 else 0 := by
  cases i <;> simp [one,finite,List.getD]

/-- Recover all prescribed digits, with no bound on the nonnegative guesses. -/
theorem recover (spec : s.Stream) (ds : List ℕ) {b : ℤ}
    (bound : spec.Bound b) (room : b<s.q) (eq : value s.r ds=spec.val 0) (i : ℕ) :
    (ds.getD i 0 : ℤ) = spec.digit i := by
  let diff := spec.add ((finite s ds).times (-1))
  have zero : diff.val 0=0 := by simp [diff,add,times,finite,eq]
  have up (t : ℕ) : diff.digit t<s.q := by
    have upper := le_trans (le_abs_self _) (bound t)
    change spec.digit t + -1*(ds.getD t 0 : ℤ)<s.q
    omega
  have lo (t : ℕ) (long : t≥ds.length) : -s.q<diff.digit t := by
    have lower := abs_le.mp (bound t)
    change -s.q<spec.digit t + -1*(ds.getD t 0 : ℤ)
    rw [List.getD_eq_default _ _ long]
    omega
  have same := diff.isolate zero up ⟨_,lo⟩ i
  change spec.digit i + -1*(ds.getD i 0 : ℤ)=0 at same
  omega

/-- Compare a finite nonnegative word with prescribed digits, a
terminal correction and an unknown remote continuation. -/
theorem observe (v u w : s.Stream) (m : ℤ) (room : 8*m<s.q)
    (small : v.Bound (2*m)) (cap : u.Bound m) (tail : w.Bound (4*m))
    (ds : List ℕ) (n h : ℕ)
    (eq : value s.r ds=v.val 0-s.r^n*u.val 0+s.r^h*w.val 0)
    {i : ℕ} (hi : i<h) :
    (ds.getD i 0 : ℤ) = v.digit i - (u.delay n).digit i := by
  let spec := (v.add ((u.delay n).times (-1))).add (w.delay h)
  have bound : spec.Bound (2*m+|-1| * m+4*m) :=
    (small.add ((cap.delay n).times (-1))).add (tail.delay h)
  have budget : 2*m+|-1| * m+4*m<s.q := by
    have := (abs_nonneg _).trans (cap 0)
    norm_num
    omega
  have same := spec.recover ds bound budget (by
    simp only [spec,add,times,delay_zero,Int.cast_neg,Int.cast_one,eq]
    ring) i
  change (ds.getD i 0 : ℤ) = v.digit i + -1*(u.delay n).digit i+(w.delay h).digit i at same
  rw [show (w.delay h).digit i=0 from if_pos hi] at same
  omega

end MatrixMortality.Echo.Scale.Stream
