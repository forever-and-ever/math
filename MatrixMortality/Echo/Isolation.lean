import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic

/-!
# Digit isolation with periodic tails

At radix p/q > 2 a putative positive carry cannot stop while the
discrepancy is below q. Once its absolute value is below q as well,
the carry must decrease. This isolates arbitrary finite nonnegative
guesses even against a signed program that never stops repeating.
-/

namespace MatrixMortality.Echo

/-- A rational radix with enough room for the prescribed digits. -/
structure Scale where
  /-- Denominator of the radix. -/
  q : ℤ
  pos : 0<q

namespace Scale
variable (s : Scale)

/-- The numerator exceeds twice the denominator. -/
def p := 2*s.q+1

/-- Value of a one-tick delay. -/
def r := (s.p:ℚ)/s.q

theorem big : 1<s.r := by
  have := s.pos
  rw [r,lt_div_iff₀ (by exact_mod_cast s.pos : (0:ℚ)<s.q),one_mul]
  exact_mod_cast (show s.q<s.p by unfold p; omega)

theorem ne_one {n : ℕ} (pos : 0<n) : 1-s.r^n≠0 :=
  sub_ne_zero.mpr (one_lt_pow₀ s.big pos.ne').ne

theorem balance : (s.q:ℚ)*s.r=s.p := by
  have nz : (s.q:ℚ)≠0 := by exact_mod_cast s.pos.ne'
  unfold r
  field_simp

theorem coprime : IsCoprime s.p s.q := ⟨1,-2,by unfold p; ring⟩

/-- Rational with denominator coprime to p. -/
def Clean (x : ℚ) := ∃ a b : ℤ, IsCoprime s.p b ∧ x*b=a

variable {s} {x y : ℚ}

theorem Clean.int (s : Scale) (a : ℤ) : s.Clean a := ⟨a,1,isCoprime_one_right,by simp⟩

theorem Clean.zero (s : Scale) : s.Clean 0 := by simpa using Clean.int s 0

theorem Clean.nat (s : Scale) (n : ℕ) : s.Clean n := by simpa using Clean.int s n

theorem Clean.radix (s : Scale) : s.Clean s.r := ⟨s.p,s.q,s.coprime,
  by rw [mul_comm,s.balance]⟩

theorem Clean.add (hx : s.Clean x) (hy : s.Clean y) : s.Clean (x+y) := by
  obtain ⟨a,b,hb,ex⟩ := hx
  obtain ⟨c,d,hd,ey⟩ := hy
  refine ⟨a*d+c*b,b*d,hb.mul_right hd,?_⟩
  push_cast
  linear_combination d*ex+b*ey

theorem Clean.neg (hx : s.Clean x) : s.Clean (-x) := by
  obtain ⟨a,b,hb,ex⟩ := hx
  exact ⟨-a,b,hb,by simp [ex]⟩

theorem Clean.mul (hx : s.Clean x) (hy : s.Clean y) : s.Clean (x*y) := by
  obtain ⟨a,b,hb,ex⟩ := hx
  obtain ⟨c,d,hd,ey⟩ := hy
  refine ⟨a*c,b*d,hb.mul_right hd,?_⟩
  push_cast
  rw [← ex,← ey]
  ring

theorem Clean.pow (hx : s.Clean x) (n : ℕ) : s.Clean (x^n) := by
  induction n with
  | zero => simpa using Clean.int s 1
  | succ n ih => rw [pow_succ]; exact ih.mul hx

theorem Clean.period (s : Scale) {n : ℕ} (pos : 0<n) : s.Clean (1-s.r^n)⁻¹ := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have cp : IsCoprime s.p (s.q^(n+1)-s.p^(n+1)) := by
    rw [pow_succ s.p,sub_eq_add_neg,← neg_mul]
    exact s.coprime.pow_right.add_mul_right_right _
  refine ⟨s.q^(n+1),s.q^(n+1)-s.p^(n+1),cp,?_⟩
  push_cast
  have clear : (s.q:ℚ)^(n+1)-s.p^(n+1) =
      (1-s.r^(n+1))*s.q^(n+1) := by
    rw [sub_mul,one_mul,mul_comm (s.r^_),←mul_pow,s.balance]
  rw [clear,inv_mul_cancel_left₀ (s.ne_one pos)]

private theorem lift (hx : s.Clean x) {z : ℤ} (eq : s.r*x=z) :
    ∃ m : ℤ, x=s.q*m := by
  obtain ⟨a,b,hb,ex⟩ := hx
  have cle : (s.p:ℚ)*a=s.q*(z*b:ℤ) := by
    rw [← ex, ← s.balance]
    push_cast
    rw [← eq]
    ring
  have cross : s.p*a=s.q*(z*b) := by exact_mod_cast cle
  have dv : s.p ∣ z :=
    hb.dvd_of_dvd_mul_right (s.coprime.dvd_of_dvd_mul_left ⟨a,cross.symm⟩)
  obtain ⟨m,rfl⟩ := dv
  refine ⟨m,mul_left_cancel₀ (show s.r≠0 by linarith [s.big]) ?_⟩
  rw [eq,← mul_assoc,mul_comm s.r,s.balance,Int.cast_mul]

/-- A digit stream with a rational value at every rotation. -/
structure Stream (s : Scale) where
  /-- Signed coefficient at the given index. -/
  digit : ℕ → ℤ
  /-- Evaluation of the tail starting at that index. -/
  val : ℕ → ℚ
  step : ∀ t, val t=digit t+s.r*val (t+1)
  clean : ∀ t, s.Clean (val t)

namespace Stream
variable (w : s.Stream)

private theorem carry (zero : w.val 0=0) :
    ∃ z : ℕ → ℤ, z 0=0 ∧ ∀ t, s.q*z t=w.digit t+s.p*z (t+1) := by
  have all (t : ℕ) : ∃ m : ℤ, w.val t=s.q*m := by
    induction t with
    | zero => exact ⟨0, by simp [zero]⟩
    | succ t ih =>
      obtain ⟨m,h⟩ := ih
      refine lift (w.clean _) (z := s.q*m-w.digit t) ?_
      push_cast
      linear_combination h - w.step t
  choose z hz using all
  refine ⟨z,?_,fun t => ?_⟩
  · have result : s.q*z 0=0 := by exact_mod_cast (hz 0).symm.trans zero
    exact (mul_eq_zero.mp result).resolve_left s.pos.ne'
  · have eq := w.step t
    rw [hz t,hz (t+1),← mul_assoc,mul_comm s.r,s.balance] at eq
    exact_mod_cast eq

/-- Only the upper digit bound is needed before the finite guesses stop. -/
theorem isolate (zero : w.val 0=0) (upper : ∀ t, w.digit t<s.q)
    (lower : ∃ n, ∀ t≥n, -s.q<w.digit t) (i : ℕ) : w.digit i=0 := by
  obtain ⟨z,base,eq⟩ := w.carry zero
  have pos := s.pos
  have high : s.q<s.p := by unfold p; omega
  have nonneg (t : ℕ) : 0≤z t := by
    induction t with
    | zero => omega
    | succ t ih =>
      by_contra! bad
      have lh := mul_nonneg pos.le ih
      have rh := mul_le_mul_of_nonneg_left (by omega : z (t+1)≤ -1) (by omega : 0≤s.p)
      rw [mul_neg_one] at rh
      have := eq t
      have := upper t
      omega
  have vanish (t : ℕ) : z t=0 := by
    by_contra bad
    have persists (a : ℕ) : 0<z (t+a) := by
      induction a with
      | zero => simp; have := nonneg t; omega
      | succ a ih =>
        have hp := mul_le_mul_of_nonneg_left (show 1≤z (t+a) from ih) pos.le
        rw [mul_one,eq] at hp
        have low := nonneg (t+a+1)
        have done : z (t+a+1)≠0 := fun h => by
          rw [h,mul_zero,add_zero] at hp
          exact (upper _).not_ge hp
        exact lt_of_le_of_ne low done.symm
    obtain ⟨n,late⟩ := lower
    have drop (a : ℕ) : z (t+(n+a)) + a ≤ z (t+n) := by
      induction a with
      | zero => simp
      | succ a ih =>
        let l := t+(n+a)
        have next : 0<z (l+1) := persists (n+a+1)
        have lt : z (l+1)<z l := by
          by_contra! wrong
          have cmp := mul_le_mul_of_nonneg_left wrong pos.le
          have gap := mul_le_mul_of_nonneg_left (show 1≤z (l+1) from next)
            (show 0≤s.p-s.q by omega)
          simp only [sub_mul,mul_one] at gap
          have more : s.q ≤ s.p-s.q := by unfold p; omega
          have := late l (by unfold l; omega)
          have := eq l
          omega
        change z (t+(n+(a+1))) < z (t+(n+a)) at lt
        omega
    have lt := drop ((z (t+n)).toNat+1)
    have := nonneg (t+(n+((z (t+n)).toNat+1)))
    omega
  simpa [vanish] using (eq i).symm

end Stream
end Scale
end MatrixMortality.Echo
