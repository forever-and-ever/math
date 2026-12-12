import MatrixMortality.Echo.Recorder
import MatrixMortality.Echo.Resonance

/-!
# Arbitrary suffixes

A repeated output position has at most one surviving pulse. This makes
the whole unknown future a bounded signed contribution beyond the queue.
-/

namespace MatrixMortality.Echo

namespace Scale
variable (s : Scale)

/-- Sign of a wait of length n. -/
def sign (n : ℕ) := (-1:ℤ)^n

theorem abs_sign (n : ℕ) : |sign n| = 1 := by simp [sign,abs_pow]

theorem cast_sign (n : ℕ) : (sign n:ℚ)=(-1:ℚ)^n := by simp [sign]

/-- Stream of the alternating pulses of an unrestricted list of waits. -/
def sounds : List ℕ → s.Stream
  | [] => Stream.finite s []
  | k::ks =>
    (((Stream.one s).add ((sounds ks).times (-1))).delay k).times (sign k)

theorem sounds_value (ks : List ℕ) : (s.sounds ks).val 0=pulse s.r ks := by
  induction ks with
  | nil => simp [pulse,sounds,Stream.finite,RationalBlock.value]
  | cons k ks ih =>
    simp only [sounds,Stream.times,Stream.delay_zero,Stream.add,ih,cast_sign,
      Int.cast_neg,Int.cast_one,pulse,Stream.one,Stream.finite,List.drop_zero,
      RationalBlock.value]
    rw [neg_pow]
    push_cast
    ring

private theorem first (ks : List ℕ) :
    (s.sounds ks).digit 0=0 ∨ (s.sounds ks).digit 0=1 := by
  induction ks with
  | nil => simp [sounds,Stream.finite,List.getD]
  | cons k ks ih =>
    cases k with
    | zero => rcases ih with h|h <;> simp [sounds,Stream.times,Stream.delay,Stream.add,
        Stream.single,sign,h]
    | succ k => simp [sounds,Stream.times,Stream.delay]

theorem sounds_bound (ks : List ℕ) : (s.sounds ks).Bound 1 := by
  induction ks with
  | nil =>
    intro i
    simp [sounds,Stream.finite,List.getD]
  | cons k ks ih =>
    have bound : ((Stream.one s).add ((s.sounds ks).times (-1))).Bound 1 := by
      intro i
      simp only [Stream.add,Stream.single,Stream.times]
      by_cases start : i=0
      · subst i
        rcases s.first ks with h|h <;> simp [h]
      · simpa [start] using ih i
    simpa [sounds,abs_sign] using (bound.delay k).times (sign k)

/-- A bounded representation, with no need to identify its individual digits. -/
def Has (x : ℚ) (m : ℤ) := ∃ w : s.Stream, w.val 0=x ∧ w.Bound m

namespace Has
variable {s : Scale} {x y : ℚ} {m n : ℤ}

theorem const (s : Scale) (a : ℤ) : s.Has a |a| := by
  refine ⟨(Stream.one s).times a,?_,fun i => ?_⟩
  · simp [Stream.times,Stream.one,Stream.finite,RationalBlock.value]
  · by_cases z : i=0 <;> simp [Stream.times,Stream.single,z]

theorem add (h : s.Has x m) (k : s.Has y n) : s.Has (x+y) (m+n) := by
  obtain ⟨a,rfl,sa⟩ := h
  obtain ⟨b,rfl,sb⟩ := k
  exact ⟨a.add b,rfl,sa.add sb⟩

theorem mul (h : s.Has x m) (a : ℤ) : s.Has (a*x) (|a| * m) := by
  obtain ⟨w,rfl,bound⟩ := h
  exact ⟨w.times a,rfl,bound.times a⟩

theorem signMul (h : s.Has x m) (i : ℕ) : s.Has ((-1:ℚ)^i*x) m := by
  simpa [cast_sign,abs_sign] using h.mul (sign i)

theorem delay (h : s.Has x m) (i : ℕ) : s.Has (s.r^i*x) m := by
  obtain ⟨w,rfl,bound⟩ := h
  exact ⟨w.delay i,by rw [Stream.delay_zero],bound.delay _⟩

theorem turn (h : s.Has x m) (i : ℕ) : s.Has ((-s.r)^i*x) m := by
  rw [neg_pow,mul_assoc]
  exact (h.delay i).signMul i

end Has
end Scale

namespace Beacon
open Scale
variable (p : Beacon) (s : Scale)

theorem bias_small : s.Has (p.bias s.r) p.b := by
  have mark : s.Has (1-s.r^p.b)⁻¹ 1 := by
    refine ⟨s.train p.b p.b_pos,s.train_first _ _,fun i => ?_⟩
    simp only [train,periodic]
    split <;> norm_num
  have word := (mark.delay (p.h+1)).mul p.b
  simp only [abs_of_nonneg (Int.natCast_nonneg _),mul_one,Int.cast_natCast,
    ← div_eq_mul_inv,← mul_div_assoc] at word
  exact word

/-- Contribution of the entire remote suffix, before delaying by the queue length. -/
def noise (j : ℕ) (ks : List ℕ) (u : ℕ) :=
  p.bias s.r + p.b*phase j + p.b*(-1:ℚ)^j*pulse s.r ks -
    p.bias s.r*(-1:ℚ)^j*gain s.r ks*(-s.r)^u

theorem noise_small (j : ℕ) (ks : List ℕ) (u : ℕ) : s.Has (p.noise s j ks u) (4*p.b) := by
  have bit : s.Has (p.b*phase j) p.b := by
    rcases (by omega : j%2=0 ∨ j%2=1) with h|h
    · have z : s.Has 0 (p.b:ℤ) := by
        refine ⟨Stream.finite s [],by simp [Stream.finite,RationalBlock.value],?_⟩
        intro i
        simp [Stream.finite,List.getD]
      simpa [phase,h] using z
    · simpa [phase,h] using Has.const s p.b
  have signal : s.Has (pulse s.r ks) 1 :=
    ⟨s.sounds ks,s.sounds_value _,s.sounds_bound _⟩
  have back := (((p.bias_small s).turn u).turn ks.sum).signMul ks.length
  have total := (((p.bias_small s).add bit).add ((signal.signMul j).mul p.b)).add
    ((back.signMul j).mul (-1))
  simp only [abs_of_nonneg (Int.natCast_nonneg _),Int.cast_natCast,Int.cast_neg,
    Int.cast_one,abs_neg,abs_one,one_mul,mul_one] at total
  unfold noise gain
  convert total using 1 <;> ring

end Beacon
end MatrixMortality.Echo
