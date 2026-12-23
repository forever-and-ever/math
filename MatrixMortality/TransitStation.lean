import MatrixMortality.TransitSwitch

/-!
# Entering and leaving the clean region

Use V words with arbitrary positive exponents. One word at the
target runs forward from a suitably chosen prime parameter; the
source needs two or three, depending on orientation.
-/

namespace MatrixMortality.Transit.Lane

open PowerSlice

variable {l : Lane} {p w : ℤ} {r s h t : ℕ}

/-- The multiplier of the signed denominator parameter at each B. -/
structure Dial (l : Lane) (t : ℕ) : Prop where
  left : (l.b : ℤ)*t ≡ 1 [ZMOD (l.a : ℤ)]
  right : (t : ℤ) ≡ l.a [ZMOD (l.b : ℤ)]

private theorem divide {u x M : ℤ} (unit : IsCoprime u M) (free : IsCoprime x M) :
    ∃ y : ℤ, IsCoprime y M ∧ u*y ≡ x [ZMOD M] := by
  obtain ⟨a, b, h⟩ := unit
  have hit : u*(a*x) ≡ x [ZMOD M] := by
    refine Int.modEq_iff_add_fac.mpr ⟨b*x, ?_⟩
    linear_combination -x * h
  exact ⟨_, (coprimeOfMod hit.symm free).of_mul_left_right, hit⟩

theorem dial (l : Lane) : ∃ t : ℕ, l.Dial t := by
  obtain ⟨u, free, hit⟩ := divide l.apart.symm isCoprime_one_left
  obtain ⟨t, -, -, left, right⟩ := splitPrime (by exact_mod_cast l.apos)
    l.live l.apart free l.apart 0
  exact ⟨t, ((left.mul_left _).trans hit), right⟩

theorem Dial.unit (clock : l.Dial t) : IsCoprime (t : ℤ) (l.n : ℤ) := by
  rw [l.prod]
  exact (coprimeOfMod clock.left.symm isCoprime_one_left).of_mul_left_right.mul_right
    (coprimeOfMod clock.right.symm l.apart)

private theorem Dial.late (clock : l.Dial t) (k lag : ℕ) :
    ∃ h : ℕ, 1 ≤ h ∧ (t : ℤ)^(h+lag) ≡ (t : ℤ)^k [ZMOD (l.n : ℤ)] := by
  have pos := Nat.totient_pos.mpr (show 0 < l.n by have := l.slope; omega)
  have high := Nat.le_mul_of_pos_left (lag+1) pos
  let h := k + l.n.totient * (lag+1) - lag
  refine ⟨h, by unfold h; omega, ?_⟩
  rw [show h+lag = k + l.n.totient * (lag+1) by unfold h; omega, pow_add]
  have full := period clock.unit (h := l.n.totient * (lag+1)) (dvd_mul_right ..)
  simpa using full.mul_left ((t : ℤ)^k)

private theorem aim (clock : l.Dial t)
    (target : (s : ℤ) ≡ -(t : ℤ)^h*r [ZMOD (l.n : ℤ)]) :
    (l.b : ℤ)^h*s ≡ -(r : ℤ) [ZMOD (l.a : ℤ)] ∧
    (s : ℤ) ≡ -(l.a : ℤ)^h*r [ZMOD (l.b : ℤ)] := by
  have split : (s : ℤ) ≡ -(t : ℤ)^h*r [ZMOD (l.a : ℤ)*l.b] := by
    rw [← l.prod]
    exact target
  have low : (l.b : ℤ)^h * (-(t : ℤ)^h*r) ≡ -(r : ℤ) [ZMOD (l.a : ℤ)] := by
    rw [← mul_assoc, mul_neg, ← mul_pow]
    simpa using ((clock.left.pow h).neg.mul_right (r : ℤ))
  exact ⟨((split.of_mul_right _).mul_left _).trans low,
    (split.of_mul_left _).trans ((clock.right.pow h).neg.mul_right _)⟩

private theorem depart (here : l.Station p r) (clock : l.Dial t) :
    ∃ (z : ℤ) (s : ℕ), Hit l.n p ((l.b : ℤ)*r) z ((l.b : ℤ)*s) ∧
      l.Launch z s ∧ IsCoprime z (s : ℤ) ∧ (s : ℤ) ≡ -(t : ℤ)*r [ZMOD (l.n : ℤ)] := by
  have rb : IsCoprime (l.b : ℤ) (r : ℤ) := by
    have factor : (l.b : ℤ) ∣ l.n := by rw [l.prod]; exact dvd_mul_left ..
    exact (here.free.of_isCoprime_of_dvd_right factor).symm
  obtain ⟨v, vr, hit⟩ := divide rb here.unit
  let size := ((l.a : ℤ)*p + ((l.n : ℤ)-1)*r).toNat
  obtain ⟨s, large, prime, tag, sv⟩ := splitPrime (by have := l.slope; omega) here.pos
    here.free.symm (clock.unit.neg_left.mul_left here.free) vr (l.level + size)
  have clean : IsCoprime (s : ℤ) (l.level : ℤ) :=
    (primeAvoids prime (Int.natCast_ne_zero.mpr l.levelPos.ne') (by omega)).symm
  have step := aim clock (h := 1) (s := s) (by simpa using tag)
  obtain ⟨z, word, next, zs, -⟩ := reverseLeg here prime.pos clean (le_refl 1)
    (by unfold size at large; omega) step.1 step.2 (by simpa using (sv.mul_left _).trans hit)
  exact ⟨z, s, word, next, zs, tag⟩

/-- Choose a single V word and a final translation entering an arbitrary
stationary target, even if its denominator shares primes with n−1. -/
private theorem approach (there : l.Station w s) (clock : l.Dial t) :
    ∃ (z : ℤ) (u : ℕ), Hit l.n z ((l.b : ℤ)*u) w ((l.b : ℤ)*s) ∧
      l.Launch z u ∧ IsCoprime z (u : ℤ) ∧ (t : ℤ)*u ≡ -(s : ℤ) [ZMOD (l.n : ℤ)] := by
  have aS : IsCoprime (s : ℤ) (l.a : ℤ) := there.free.of_isCoprime_of_dvd_right
    (by rw [l.prod]; exact dvd_mul_right ..)
  have sB : IsCoprime (s : ℤ) (l.b : ℤ) := there.free.of_isCoprime_of_dvd_right
    (by rw [l.prod]; exact dvd_mul_left ..)
  have bw := (coprimeOfMod there.slot.symm sB).of_mul_left_right
  have right : IsCoprime (-w) ((l.b*s : ℕ) : ℤ) := by
    rw [Nat.cast_mul]
    exact (bw.mul_right there.primitive).neg_left
  have apart : IsCoprime (l.a : ℤ) ((l.b*s : ℕ) : ℤ) := by
    rw [Nat.cast_mul]
    exact l.apart.mul_right aS.symm
  have live := Nat.mul_pos l.live there.pos
  obtain ⟨u, high, prime, ua, ubs⟩ := splitPrime (by exact_mod_cast l.apos)
    live apart (l.apart.symm.neg_left.mul_left aS) right (l.level + l.b*s + w.natAbs)
  have us : (u : ℤ) ≡ -w [ZMOD (l.b : ℤ)*s] := by simpa using ubs
  have clean : IsCoprime (u : ℤ) (l.level : ℤ) :=
    (primeAvoids prime (Int.natCast_ne_zero.mpr l.levelPos.ne') (by omega)).symm
  obtain ⟨k, hk⟩ := Int.modEq_iff_add_fac.mp ua.symm
  let z := k - (l.b : ℤ)*u
  have val : (l.a : ℤ)*z = (l.b : ℤ)*s - ((l.n : ℤ)-1)*u := by
    rw [l.prod]
    unfold z
    linear_combination -hk
  have slot : (l.a : ℤ)*z ≡ u [ZMOD (l.b : ℤ)] := by
    refine Int.modEq_iff_add_fac.mpr ⟨l.a*(u : ℤ)-s, ?_⟩
    rw [val, l.prod]
    ring
  have small : (l.b : ℤ)*s ≡ l.a*z [ZMOD (u : ℤ)] :=
    Int.modEq_iff_add_fac.mpr ⟨1-l.n, by rw [val]; ring⟩
  have bs : IsCoprime ((l.b : ℤ)*s) (u : ℤ) :=
    primeAvoids prime (by exact_mod_cast live.ne') (by
      rw [← Nat.cast_mul, Int.natAbs_natCast]
      omega)
  have primitive := (coprimeOfMod small bs).of_mul_left_right
  have aTag : (t : ℤ)*u ≡ -(s : ℤ) [ZMOD (l.a : ℤ)] := by
    refine (ua.mul_left (t : ℤ)).trans ?_
    rw [← mul_assoc, mul_neg, mul_comm (t : ℤ)]
    simpa using clock.left.neg.mul_right (s : ℤ)
  have bTag : (t : ℤ)*u ≡ -(s : ℤ) [ZMOD (l.b : ℤ)] := by
    refine (clock.right.mul (us.of_mul_right _)).trans ?_
    simpa using there.slot.neg
  have raw : Hit l.n z ((l.b : ℤ)*u) (-(u : ℤ)-l.b*s) ((l.b : ℤ)*s) := by
    refine ⟨-(l.b : ℤ), neg_ne_zero.mpr l.bpos.ne', ?_⟩
    have step := (Run.start (n := l.n) (p := z) (q := (l.b : ℤ)*u)).shift.bend
    have top : (l.n : ℤ)*(z+(l.b : ℤ)*u) = -(l.b : ℤ)*(-(u : ℤ)-l.b*s) := by
      rw [l.prod, show z + (l.b : ℤ)*u = k by unfold z; ring]
      linear_combination -(l.b : ℤ)*hk
    have realized : Run l.n z ((l.b : ℤ)*u) (-(l.b : ℤ)*(-(u : ℤ)-l.b*s))
        (l.b*u - -(l.b : ℤ)*(-(u : ℤ)-l.b*s)) := top ▸ step
    convert realized using 1
    ring
  have close : -(u : ℤ)-l.b*s ≡ w [ZMOD (l.b : ℤ)*s] := by
    simpa using us.neg
  refine ⟨z, u, raw.finish (by exact_mod_cast live) (by omega) close,
    ⟨prime.pos, clean, slot⟩, primitive, ?_⟩
  rw [l.prod]
  exact merge l.apart aTag bTag

private theorem closeGap (sieve : SquareSieve) (start : l.Launch p r)
    (endPt : l.Launch w s) (pr : IsCoprime p (r : ℤ)) (ws : IsCoprime w (s : ℤ))
    (clock : l.Dial t) (long : 1 ≤ h)
    (tag : (s : ℤ) ≡ -(t : ℤ)^h*r [ZMOD (l.n : ℤ)]) :
    Hit l.n p ((l.b : ℤ)*r) w ((l.b : ℤ)*s) := by
  have here := start.station pr
  obtain ⟨v, vr, hit⟩ := divide (start.br.pow_left (m := h)) here.unit
  obtain ⟨u, high, prime, us, uv⟩ := splitPrime l.levelPos start.pos start.clean.symm
    endPt.clean vr ((l.a : ℤ)*p + ((l.n : ℤ)-1)*r).toNat
  have matchU := (us.of_dvd l.ndiv).trans tag
  have step := aim clock matchU
  obtain ⟨z, left, next, zu, -⟩ := reverseLeg here prime.pos (coprimeOfMod us.symm endPt.clean)
    long (by omega) step.1 step.2 ((uv.mul_left _).trans hit)
  exact left.trans (connect sieve next endPt zu ws us)

/-- Sufficiency of the signed denominator test throughout a stationary
region with a > 1. The complementary region follows by reflection. -/
theorem stationary (sieve : SquareSieve) (start : l.Station p r) (finish : l.Station w s)
    (clock : l.Dial t) (k : ℕ)
    (color : (s : ℤ) ≡ (t : ℤ)^k*r [ZMOD (l.n : ℤ)] ∨
      (s : ℤ) ≡ -(t : ℤ)^k*r [ZMOD (l.n : ℤ)]) :
    Hit l.n p ((l.b : ℤ)*r) w ((l.b : ℤ)*s) := by
  obtain ⟨z, u, tail, last, zu, tu⟩ := approach finish clock
  obtain ⟨v, i, first, one, vi, ir⟩ := depart start clock
  refine first.trans (Hit.trans ?_ tail)
  rcases color with pos | neg
  · obtain ⟨y, j, second, two, yj, ji⟩ := depart (one.station vi) clock
    obtain ⟨h, long, same⟩ := clock.late k 3
    refine second.trans (closeGap sieve two last yj zu clock long (cancelMod clock.unit ?_))
    refine (tu.trans pos.neg).trans ?_
    have replace := (ji.trans (ir.mul_left _)).mul_left (-(t : ℤ)^h)
    refine Int.ModEq.trans ?_ (replace.mul_left (t : ℤ)).symm
    convert (same.mul_right (r : ℤ)).neg.symm using 1
    ring
  · obtain ⟨h, long, same⟩ := clock.late k 2
    refine closeGap sieve one last vi zu clock long (cancelMod clock.unit ?_)
    refine (tu.trans neg.neg).trans ?_
    refine Int.ModEq.trans ?_ ((ir.mul_left (-(t : ℤ)^h)).mul_left (t : ℤ)).symm
    rw [neg_mul, neg_neg]
    convert (same.mul_right (r : ℤ)).symm using 1
    ring

end MatrixMortality.Transit.Lane
