import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.LinearCombination
import MatrixMortality.ClockLoss

/-!
# Clocks with coincident reductions

At a peak of coefficient size, a change with a large off-centre
entry forces both reduced rows to agree. Between two such changes
the remaining bridges add the same multiple of the row difference
to both rows. Returning to equal rows forces a vanishing sum of
weights for every reweighting preserving subset-sum ties.
-/

namespace MatrixMortality.ClockChorus

section Chart

variable {K : Type*} [Field K]

/-- A chart at x with axes x+δ and x. The equal pair represents infinity. -/
def view (x δ f g : K) : K × K := (δ*f + x*(f-g), f-g)

/-- Express a bridge between two charts of the same diameter. -/
theorem transport {a b c d x y δ w : K} (offset : δ*w = a*x+b-y*(c*x+d))
    (f g : K) :
    let h := view x δ f g
    let u := (a-y*c)*f + w*(f-g)
    let v := u - (δ*c*f + (c*x+d)*(f-g))
    view y δ u v = (a*h.1+b*h.2, c*h.1+d*h.2) := by
  dsimp only [view]
  refine Prod.ext ?_ ?_
  · dsimp only
    linear_combination (f-g) * offset
  · dsimp only
    ring

/-- When a large displacement does not increase the peak, the input
coefficient lies on the equal-row line modulo the maximal ideal.
Apply also to the inverse bridge for the other edge of a peak. -/
theorem collision {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {N : AbsoluteValue K R} (ultra : IsNonarchimedean N)
    {s w f g : K} (small : N s ≤ 1) (large : 1 < N w) (left : N f ≤ 1)
    (bound : N (s*f + w*(f-g)) ≤ 1) : N (f-g) < 1 := by
  have paid : N (w*(f-g)) ≤ 1 := by
    have back : N (-(s*f)) ≤ 1 := by
      rw [N.map_neg, N.map_mul]
      exact mul_le_one₀ small (N.nonneg f) left
    calc
      N (w*(f-g)) = N (s*f + w*(f-g) + -(s*f)) := by ring_nf
      _ ≤ 1 := (ultra _ _).trans (max_le bound back)
  have cost : N w * N (f-g) ≤ 1 := (N.map_mul _ _).symm.le.trans paid
  by_contra! high
  exact large.not_ge ((le_mul_of_one_le_right (N.nonneg w) high).trans cost)

end Chart

open Polynomial

variable {K : Type*} [Field K]

/-- A subset of the shifts, with its original length and its new weight. -/
inductive Pick : List (ℕ × K) → ℕ → K → Prop where
  | empty : Pick [] 0 0
  | skip {l n w} (m : ℕ) (v : K) : Pick l n w → Pick ((m,v)::l) n w
  | take {l n w} (m : ℕ) (v : K) : Pick l n w → Pick ((m,v)::l) (n+m) (w+v)

/-- The two rows after any word in shifts and reduced bridges.
Weights are auxiliary: they do not enter the polynomial operations. -/
inductive Run : List (ℕ × K) → K[X] → K[X] → Prop where
  | start : Run [] 1 1
  | delay {l f g} (m : ℕ) (v : K) : Run l f g → Run ((m,v)::l) (X^m*f) g
  | cross {l f g} (a : K) : Run l f g →
      Run l (f+C a*(f-g)) (g+C a*(f-g))

private inductive Packet (l : List (ℕ × K)) : K[X] → K → K → Prop where
  | atom {n w} (x : K) : Pick l n w → Packet l (monomial n x) x (x*w)
  | blend {f g s t u v} (a : K) : Packet l f s t → Packet l g u v →
      Packet l (f+C a*g) (s+a*u) (t+a*v)

variable {l : List (ℕ × K)} {f g : K[X]} {s t : K}

private theorem Packet.skip (m : ℕ) (w : K) (p : Packet l f s t) :
    Packet ((m,w)::l) f s t := by
  induction p with
  | atom x h => exact .atom x (.skip m w h)
  | blend a _ _ ih jh => exact .blend a ih jh

private theorem Packet.take (m : ℕ) (w : K) (p : Packet l f s t) :
    Packet ((m,w)::l) (X^m*f) s (t+s*w) := by
  induction p with
  | atom x h =>
    rw [X_pow_mul_monomial, ← mul_add]
    exact .atom x (.take m w h)
  | @blend f g s t u v a _ _ ih jh =>
    rw [mul_add, mul_left_comm (X^m) (C a),
      show t+a*v+(s+a*u)*w = t+s*w+a*(v+u*w) by ring]
    exact .blend a ih jh

private theorem Packet.read (p : Packet l f s t)
    (weight : ℕ → K) (ties : ∀ n w, Pick l n w → weight n = w) :
    lsum (fun i => LinearMap.mulRight K (weight i)) f = t := by
  induction p with
  | @atom n w x h =>
    rw [lsum_apply, sum_monomial_index _ _ (by simp)]
    exact congrArg (x * ·) (ties n w h)
  | blend a _ _ ih jh =>
    rw [C_mul', map_add, map_smul, ih, jh, smul_eq_mul]

private theorem Run.moments (path : Run l f g) :
    ∃ s t : K, Packet l f 1 s ∧ Packet l g 1 t ∧ s-t = (l.map Prod.snd).sum := by
  induction path with
  | start =>
    have init : Packet ([] : List (ℕ × K)) 1 1 0 := by
      simpa only [monomial_zero_left, map_one, mul_zero] using
        (Packet.atom (1 : K) Pick.empty)
    exact ⟨0, 0, init, init, sub_self _⟩
  | delay m w _ ih =>
    obtain ⟨s, t, top, bot, diff⟩ := ih
    refine ⟨s+1*w, t, top.take m w, bot.skip m w, ?_⟩
    rw [List.map_cons, List.sum_cons, ← diff]
    dsimp only
    ring
  | @cross l f g a _ ih =>
    obtain ⟨s, t, top, bot, diff⟩ := ih
    have gap : Packet l (f-g) 0 (s-t) := by
      simpa only [map_neg, map_one, neg_one_mul, add_neg_cancel, sub_eq_add_neg] using
        (Packet.blend (-1) top bot)
    have add {h : K[X]} {r : K} (part : Packet l h 1 r) :
        Packet l (h+C a*(f-g)) 1 (r+a*(s-t)) := by
      simpa only [mul_zero, add_zero] using Packet.blend a part gap
    exact ⟨_, _, add top, add bot, by rw [add_sub_add_right_eq_sub, diff]⟩

/-- Every assignment of weights respecting all ties between subset
sums of the shift lengths totals zero in the residue field. -/
theorem echo (path : Run l f f)
    (weight : ℕ → K) (ties : ∀ n w, Pick l n w → weight n = w) :
    (l.map Prod.snd).sum = 0 := by
  obtain ⟨s, t, top, bot, diff⟩ := path.moments
  exact diff.symm.trans (sub_eq_zero.mpr
    ((top.read weight ties).symm.trans (bot.read weight ties)))

end MatrixMortality.ClockChorus
