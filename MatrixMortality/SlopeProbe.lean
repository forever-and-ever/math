import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Two samples of a rational function on a unit circle

At a large value the logarithmic derivative almost adds under an
affine step. At two samples the first generator cancels in the
difference. The other has a fixed drift, in either time direction.
-/

namespace MatrixMortality.SlopeProbe

/-- One evaluation on the unit circle of the first multiplier. -/
structure Probe where
  /-- First multiplier. -/
  u : ℂ
  /-- Second multiplier. -/
  b : ℂ
  /-- Logarithmic slope (u/b) db/du. -/
  β : ℂ
  circle : ‖u‖ = 1

/-- First jet of an orbit point. -/
structure Jet where
  /-- Value at the sample. -/
  z : ℂ
  /-- Scaled derivative u dz/du. -/
  d : ℂ

/-- Logarithmic slope, used away from zeros. -/
noncomputable def Jet.log (x : Jet) := x.d / x.z

/-- Forward jet update: a kick is z ↦ bz+1, a plain step is z ↦ uz. -/
def Probe.step (p : Probe) (kick : Bool) (x : Jet) : Jet :=
  if kick then ⟨p.b*x.z+1, p.b*(x.d+p.β*x.z)⟩ else ⟨p.u*x.z, p.u*(x.d+x.z)⟩

/-- Walk in a direction where one kick can cost at most one in modulus. -/
def Probe.faces (p : Probe) (rev : Bool) : Prop :=
  if rev then ‖p.b‖ ≤ 1 else 1 ≤ ‖p.b‖

/-- Signed contribution of the second multiplier. -/
def Probe.drift (p : Probe) (rev : Bool) := if rev then -p.β else p.β

/-- One step read in the chosen time direction. -/
def Link (p : Probe) (rev kick : Bool) (x y : Jet) : Prop :=
  if rev then p.step kick y = x else p.step kick x = y

variable {p : Probe} {rev kick : Bool} {x y : Jet} {L R : ℝ}

private theorem loss (face : p.faces rev) (step : Link p rev kick x y) :
    ‖x.z‖ ≤ ‖y.z‖ + if kick then 1 else 0 := by
  cases rev <;> cases kick <;> simp only [Probe.faces, Link, Bool.false_eq_true,
    if_true, if_false, Probe.step] at face step ⊢
  · rw [← step]
    simp [p.circle]
  · rw [← step]
    have tri := norm_sub_le (p.b*x.z+1) 1
    rw [add_sub_cancel_right, Complex.norm_mul, norm_one] at tri
    exact (le_mul_of_one_le_left (norm_nonneg _) face).trans tri
  · rw [← step]
    simp [p.circle]
  · rw [← step]
    exact (norm_add_le _ _).trans (add_le_add (by
      rw [Complex.norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) face) norm_one.le)

private theorem scale (step : p.step false x = y) (hx : x.z ≠ 0) :
    y.log = x.log + 1 := by
  have unit : p.u ≠ 0 := norm_ne_zero_iff.mp (by rw [p.circle]; exact one_ne_zero)
  rw [← step]
  change p.u*(x.d+x.z)/(p.u*x.z) = x.d/x.z+1
  field_simp

private theorem shift (step : Link p rev false x y) (hx : x.z ≠ 0) (hy : y.z ≠ 0) :
    y.log-x.log = if rev then -1 else 1 := by
  cases rev with
  | false => rw [scale (p := p) step hx]; simp
  | true => rw [scale (p := p) step hy]; simp

private theorem noise (step : p.step true x = y) (hx : x.z ≠ 0)
    (hr : 0 < R) (hy : R+1 ≤ ‖y.z‖) (peak : ‖y.log‖ ≤ L) :
    ‖y.log-x.log-p.β‖ ≤ L/R := by
  have gap : R ≤ ‖y.z-1‖ := by
    have h := norm_sub_norm_le y.z 1
    rw [norm_one] at h
    linarith
  have nz : y.z ≠ 0 := norm_pos_iff.mp (by linarith)
  have law : (y.log-x.log-p.β)*(y.z-1) = -y.log := by
    have hv : y.z-1 = p.b*x.z := by rw [← step]; exact add_sub_cancel_right _ _
    have hd : y.d = p.b*(x.d+p.β*x.z) := by rw [← step]; rfl
    have ht : y.log*y.z = y.d := div_mul_cancel₀ _ nz
    have hu : x.log*x.z = x.d := div_mul_cancel₀ _ hx
    calc
      _ = y.log*y.z-y.log-(x.log+p.β)*(y.z-1) := by ring
      _ = -y.log := by rw [ht, hv, hd, ← hu]; ring
  refine (le_div_iff₀ hr).mpr ((mul_le_mul_of_nonneg_left gap (norm_nonneg _)).trans ?_)
  rw [← Complex.norm_mul, law, norm_neg]
  exact peak

private theorem deviation (step : Link p rev true x y) (hr : 0 < R)
    (hx : R+1 ≤ ‖x.z‖) (hy : R+1 ≤ ‖y.z‖) (a : ‖x.log‖ ≤ L) (b : ‖y.log‖ ≤ L) :
    ‖y.log-x.log-p.drift rev‖ ≤ L/R := by
  cases rev with
  | false => exact noise (p := p) step (norm_pos_iff.mp (by linarith)) hr hy b
  | true =>
    have h := noise (p := p) (x := y) (y := x) step (norm_pos_iff.mp (by linarith)) hr hx a
    rw [show y.log-x.log-p.drift true = -(x.log-y.log-p.β) by
      change y.log-x.log- -p.β = _
      ring, norm_neg]
    exact h

/-- A common word at the two samples, with a bound on every derivative.
The far endpoint is small at one of the two samples. -/
inductive Walk (s : Bool → Probe) (rev : Bool) (R L : ℝ) : (Bool → Jet) → Prop
  | stop {a} (endAt : ∃ i, ‖(a i).z‖ < R+1) : Walk s rev R L a
  | next {a b} (bound : ∀ i, ‖(a i).d‖ ≤ L*R) (kick : Bool)
      (step : ∀ i, Link (s i) rev kick (a i) (b i)) (tail : Walk s rev R L b) :
      Walk s rev R L a

variable {s : Bool → Probe} {a b : Bool → Jet}

private noncomputable def contrast (a : Bool → Jet) := (a false).log - (a true).log

private def spread (s : Bool → Probe) (rev : Bool) :=
  (s false).drift rev - (s true).drift rev

private theorem Walk.logs (path : Walk s rev R L a) (hr : 0 < R) (hl : 0 ≤ L)
    (large : ∀ i, R+1 ≤ ‖(a i).z‖) : ∀ i, ‖(a i).log‖ ≤ L := by
  cases path with
  | stop endAt =>
    obtain ⟨i, hi⟩ := endAt
    exact (not_lt_of_ge (large i) hi).elim
  | next bound _ _ _ =>
    intro i
    have h : R ≤ ‖(a i).z‖ := by linarith [large i]
    rw [Jet.log, Complex.norm_div]
    exact (div_le_iff₀ (hr.trans_le h)).mpr ((bound i).trans (mul_le_mul_of_nonneg_left h hl))

private theorem Walk.budget (path : Walk s rev R L a)
    (hr : 0 < R) (hl : 0 ≤ L) (face : ∀ i, (s i).faces rev) (n : ℕ)
    (start : ∀ i, R+1+n ≤ ‖(a i).z‖) :
    ‖contrast a + (n : ℂ)*spread s rev‖ ≤ 2*L+n*(2*(L/R)) := by
  induction path generalizing n with
  | stop endAt =>
    obtain ⟨i, hi⟩ := endAt
    linarith [start i]
  | @next a b bound kick step tail ih =>
    have ha (i) : R+1 ≤ ‖(a i).z‖ := by linarith [start i]
    have la := (Walk.next bound kick step tail).logs hr hl ha
    cases n with
    | zero =>
      have h := (norm_sub_le (a false).log (a true).log).trans (add_le_add (la false) (la true))
      simpa [contrast, two_mul] using h
    | succ n =>
      have walk (i) := loss (face i) (step i)
      cases kick with
      | false =>
        have hb (i) : R+1+n.succ ≤ ‖(b i).z‖ := by
          simpa using (start i).trans (walk i)
        have eq (i) := shift (step i) (norm_pos_iff.mp (by linarith [ha i]))
          (norm_pos_iff.mp (by linarith [hb i]))
        have h : contrast a = contrast b := by
          unfold contrast
          linear_combination (eq true) - (eq false)
        rw [h]
        exact ih n.succ hb
      | true =>
        have hb (i) : R+1+n ≤ ‖(b i).z‖ := by
          have h := (start i).trans (walk i)
          rw [if_pos rfl, Nat.cast_succ] at h
          linarith
        have high (i) : R+1 ≤ ‖(b i).z‖ := by linarith [hb i]
        have lb := tail.logs hr hl high
        have dev (i) := deviation (step i) hr (ha i) (high i) (la i) (lb i)
        let e (i) := (b i).log-(a i).log-(s i).drift rev
        have err : ‖e false-e true‖ ≤ L/R + L/R :=
          (norm_sub_le _ _).trans (add_le_add (dev false) (dev true))
        have eq : contrast a + (n.succ : ℂ)*spread s rev =
            (contrast b + (n : ℂ)*spread s rev) - (e false-e true) := by
          unfold contrast spread e
          rw [Nat.cast_succ]
          ring
        rw [eq]
        refine (norm_sub_le _ _).trans ((add_le_add (ih n hb) err).trans ?_)
        rw [Nat.cast_succ]
        exact le_of_eq (by ring)

/-- A large simultaneous excursion bounds the separation of the slopes.
The estimate is independent of the number of intervening multiplications by u. -/
theorem separation {n : ℕ} (hn : 0 < n) (hl : 0 ≤ L) (face : ∀ i, (s i).faces rev)
    (path : Walk s rev n L a) (start : ∀ i, 2*(n : ℝ)+1 ≤ ‖(a i).z‖) :
    (n : ℝ)*‖(s false).β - (s true).β‖ ≤ 6*L := by
  have hr : 0 < (n : ℝ) := by exact_mod_cast hn
  have run := path.budget hr hl face n (fun i => by linarith [start i])
  have logs := path.logs hr hl (fun i => by linarith [start i])
  have cap : ‖contrast a‖ ≤ L+L :=
    (norm_sub_le _ _).trans (add_le_add (logs false) (logs true))
  have abs : ‖spread s rev‖ = ‖(s false).β - (s true).β‖ := by
    cases rev with
    | false => rfl
    | true =>
      have flip : spread s true = -((s false).β - (s true).β) := by
        change -(s false).β - -(s true).β = _
        ring
      rw [flip, norm_neg]
  have bound := (norm_sub_le _ _).trans (add_le_add run cap)
  rw [add_sub_cancel_left, Complex.norm_mul, Complex.norm_natCast, abs] at bound
  exact bound.trans (le_of_eq (by field_simp; ring))

end MatrixMortality.SlopeProbe
