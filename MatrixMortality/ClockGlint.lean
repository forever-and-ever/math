import Mathlib.Tactic.Ring
import MatrixMortality.ClockMesh

/-!
# The largest coefficients after reduction

Discarding the smaller coefficients at a finite place can lose the
constant term in both rows. Take the first occupied position instead.
If only the bottom row occurs there, use spacing forwards. Otherwise
run the width inequality backwards.
-/

namespace MatrixMortality.ClockGlint

open ClockMesh

/-- Two finite rows, with the exact left edge and width of their
combined support. -/
structure Layer (K : Type) [Field K] where
  /-- Coefficients on the repelling axis. -/
  top : ℕ → K
  /-- Coefficients on the attracting axis. -/
  bot : ℕ → K
  /-- Least exponent present on either axis. -/
  start : ℕ
  /-- Difference between the last and first occupied exponents. -/
  width : ℕ
  first : top start ≠ 0 ∨ bot start ≠ 0
  last : top (start+width) ≠ 0 ∨ bot (start+width) ≠ 0
  bounds : ∀ i, top i ≠ 0 ∨ bot i ≠ 0 → start ≤ i ∧ i ≤ start+width

variable {K : Type} [Field K]

/-- Spacing is measured separately in each row from the common origin. -/
def Layer.mesh (x : Layer K) (n : ℕ) :=
  Spaced n (fun i => x.top (x.start+i)) ∧ Spaced n (fun i => x.bot (x.start+i))

/-- A reduced bridge and a strictly positive shift. The bottom corner
is a unit before reduction, and a reduced fork is excluded. -/
structure Shift (x y : Layer K) where
  /-- Weight from repeller to repeller. Zero means a drop. -/
  a : K
  /-- Weight from attractor to repeller. -/
  b : K
  /-- Weight from repeller to attractor. -/
  c : K
  /-- Weight from attractor to attractor. -/
  d : K
  /-- Number of positions gained by the repelling row. -/
  k : ℕ
  det : a*d ≠ b*c
  unit : d ≠ 0
  guard : b = 0 → c = 0
  pos : 0 < k
  blank : ∀ i < k, y.top i = 0
  up : ∀ i, y.top (i+k) = a*x.top i + b*x.bot i
  down : ∀ i, y.bot i = c*x.top i + d*x.bot i

variable {x y z : Layer K}

namespace Shift

variable (s : Shift x y)

include s

private theorem survives {i : ℕ} (hit : x.top i ≠ 0 ∨ x.bot i ≠ 0) :
    y.top (i+s.k) ≠ 0 ∨ y.bot i ≠ 0 := by
  by_contra! lost
  rw [s.up, s.down] at lost
  have det := sub_ne_zero.mpr s.det
  rcases hit with hf | hg
  · refine mul_ne_zero det hf ?_
    linear_combination s.d * lost.1 - s.b * lost.2
  · refine mul_ne_zero det hg ?_
    linear_combination s.a * lost.2 - s.c * lost.1

private theorem fromTop {j : ℕ} (hit : y.top j ≠ 0) :
    x.start+s.k ≤ j ∧ j ≤ x.start+x.width+s.k := by
  have enough : s.k ≤ j := le_of_not_gt (fun h => hit (s.blank j h))
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' enough
  have source : x.top i ≠ 0 ∨ x.bot i ≠ 0 := by
    by_contra! lost
    exact hit (by rw [s.up, lost.1, lost.2, mul_zero, mul_zero, zero_add])
  obtain ⟨lo, hi⟩ := x.bounds i source
  exact ⟨Nat.add_le_add_right lo _, Nat.add_le_add_right hi _⟩

private theorem fromBottom {j : ℕ} (hit : y.bot j ≠ 0) :
    x.start ≤ j ∧ j ≤ x.start+x.width := by
  refine x.bounds j ?_
  by_contra! lost
  exact hit (by rw [s.down, lost.1, lost.2, mul_zero, mul_zero, zero_add])

private theorem span : x.start ≤ y.start ∧ x.start+x.width ≤ y.start+y.width := by
  constructor
  · rcases y.first with hit | hit
    · exact (Nat.le_add_right _ _).trans (s.fromTop hit).1
    · exact (s.fromBottom hit).1
  · rcases s.survives x.last with hit | hit
    · exact (Nat.le_add_right _ _).trans (y.bounds _ (.inl hit)).2
    · exact (y.bounds _ (.inr hit)).2

private theorem root (low : x.top x.start = 0) : x.start = y.start := by
  have nz : y.bot x.start ≠ 0 := by
    rw [s.down, low, mul_zero, zero_add]
    exact mul_ne_zero s.unit (x.first.resolve_left (not_not.mpr low))
  exact le_antisymm s.span.1 (y.bounds _ (.inr nz)).1

private def trimmed (low : x.top x.start = 0) :
    Step (fun i => x.top (x.start+i)) (fun i => x.bot (x.start+i))
      (fun i => y.top (y.start+i)) (fun i => y.bot (y.start+i)) where
  a := s.a
  b := s.b
  c := s.c
  d := s.d
  shift := s.k
  det := s.det
  base := low
  lead := x.first.resolve_left (not_not.mpr low)
  stays := s.unit
  guard h := .inl (s.guard h)
  top i := by rw [← s.root low, ← Nat.add_assoc, s.up]
  bottom i := by rw [← s.root low, s.down]

private theorem forward (low : x.top x.start = 0) :
    y.top y.start = 0 ∧ x.width ≤ y.width ∧ ∀ n, y.mesh n → x.mesh n := by
  have root := s.root low
  have first : y.top y.start = 0 := by
    by_contra hit
    have bound := (s.fromTop hit).1
    have pos := s.pos
    omega
  have rise := s.span.2
  exact ⟨first, by omega, fun _ gap => (s.trimmed low).spacing gap.1 gap.2⟩

private theorem backward (high : y.top y.start ≠ 0) :
    x.top x.start ≠ 0 ∧ y.width ≤ x.width ∧ (x.width = 0 → y.bot y.start = 0) := by
  have start := (s.fromTop high).1
  have pos := s.pos
  refine ⟨fun low => high (s.forward low).1, ?_, ?_⟩
  · rcases y.last with hit | hit
    · have bound := (s.fromTop hit).2
      omega
    · have bound := (s.fromBottom hit).2
      omega
  · intro flat
    by_contra hit
    have bound := (s.fromBottom hit).2
    omega

end Shift

/-- Further shifts, possibly none. -/
inductive Tail : Layer K → Layer K → Prop
  | nil {i : Layer K} : Tail i i
  | cons {i j l : Layer K} (head : Shift i j) (rest : Tail j l) : Tail i l

private theorem Tail.forward (t : Tail x y) (low : x.top x.start = 0) :
    x.width ≤ y.width ∧ ∀ n, y.mesh n → x.mesh n := by
  induction t with
  | nil => exact ⟨le_rfl, fun _ gap => gap⟩
  | cons head _ ih =>
    obtain ⟨first, rise, back⟩ := head.forward low
    obtain ⟨rise', back'⟩ := ih first
    exact ⟨rise.trans rise', fun n gap => back n (back' n gap)⟩

private theorem Tail.backward (t : Tail x y) (high : y.top y.start ≠ 0) :
    x.top x.start ≠ 0 ∧ y.width ≤ x.width ∧
      (x.width = 0 → x.bot x.start = 0 → y.bot y.start = 0) := by
  induction t with
  | nil => exact ⟨high, le_rfl, fun _ h => h⟩
  | cons head _ ih =>
    obtain ⟨first, fall, pass⟩ := ih high
    obtain ⟨first', fall', clear⟩ := head.backward first
    refine ⟨first', fall.trans fall', fun flat _ => pass ?_ (clear flat)⟩
    omega

/-- Each surviving output position comes from the input row by
multiplying the position by q/p, measured from the first column. -/
def Stretch (p q : ℕ) (f g : ℕ → K) : Prop :=
  ∀ j, g j ≠ 0 ↔ ∃ i, f i ≠ 0 ∧ p*j = q*i

namespace Stretch

variable {p q : ℕ} {f g : ℕ → K} (s : Stretch p q f g)

include s

private theorem start (pos : 0 < q) : f 0 = 0 ↔ g 0 = 0 := by
  constructor
  · intro hx
    by_contra nz
    obtain ⟨i, hit, eq⟩ := (s 0).mp nz
    have hi : i = 0 := (mul_eq_zero.mp (eq.symm.trans (mul_zero p))).resolve_left pos.ne'
    exact hit (hi ▸ hx)
  · intro hy
    by_contra nz
    exact ((s 0).mpr ⟨0, nz, by rw [mul_zero, mul_zero]⟩) hy

private theorem widen (prime : p.Coprime q) (n : ℕ) (h : Spaced (q^n) f) :
    Spaced (q^(n+1)) g := by
  intro i j hi hj
  obtain ⟨u, hu, iu⟩ := (s i).mp hi
  obtain ⟨v, hv, jv⟩ := (s j).mp hj
  have pitch := (h hu hv).mul_left' q
  rw [← iu, ← jv, ← Nat.pow_succ'] at pitch
  exact Nat.ModEq.cancel_left_of_coprime (prime.symm.pow_left (n+1)) pitch

end Stretch

/-- Endpoint support of a column seen at two different rates. -/
structure Faster (x z : Layer K) where
  /-- Reduced denominator of the stretch. -/
  p : ℕ
  /-- Reduced numerator of the stretch. -/
  q : ℕ
  pos : 0 < p
  rise : p < q
  prime : p.Coprime q
  width : p*z.width = q*x.width
  top : Stretch p q (fun i => x.top (x.start+i)) (fun j => z.top (z.start+j))
  bot : Stretch p q (fun i => x.bot (x.start+i)) (fun j => z.bot (z.start+j))

namespace Faster

variable (rate : Faster x z)

include rate

private theorem flat (fall : z.width ≤ x.width) : x.width = 0 := by
  by_contra nz
  have h := Nat.mul_lt_mul_of_pos_right rate.rise (Nat.pos_of_ne_zero nz)
  exact (Nat.mul_le_mul_left rate.p fall).not_gt (h.trans_eq rate.width.symm)

private theorem thin (pull : ∀ n, z.mesh n → x.mesh n) : z.mesh 0 := by
  have all (n : ℕ) : z.mesh (rate.q^n) := by
    induction n with
    | zero =>
      rw [pow_zero]
      constructor
      · intro i j _ _
        simp only [Nat.ModEq, Nat.mod_one]
      · intro i j _ _
        simp only [Nat.ModEq, Nat.mod_one]
    | succ n ih =>
      obtain ⟨up, down⟩ := pull _ ih
      exact ⟨rate.top.widen rate.prime n up, rate.bot.widen rate.prime n down⟩
  have clear {f : ℕ → K} (h : ∀ n, Spaced (rate.q^n) f) : Spaced 0 f := by
    intro i j hi hj
    have big : max i j < rate.q^(max i j) :=
      Nat.lt_pow_self (lt_of_le_of_lt rate.pos rate.rise)
    have eq := (h _ hi hj).eq_of_lt_of_lt ((le_max_left i j).trans_lt big)
      ((le_max_right i j).trans_lt big)
    exact eq ▸ Nat.ModEq.refl _
  exact ⟨clear (fun n => (all n).1), clear (fun n => (all n).2)⟩

end Faster

/-- Cutting the circuit at any chosen shift proves that its first
bridge does not take the repeller to the attractor. -/
theorem noDrop (s : Shift x y) (t : Tail y z) (rate : Faster x z) : s.a ≠ 0 := by
  by_cases low : x.top x.start = 0
  · obtain ⟨base, _, back⟩ := s.forward low
    obtain ⟨rise, back'⟩ := t.forward base
    have noTurn : s.b = 0 := by
      by_cases zero : x.width = 0
      · have flat : z.width = 0 := (mul_eq_zero.mp
          (rate.width.trans (by rw [zero, mul_zero]))).resolve_left rate.pos.ne'
        by_contra hit
        have live : y.top (x.start+s.k) ≠ 0 := by
          rw [s.up, low, mul_zero, zero_add]
          exact mul_ne_zero hit (x.first.resolve_left (not_not.mpr low))
        have bound := (y.bounds _ (.inl live)).2
        have root := s.root low
        have pos := s.pos
        omega
      · have wide := Nat.pos_of_ne_zero zero
        have thin := back' 0 (rate.thin (fun n h => back n (back' n h)))
        have varies : ¬Ends 0 (fun i => x.top (x.start+i)) (fun i => x.bot (x.start+i)) :=
          fun bound => wide.not_ge (bound x.last)
        exact ((s.trimmed low).rigid thin.1 thin.2 varies).1
    exact fun h => s.det (by rw [h, noTurn, zero_mul, zero_mul])
  · have pos := rate.pos.trans rate.rise
    have high : z.top z.start ≠ 0 := mt (rate.top.start pos).mpr low
    obtain ⟨first, fall, pass⟩ := t.backward high
    obtain ⟨_, fall', clear⟩ := s.backward first
    have flat := rate.flat (fall.trans fall')
    have early : y.bot x.start = 0 := by
      by_contra hit
      have bound := (y.bounds _ (.inr hit)).1
      have start := (s.fromTop first).1
      have pos := s.pos
      omega
    have bottom : x.bot x.start = 0 := (rate.bot.start pos).mpr (pass (by omega) (clear flat))
    have kill : s.c = 0 := by
      rw [s.down, bottom, mul_zero, add_zero] at early
      exact (mul_eq_zero.mp early).resolve_right low
    exact fun h => s.det (by rw [h, kill, zero_mul, mul_zero])

/-- In this column the affine coordinate p/q is the reciprocal
of the distance from the common fixed point k². -/
def chart (k p q : K) : K × K := (k^2*p+q,p)

/-- The upper run after a lower run of step (k−1)/k².
The column is scaled by k². -/
def runs (k u v : K) (t : K × K) : K × K :=
  let down := k^2*t.2 + v*(k-1)*t.1
  (k^2*t.1 + u*down, down)

/-- Two clocks with common attractor k² and different second lines. -/
theorem shears (k p q : K) :
    runs k (k*(k-1)) 1 (chart k p q) =
      chart k (k^3*p+(k-1)*q) (k*q) ∧
    runs k (k^2-1) (k+1) (chart k p q) =
      chart k (k^4*p+(k^2-1)*q) q := by
  simp only [runs, chart, Prod.mk.injEq]
  exact ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩

end MatrixMortality.ClockGlint
