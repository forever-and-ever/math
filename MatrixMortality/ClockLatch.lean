import MatrixMortality.CongruenceBlindOrbit

/-!
# Reading an exponent with two positive matrices

A step has two runs of lengths j and k following a fixed gate. A final
power of −8 certifies *every* earlier reading, not just the last one.
-/

namespace MatrixMortality.ClockLatch

open scoped Matrix
local notation "Plate" => CongruenceBlindOrbit.Square₂ ℚ
local notation "Q" => (-8 : ℚ)

/-- The orientation-reversing letter. -/
def left : Plate := !![1,3;11,1]

/-- The orientation-preserving letter. -/
def right : Plate := !![5,1;1,13]

/-- The line with scalar coordinate z. -/
def port (z : ℚ) : Fin 2 → ℚ := ![4*z+1,12*z-5]

/-- Projective incidence in this chart. -/
def Sends (M : Plate) (x y : ℚ) : Prop :=
  ∃ c : ℚ, c ≠ 0 ∧ M *ᵥ port x = c • port y

namespace Sends

variable {x y z : ℚ} {M N : Plate}

private theorem unique (a : Sends M x y) (b : Sends M x z) : y = z := by
  obtain ⟨c,nz,h⟩ := a
  obtain ⟨d,_,g⟩ := b
  have up := congrFun (h.symm.trans g) 0
  have dn := congrFun (h.symm.trans g) 1
  simp [port] at up dn
  have eq : c = d := by linear_combination 3/8 * up - 1/8 * dn
  subst d
  exact mul_left_cancel₀ nz (show c*y = c*z by linear_combination 1/4 * up)

private theorem chain (a : Sends M x y) (b : Sends N y z) : Sends (N*M) x z := by
  obtain ⟨c,nz,h⟩ := a
  obtain ⟨d,nd,g⟩ := b
  exact ⟨c*d, mul_ne_zero nz nd, by
    rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, g, smul_smul]⟩

private theorem same (x : ℚ) : Sends 1 x x :=
  ⟨1, one_ne_zero, by rw [Matrix.one_mulVec, one_smul]⟩

end Sends

private def gate : Plate := left*right*left*right
private def check : Plate := right*left*left*left*right
private def shift : Plate := left*left*right*right*left

private theorem gate_act {x : ℚ} (nz : x ≠ 0) :
    Sends gate x (1/4+(1-1/(4*x))) := by
  have g : gate = !![2304,1280;1792,2816] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [gate, left, right, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨4096*x, mul_ne_zero (by norm_num) nz, ?_⟩
  rw [g]
  funext i
  fin_cases i <;> simp [port, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> field_simp <;> ring

private theorem check_act (x : ℚ) (j : ℕ) :
    Sends (check^j) (1/4+x) (1/4+Q^j*x) := by
  induction j with
  | zero => simpa using Sends.same (1/4+x)
  | succ j ih =>
    have h : check = !![5120,9216;27648,23552] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [check, left, right, Matrix.mul_apply, Fin.sum_univ_two]
    rw [pow_succ']
    refine ih.chain ⟨-4096, by norm_num, ?_⟩
    rw [h, pow_succ]
    funext i
    fin_cases i <;> simp [port, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

private theorem shift_act (x : ℚ) (k : ℕ) : Sends (shift^k) x (Q^k*x) := by
  induction k with
  | zero => simpa using Sends.same x
  | succ k ih =>
    have h : shift = !![18944,4608;69120,9728] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [shift, left, right, Matrix.mul_apply, Fin.sum_univ_two]
    rw [pow_succ']
    refine ih.chain ⟨-4096, by norm_num, ?_⟩
    rw [h, pow_succ]
    funext i
    fin_cases i <;> simp [port, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- A proposed reading and an increment. -/
structure Step where
  /-- Proposed input exponent, read by powers of the check word. -/
  j : ℕ
  /-- Number of shifts to add after the check. -/
  k : ℕ
  positive : 0 < j

/-- Apply the gate, check the input and shift the output, in that order. -/
def Step.matrix (s : Step) : Plate := shift^s.k * (check^s.j * gate)

/-- Scalar action on a nonzero input in the register chart. -/
def Step.turn (s : Step) (x : ℚ) := Q^s.k * (1/4+Q^s.j*(1-1/(4*x)))

theorem Step.action (s : Step) {x : ℚ} (nz : x ≠ 0) : Sends s.matrix x (s.turn x) :=
  ((gate_act nz).chain (check_act _ s.j)).chain (shift_act _ s.k)

private theorem gap {m n : ℕ} (lt : m < n) : 8 * |Q^m| ≤ |Q^n| := by
  rw [abs_pow, abs_pow, show |Q| = 8 by norm_num, mul_comm, ← pow_succ]
  exact pow_le_pow_right₀ (by norm_num) lt

private theorem large {j : ℕ} (pos : 0 < j) : 8 ≤ |Q^j| := by
  simpa using gap pos

variable {x : ℚ}

private theorem Step.bounds (s : Step) (big : 4 ≤ |x|) :
    |Q^(s.j+s.k)| ≤ 2 * |s.turn x| ∧ |s.turn x| ≤ 2 * |Q^(s.j+s.k)| := by
  have small : |1/x| ≤ 1 := by
    rw [abs_div, abs_one]
    exact (div_le_iff₀ (by linarith : 0 < |x|)).mpr (by linarith)
  have close : |4*(s.turn x - Q^(s.j+s.k))| ≤ 2*|Q^(s.j+s.k)| := by
    have eq : 4*(s.turn x - Q^(s.j+s.k)) = Q^s.k - Q^(s.j+s.k)*(1/x) := by
      rw [turn, pow_add]
      ring
    rw [eq]
    have lift := gap (show s.k < s.j+s.k from Nat.lt_add_of_pos_left s.positive)
    have up := mul_le_mul_of_nonneg_left small (abs_nonneg (Q^(s.j+s.k)))
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    linarith [abs_nonneg (Q^s.k)]
  rw [abs_mul, show |(4:ℚ)| = 4 by norm_num] at close
  have low := abs_sub_abs_le_abs_sub (s.turn x) (Q^(s.j+s.k))
  have high := abs_sub_abs_le_abs_sub (Q^(s.j+s.k)) (s.turn x)
  rw [abs_sub_comm] at high
  constructor <;> linarith [abs_nonneg (Q^(s.j+s.k))]

theorem Step.exact (s : Step) (big : 4 ≤ |x|) (m : ℕ) :
    s.turn x = Q^m ↔ x = Q^s.j ∧ m = s.j+s.k := by
  have nz : x ≠ 0 := abs_pos.mp (by linarith)
  constructor
  · intro hit
    obtain ⟨lo,hi⟩ := s.bounds big
    rw [hit] at lo hi
    have eq : m = s.j+s.k := by
      rcases lt_trichotomy m (s.j+s.k) with h | h | h
      · linarith [gap h, large (show 0 < s.j+s.k from Nat.add_pos_left s.positive _)]
      · exact h
      · linarith [gap h, large (show 0 < s.j+s.k from Nat.add_pos_left s.positive _)]
    subst m
    rw [turn, pow_add, mul_comm (Q^s.j) (Q^s.k)] at hit
    have cut := mul_left_cancel₀ (show Q^s.k ≠ 0 from pow_ne_zero _ (by norm_num)) hit
    field_simp at cut
    exact ⟨by linarith, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rw [turn, pow_add]
    field_simp
    ring

/-- The steps are listed in order of action. -/
def product : List Step → Plate
  | [] => 1
  | s :: l => product l * s.matrix

/-- Every j is the previous value, and the final result is m. -/
def Reads (n : ℕ) : List Step → ℕ → Prop
  | [],m => n = m
  | s :: l,m => n = s.j ∧ Reads (s.j+s.k) l m

private theorem trace (l : List Step) (big : 4 ≤ |x|) :
    Sends (product l) x (l.foldl (fun y s => s.turn y) x) ∧
    ∀ m, l.foldl (fun y s => s.turn y) x = Q^m ↔ ∃ n, x = Q^n ∧ Reads n l m := by
  induction l generalizing x with
  | nil =>
    refine ⟨Sends.same x, fun m => ?_⟩
    simp [Reads]
  | cons s l ih =>
    have nz := abs_pos.mp (show 0 < |x| by linarith)
    have next : 4 ≤ |s.turn x| := by
      linarith [(s.bounds big).1, large (show 0 < s.j+s.k from Nat.add_pos_left s.positive _)]
    obtain ⟨run, endAt⟩ := ih next
    refine ⟨(s.action nz).chain run, fun m => ?_⟩
    simp only [List.foldl_cons, endAt, s.exact big, Reads]
    grind

theorem incidence {n : ℕ} (pos : 0 < n) (l : List Step) (m : ℕ) :
    Sends (product l) (Q^n) (Q^m) ↔ Reads n l m := by
  obtain ⟨run, endAt⟩ := trace l (show 4 ≤ |Q^n| by linarith [large pos])
  constructor
  · intro hit
    obtain ⟨a,ha,h⟩ := (endAt m).mp (run.unique hit)
    have eq : n = a := by
      rcases lt_trichotomy n a with lt | eq | lt
      · have w := gap lt
        rw [ha] at w
        linarith [large (pos.trans lt)]
      · exact eq
      · have w := gap lt
        rw [← ha] at w
        linarith [large pos]
    exact eq.symm ▸ h
  · intro h
    rwa [← (endAt m).mpr ⟨n,rfl,h⟩]

end MatrixMortality.ClockLatch
