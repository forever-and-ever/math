import Planar.Tagged
import Mathlib.Tactic.DeriveFintype

/-!
# Three positive letters for the group of shortcut Collatz predecessors

Words act in time order. A and B are the predecessors; C is the
inverse of A after B. The third letter lets us spell both inverses.
-/

namespace Planar.Cusp

/-- Two shortcut Collatz predecessors and the inverse of their composition. -/
inductive Key
  | A | B | C
  deriving Fintype, DecidableEq

open Key

/-- A sequence of physical letters, earliest action first. -/
abbrev Word := List Key

/-- The three rational affine maps. -/
def Key.act : Key → ℚ → ℚ
  | A, x => 2*x
  | B, x => (2*x-1)/3
  | C, x => (3*x+2)/4

/-- Apply the word from left to right. -/
def run (w : Word) (x : ℚ) := w.foldl (fun z a => a.act z) x

theorem run_nil (x : ℚ) : run [] x = x := rfl

theorem run_append (u v : Word) (x : ℚ) : run (u ++ v) x = run v (run u x) :=
  List.foldl_append

/-- Repeat an entire word a prescribed number of times. -/
def copies (w : Word) (n : ℕ) := (List.replicate n w).flatten

theorem copies_succ (u : Word) (n : ℕ) : copies u (n+1) = u ++ copies u n := by
  rw [copies, List.replicate_succ, List.flatten_cons]
  rfl

theorem run_copies {w : Word} {q : ℚ} (rule : ∀ x, run w x = q*x) (n : ℕ) (x : ℚ) :
    run (copies w n) x = q^n*x := by
  induction n generalizing x with
  | zero => simp [copies, run]
  | succ n ih => rw [copies_succ, run_append, rule, ih, pow_succ, mul_assoc]

/-- A nonempty spelling of the identity for changes of state. -/
def stay : Word := [C,B,A]

theorem run_stay (x : ℚ) : run stay x = x := by simp [stay, run, Key.act]; ring

-- E = A ∘ B⁻¹ acts by 3x+1. The commutator A E A⁻¹ E⁻¹ adds one.
private def unit : Bool → Word
  | true => [C,B,B,C,B,A,C,A,A]
  | false => [C,B,C,B,B,A,A,C,A]

private theorem run_unit (b : Bool) (x : ℚ) : run (unit b) x = x + (if b then 1 else -1) := by
  cases b <;> simp [unit, run, Key.act] <;> ring

/-- Translate by n for erasure or by −n for recording. -/
def shift (b : Bool) (n : ℕ) := copies (unit b) n

theorem run_shift (b : Bool) (n : ℕ) (x : ℚ) :
    run (shift b n) x = x + (if b then (n : ℚ) else -(n : ℚ)) := by
  unfold shift
  induction n generalizing x with
  | zero => simp [copies, run]
  | succ n ih =>
    rw [copies_succ, run_append, ih, run_unit]
    cases b <;> simp <;> ring

private def wheel (u v : Word) : ℤ → Word
  | .ofNat n => copies u n
  | .negSucc n => copies v (n+1)

private theorem run_wheel {u v : Word} {q : ℚ} (f : ∀ x, run u x = q*x)
    (g : ∀ x, run v x = q⁻¹*x) (i : ℤ) (x : ℚ) : run (wheel u v i) x = q^i*x := by
  cases i with
  | ofNat n => exact (run_copies f n x).trans (by rw [Int.ofNat_eq_natCast, zpow_natCast])
  | negSucc n => rw [wheel, run_copies g, zpow_negSucc, inv_pow]

private def triple : Word := [A,C,A] ++ unit false
private def third : Word := unit true ++ [C,B,B]

private theorem run_triple (x : ℚ) : run triple x = 3*x := by
  rw [triple, run_append, run_unit]
  simp [run, Key.act]
  ring

private theorem run_third (x : ℚ) : run third x = 3⁻¹*x := by
  rw [third, run_append, run_unit]
  simp [run, Key.act]
  ring

/-- A spelling of multiplication by 2ⁱ 3ʲ, allowing negative exponents. -/
def gear (i j : ℤ) := stay ++ wheel [A] [C,B] i ++ wheel triple third j

theorem gear_ne (i j : ℤ) : gear i j ≠ [] := by simp [gear, stay]

theorem run_gear (i j : ℤ) (x : ℚ) : run (gear i j) x = 2^i * 3^j * x := by
  have half (z : ℚ) : run [C,B] z = 2⁻¹*z := by simp [run, Key.act]; ring
  rw [gear, run_append, run_append, run_stay, run_wheel run_triple run_third,
    run_wheel (fun z => (rfl : run [A] z = 2*z)) half]
  ring

/-- A pure change of scale for a lattice displacement. -/
def zoom (i j : ℤ) := gear (2*i+2*j) (2*i+4*j)

theorem zoom_ne (i j : ℤ) : zoom i j ≠ [] := gear_ne _ _

theorem run_zoom (i j : ℤ) (x : ℚ) : run (zoom i j) x = scale i j * x := by
  rw [zoom, run_gear, scale, show (36 : ℚ) = 2^(2 : ℤ)*3^(2 : ℤ) by norm_num,
    show (324 : ℚ) = 2^(2 : ℤ)*3^(4 : ℤ) by norm_num,
    mul_zpow, mul_zpow, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0),
    zpow_add₀ (by norm_num : (3 : ℚ) ≠ 0), zpow_mul, zpow_mul, zpow_mul, zpow_mul]
  ring

/-- A final inverse slope converts incidence to exact translation. -/
def tune : Key → Word
  | A => gear (-1) 0
  | B => gear (-1) 1
  | C => gear 2 (-1)

theorem tune_ne (a : Key) : tune a ≠ [] := by cases a <;> exact gear_ne _ _

private theorem undo (a : Key) (x y : ℚ) :
    run (tune a) (a.act x - a.act y) = x-y := by
  cases a <;> simp only [tune, run_gear, Key.act] <;> norm_num <;> ring

/-- Any sequence of slope corrections at the end of a path. -/
inductive Pad : Word → Prop
  | nil : Pad []
  | step (a : Key) {w} : Pad w → Pad (tune a ++ w)

theorem Pad.zero {w : Word} (h : Pad w) (x : ℚ) : run w x = 0 ↔ x = 0 := by
  induction h generalizing x with
  | nil => rfl
  | step a _ ih =>
    rw [run_append, ih]
    cases a <;> simp [tune, run_gear]

theorem normalize (w : Word) (y : ℚ) (h : run w y = 0) :
    ∃ v, Pad v ∧ ∀ x, run (w ++ v) x = x-y := by
  have diff : ∃ v, Pad v ∧ ∀ x z, run v (run w x - run w z) = x-z := by
    clear h
    induction w using List.reverseRecOn with
    | nil => exact ⟨[], .nil, fun _ _ => rfl⟩
    | append_singleton u a ih =>
      obtain ⟨v, tail, rule⟩ := ih
      refine ⟨_, .step a tail, fun x z => ?_⟩
      rw [run_append, run_append, run_append]
      exact (congrArg (run v) (undo a (run u x) (run u z))).trans (rule x z)
  obtain ⟨v, tail, rule⟩ := diff
  exact ⟨v, tail, fun x => by simpa only [run_append, h, sub_zero] using rule x y⟩

end Planar.Cusp
