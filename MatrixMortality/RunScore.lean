import MatrixMortality.RunDrum

/-!
# Specializing a program of letters and runs
-/

namespace MatrixMortality.RunBarrier

open Polynomial
open scoped Matrix Polynomial

noncomputable section

namespace Pair

/-- Every varying block is repeated the same number of times. Multiple
copies give arbitrary integer rates and fixed letters give offsets. -/
inductive Cue where
  | fixed (b : Bool)
  | roll (d : Drum)

/-- Letters performed by this instruction at time n. -/
def Cue.notes (n : ℕ) : Cue → List Bool
  | fixed b => [b]
  | roll d => d.repeatWord n

/-- Single polynomial representative of this instruction. -/
def Cue.toSheet : Cue → Sheet
  | fixed b => design b
  | roll d => d.paper

theorem Cue.check (u : Cue) : Stroke u.toSheet := by
  cases u with
  | fixed b => exact design_stroke b
  | roll d => exact d.stroke

theorem Cue.sound (n : ℕ) (u : Cue) :
    ∃ a b : ℤ, a ≠ 0 ∧ b ≠ 0 ∧
      a • (spell (u.notes n) * lens) = b • (lens * project n u.toSheet) := by
  cases u with
  | fixed b =>
    simpa [notes, toSheet, spell] using design_read n b
  | roll d =>
    exact ⟨1,d.scale^n,one_ne_zero,pow_ne_zero n d.nz,by rw [one_smul]; exact d.projected n⟩

/-- The entire binary word at time n. -/
def score (w : List Cue) (n : ℕ) := w.flatMap (Cue.notes n)

/-- Product before choosing a value for the indeterminate. -/
def book (w : List Cue) := (w.map Cue.toSheet).prod

theorem realize (w : List Cue) (n : ℕ) :
    ∃ a b : ℤ, a ≠ 0 ∧ b ≠ 0 ∧
      a • (spell (score w n) * lens) = b • (lens * project n (book w)) := by
  induction w with
  | nil => exact ⟨1,1,one_ne_zero,one_ne_zero,by simp [score, spell, book]⟩
  | cons c w ih =>
    obtain ⟨a,b,na,nb,head⟩ := c.sound n
    obtain ⟨d,e,nd,ne,tail⟩ := ih
    have eq : score (c :: w) n = c.notes n ++ score w n := rfl
    have bk : book (c :: w) = c.toSheet * book w := by simp [book]
    refine ⟨a*d,e*b,mul_ne_zero na nd,mul_ne_zero ne nb,?_⟩
    rw [eq, spell_append, Matrix.mul_assoc, ← smul_smul, ← Matrix.mul_smul, tail,
      Matrix.mul_smul, smul_comm a e, ← Matrix.mul_assoc, ← Matrix.smul_mul, head,
      Matrix.smul_mul, Matrix.mul_assoc, smul_smul, bk, map_mul]

/-- First coordinate of the register ray with base n and speed r. -/
def stripe (n r : ℕ) : ℤ[X] := C (load n) * X^(3*r) - C 193

theorem stripe_read (n r t : ℕ) : eval (turn t) (stripe n r) = load (n+r*t) - 193 := by
  have product : (-8:ℤ)^(r*t) = ((-2)^t)^(3*r) := by
    rw [show (-8:ℤ) = (-2)^3 by decide, ← pow_mul, ← pow_mul,
      show 3 * (r*t) = t*(3*r) by ring]
  simp only [stripe, eval_sub, eval_mul, eval_pow, eval_X, eval_C, turn, load]
  rw [pow_add, product, mul_assoc]

theorem stripe_ray (n r : ℕ) : Ray (stripe n r) (3*r) := by
  constructor
  · have hc : (load n : Ink) = 1 := by
      rw [load, Int.cast_mul, Int.cast_pow, show ((64 : ℤ) : Ink) = 1 by decide,
        show ((-8 : ℤ) : Ink) = 1 by decide, one_pow, one_mul]
    rw [stripe, map_sub, map_mul, tint_const, tint_const, map_pow, tint_X, hc,
      show ((193 : ℤ) : Ink) = 1 by decide, map_one, one_mul, scar]
  · have rem : ∃ k : ℤ, load n = 1+9*k := by
      induction n with
      | zero => exact ⟨7,rfl⟩
      | succ n ih =>
        obtain ⟨k,eq⟩ := ih
        refine ⟨-1-8*k,?_⟩
        rw [show load (n+1) = load n * (-8) by simp [load, pow_succ, mul_assoc], eq]
        ring
    obtain ⟨k,eq⟩ := rem
    refine ⟨3*k-64,?_,?_⟩
    · simp [stripe,eq]
      ring
    · rw [Int.cast_sub, Int.cast_mul, show ((3 : ℤ) : Ink) = 0 by decide,
        zero_mul, show ((64 : ℤ) : Ink) = 1 by decide]
      exact by decide

end Pair

end

end MatrixMortality.RunBarrier
