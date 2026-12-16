import Mathlib.Data.Nat.Bits
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Two reciprocals and nonnegative matrices

Read the moves in time order on homogeneous columns. The two digit
words are independent. Their lengths need not be compared by the reader.
-/

namespace MatrixMortality.Reciprocal

/-- Translation by one, halving and reciprocation. -/
inductive Move
  | add | half | flip

open Move

/-- Action on the numerator and denominator without cancellation. -/
def Move.step : Move → ℕ × ℕ → ℕ × ℕ
  | add, (x,y) => (x+y,y)
  | half, (x,y) => (x,2*y)
  | flip, (x,y) => (y,x)

/-- Left-to-right execution on a column. -/
def run (w : List Move) (v : ℕ × ℕ) := w.foldl (fun z a => a.step z) v

theorem run_append (u v : List Move) (z : ℕ × ℕ) : run (u++v) z = run v (run u z) :=
  List.foldl_append

/-- Value of a binary word with the least significant digit first. -/
def binary : List Bool → ℕ
  | [] => 0
  | d :: ds => d.toNat + 2 * binary ds

/-- A one adds before halving; a zero only halves. -/
def moves (bs : List Bool) := bs.flatMap (fun d => if d then [add, half] else [half])

theorem bits (x : ℕ) : binary x.bits = x := by
  induction x using Nat.binaryRec with
  | zero => simp [binary]
  | bit b n ih =>
    by_cases edge : n = 0 ∧ b = false
    · rcases edge with ⟨rfl, rfl⟩
      simp [binary]
    have high (h : n = 0) : b = true := by
      cases b
      · exact (edge ⟨h, rfl⟩).elim
      · rfl
    rw [Nat.bits_append_bit n b high, binary, ih]
    cases b <;> simp [Nat.bit]
    omega

theorem complement (bs : List Bool) :
    binary bs + 1 + binary (bs.map (!·)) = 2^bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons, pow_succ, List.map_cons, binary]
    cases b <;> simp <;> omega

theorem run_moves (bs : List Bool) (x y : ℕ) :
    run (moves bs) (x,y) = (x+binary bs*y,2^bs.length*y) := by
  induction bs generalizing x y with
  | nil => simp [moves, run, binary]
  | cons b bs ih =>
    have more : moves (b::bs) = (if b then [add, half] else [half]) ++ moves bs := rfl
    rw [more, run_append]
    have one : run [add, half] (x,y) = (x+y,2*y) := rfl
    have none : run [half] (x,y) = (x,2*y) := rfl
    cases b <;> simp only [Bool.false_eq_true, if_true, if_false, one, none, ih,
      List.length_cons, binary, Bool.toNat_true, Bool.toNat_false, pow_succ] <;>
      congr 1 <;> ring

theorem add_run (t x y : ℕ) : run (List.replicate t add) (x,y) = (x+t*y,y) := by
  induction t generalizing x with
  | zero => simp [run]
  | succ t ih =>
    rw [List.replicate_succ]
    change run (List.replicate t add) (x+y,y) = _
    rw [ih]
    congr 1
    ring

theorem half_run (t x y : ℕ) : run (List.replicate t half) (x,y) = (x,2^t*y) := by
  induction t generalizing y with
  | zero => simp [run]
  | succ t ih =>
    rw [List.replicate_succ]
    change run (List.replicate t half) (x,2*y) = _
    rw [ih, pow_succ, mul_assoc]

/-- The two powers of a single letter and the two binary strings
are all selected separately. -/
def spell (t r q A Z : ℕ) :=
  List.replicate t add ++ [flip] ++ List.replicate r half ++
    moves Z.bits ++ List.replicate q half ++ [flip] ++ moves ((A-1).bits.map (!·))

/-- The given positive dyadic point in homogeneous coordinates. -/
def launch (j : ℕ) : ℕ × ℕ := (1 + 2^j, 2^(j+1))

/-- Numerator immediately before the first reciprocal. -/
def trial (j t : ℕ) := 1 + 2^j + t*2^(j+1)

/-- The final point is one. -/
def hits (j : ℕ) (w : List Move) := (run w (launch j)).1 = (run w (launch j)).2

theorem hit_equation (j t r q A Z : ℕ) (pos : 0 < A) :
    hits j (spell t r q A Z) ↔
      2^(q+Z.bits.length) * (2^r * trial j t) = A * (2^(j+1) + Z*(2^r * trial j t)) := by
  have endmark := complement (A-1).bits
  rw [bits, Nat.sub_add_cancel pos] at endmark
  simp only [hits, spell, launch, run_append, add_run]
  have flip_run (x y : ℕ) : run [flip] (x,y) = (y,x) := rfl
  simp only [flip_run, half_run, run_moves, bits, List.length_map, ← endmark, add_mul,
    pow_add 2 q Z.bits.length, mul_assoc (2^q), trial]
  exact add_right_cancel_iff

end MatrixMortality.Reciprocal
