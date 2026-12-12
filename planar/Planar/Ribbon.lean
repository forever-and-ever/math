import Planar.Replay

/-!
# A periodic table over blocks

An address is a positive number of blocks. Only multiples of eight
can carry a one or the distinguished delimiter. This leaves the first
bit of the following header free for a carry.
-/

namespace Planar.Sieve
open Mortality Compiler Tape

/-- A table block either rejects a pulse, admits it or opens the delimiter. -/
inductive Cell | blank | free | endMark deriving DecidableEq

namespace Cell

/-- Header before the carry from a previous pulse. -/
def flag : Cell → Flag | .endMark => .seal | _ => .bar
/-- Only a free block has data bit one. -/
def bit : Cell → Int | .free => 1 | _ => 0

theorem small (c : Cell) : 0≤c.bit ∧ c.bit≤1 := by cases c <;> decide

/-- The eleven digits before superposition. -/
def entry (c : Cell) := digits (c.flag.bits.map dye) + P^10*(ink*c.bit)

theorem low (c : Cell) : P ∣ c.entry := by cases c <;> decide

end Cell

/-- A periodic divisibility table with one delimiter per period. -/
structure Ribbon where
  /-- Number of eleven-digit blocks in a period. -/
  size : Nat
  positive : 0<size
  aligned : 7 ∣ size
  /-- The block after skipping the indicated number of blocks. -/
  cell : Nat → Cell
  cycle : ∀ i, cell (i+size)=cell i
  delimiter : ∀ i, cell i=.endMark ↔ size ∣ i+1
  spaced : ∀ i, cell i≠.blank → 8 ∣ i+1

namespace Ribbon
open Cell
variable (r : Ribbon)

/-- Low-order value of k consecutive cells. -/
def pack (i : Nat) : Nat → Int
  | 0 => 0
  | k+1 => entry (r.cell i) + Z*pack (i+1) k

/-- Numerator of the periodic table at index i. -/
def word (i : Nat) := r.pack i r.size

/-- Table denominator. -/
def base := 1-Z^r.size

theorem safe : ¬P ∣ r.base := by
  rw [base,Planar.Sieve.Z, ← pow_mul]
  exact power_unit _ (by have := r.positive; omega)

private theorem last (i k : Nat) :
    r.pack i (k+1) = r.pack i k + Z^k*entry (r.cell (i+k)) := by
  induction k generalizing i with
  | zero => simp [pack]
  | succ k ih =>
    rw [pack, ih, show r.pack i (k+1) = entry (r.cell i) + Z*r.pack (i+1) k from rfl, show i+1+k=i+(k+1) by omega, pow_succ]
    ring

theorem rotate (i : Nat) : r.word i = entry (r.cell i)*r.base + Z*r.word (i+1) := by
  have h := r.last i r.size
  rw [pack, r.cycle] at h
  unfold word base
  rw [show Z*r.pack (i+1) r.size = r.pack i r.size+Z^r.size*entry (r.cell i)-entry (r.cell i) by omega]
  ring

private theorem turn (i k : Nat) : r.pack (i+r.size) k = r.pack i k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [pack, r.cycle, show i+r.size+1=i+1+r.size by omega, ih, show r.pack i (k+1) = entry (r.cell i) + Z*r.pack (i+1) k from rfl]

theorem reset {i : Nat} (h : r.size ∣ i) : r.word i = r.word 0 := by
  obtain ⟨k, rfl⟩ := h
  unfold word
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, turn, ih]

theorem clear (i : Nat) : P ∣ r.word i := by
  rw [r.rotate]
  exact dvd_add (dvd_mul_of_dvd_left (Cell.low _) _)
    (dvd_mul_of_dvd_left (by decide : P ∣ Z) _)

/-- Coefficient of a signal. Each one subtracts a digit and adds one
to the next header. -/
def tilt := ink*(P-1)

theorem tilt_unit : ¬P ∣ tilt := by decide

/-- Between blocks. The signal is x/y in units of P¹⁰ times the tilt. -/
def num (i : Nat) (carry : Bool) (x y : Int) :=
  (r.word i+dye carry*r.base)*y + P^10*(tilt*x)*r.base

/-- Line at the first bit of a block. -/
def frame (i : Nat) (carry : Bool) (x y : Int) :=
  integerVector (r.num i carry x y) (r.base*y)

/-- Last digit of a block. -/
def top (i : Nat) (x y : Int) :=
  (ink*(r.cell i).bit*y+tilt*x)*r.base+P*r.word (i+1)*y

/-- Line immediately after reading the ten-bit header. -/
def pulse (i : Nat) (x y : Int) := integerVector (r.top i x y) (r.base*y)

/-- A carry changes the leading digit of the following blank. -/
def head (i : Nat) (carry : Bool) : Flag :=
  if carry then .full else (r.cell i).flag

theorem shifted (i : Nat) {b : Bool} (ok : b → 8 ∣ i) :
    digits ((r.head i b).bits.map dye)=digits ((r.cell i).flag.bits.map dye)+dye b := by
  cases b with
  | false => simp [head,dye]
  | true =>
    have off : r.cell i=.blank := by
      by_contra h
      have := r.spaced i h
      have := ok rfl
      omega
    rw [head,off]
    decide

theorem head_size (i : Nat) (b : Bool) : (r.head i b).bits.length=10 := by
  unfold head
  cases b <;> cases r.cell i <;> rfl

theorem atHeader (i : Nat) {b : Bool} (ok : b → 8 ∣ i) (x y : Int) :
    r.frame i b x y=wrap ((r.head i b).bits.map dye) (r.top i x y) (r.base*y) := by
  rw [frame,num,wrap,shifted _ _ ok,List.length_map,r.head_size i b,r.rotate,Cell.entry,top,Z]
  congr 1
  ring

theorem peel (i : Nat) {b : Bool} (ok : b → 8 ∣ i) (x y : Int) :
    SameLine (readBits (r.head i b).bits (r.frame i b x y)) (r.pulse i x y) := by
  rw [r.atHeader i ok]
  exact prefix_line _ _ _

theorem unit {y : Int} (safe : ¬P ∣ y) : ¬P ∣ r.base*y :=
  fun h => safe ((codingPrime_isPrime.int_dvd_mul h).resolve_left r.safe)

end Ribbon
end Planar.Sieve
