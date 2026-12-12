import Planar.Dispatch

/-!
# A binary table rotating alongside the counter

Table digits are 0 or 2, data digits are 0 or 1. The first simultaneous
pair (2,1) doubles both streams. In the doubled chart the six generators
can keep rotating or exit at the distinguishing pattern 4,4,2. These
digits certify both the end of the table and the exact data alignment.
-/

namespace Planar.Sieve
open Mortality Compiler Tape

/-- A cyclic table with a unique pair of adjacent twos in its last three slots. -/
structure Ribbon where
  /-- Period of the table. -/
  size : Nat
  large : 4 ≤ size
  /-- The infinite periodic stream, starting at position zero. -/
  bit : Nat → Int
  binary : ∀ i, bit i = 0 ∨ bit i = 2
  cycle : ∀ i, bit (i+size) = bit i
  locate : ∀ i, bit i = 2 → bit (i+1) = 2 → size ∣ i+3
  endPair : ∀ i, size ∣ i+3 → bit i = 2 ∧ bit (i+1) = 2 ∧ bit (i+2) = 0

namespace Ribbon
variable (r : Ribbon)

/-- Low end first, with exactly k digits starting at i. -/
def pack (i : Nat) : Nat → Int
  | 0 => 0
  | k+1 => r.bit i + P*pack (i+1) k

/-- Integer numerator of the periodic table at index i. -/
def word (i : Nat) := r.pack i r.size

/-- Common denominator of the periodic table. -/
def base := 1-P^r.size

theorem safe : ¬P ∣ r.base := one_sub_power_not_dvd _ _ codingPrime_isPrime.1
  (by have := r.large; omega)

private theorem last (i k : Nat) :
    r.pack i (k+1) = r.pack i k + P^k*r.bit (i+k) := by
  induction k generalizing i with
  | zero => simp [pack]
  | succ k ih =>
    rw [pack, ih, show r.pack i (k+1) = r.bit i + P*r.pack (i+1) k from rfl, show i+1+k=i+(k+1) by omega, pow_succ]
    ring

theorem rotate (i : Nat) : r.word i - r.bit i*r.base = P*r.word (i+1) := by
  have h := r.last i r.size
  rw [pack, r.cycle] at h
  unfold word base
  rw [show P*r.pack (i+1) r.size = r.pack i r.size+P^r.size*r.bit i-r.bit i by omega]
  ring

private theorem turn (i k : Nat) : r.pack (i+r.size) k = r.pack i k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [pack, r.cycle, show i+r.size+1=i+1+r.size by omega, ih, show r.pack i (k+1) = r.bit i + P*r.pack (i+1) k from rfl]

theorem reset {i : Nat} (h : r.size ∣ i) : r.word i = r.word 0 := by
  obtain ⟨k, rfl⟩ := h
  unfold word
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, turn, ih]

/-- The table translated by the data, multiplied by the current gain. -/
def raw (g : Int) (i z n : Nat) :=
  integerVector (g*(P^z*r.base+r.word i*(1-P^n))) (r.base*(1-P^n))

/-- The same pair with the reader offset. -/
def mix (g : Int) (i z n : Nat) :=
  integerVector (g*(P^z*r.base+r.word i*(1-P^n))+table*(r.base*(1-P^n))) (r.base*(1-P^n))

/-- Zeros left before the next marker after a deletion. -/
def next (n : Nat) : Nat → Nat | 0 => n-1 | z+1 => z

/-- Visible residue of the two streams, before the common offset. -/
def note (g : Int) (i z : Nat) := g*(r.bit i + digit z)

private theorem data_step {n : Nat} (hn : 0 < n) (z : Nat) :
    P^z-digit z*(1-P^n)=P*P^(next n z) := by
  cases z with
  | zero =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simp [digit, next, pow_succ']
  | succ z => simp [digit, next, pow_succ']

private theorem diff {n : Nat} (hn : 0 < n) (g : Int) (i z : Nat) :
    g*(P^z*r.base+r.word i*(1-P^n))+table*(r.base*(1-P^n)) -
      (table+r.note g i z)*(r.base*(1-P^n)) =
      P*(g*(P^(next n z)*r.base+r.word (i+1)*(1-P^n))) := by
  unfold note
  have tape := r.rotate i
  have d := data_step hn z
  rw [show P^z=P*P^(next n z)+digit z*(1-P^n) by omega,
    show r.word i=P*r.word (i+1)+r.bit i*r.base by omega]
  ring

theorem sees {n : Nat} (hn : 0 < n) (g : Int) (i z : Nat) :
    Sees (r.mix g i z n) (table+r.note g i z) := by
  have unit : ¬P ∣ r.base*(1-P^n) := by
    intro hit
    exact (power_unit n hn) ((codingPrime_isPrime.int_dvd_mul hit).resolve_left r.safe)
  exact ⟨_, _, unit, by rw [r.diff hn]; exact dvd_mul_right _ _, .refl _⟩

theorem read {n : Nat} (hn : 0 < n) (g : Int) (i z : Nat) :
    SameLine ((Pipe.cut (table+r.note g i z)).act (r.mix g i z n))
      (r.raw g (i+1) (next n z) n) := by
  rw [mix, Pipe.cut_act]
  exact scaled (s := P) (by decide) (r.diff hn g i z) rfl

/-- Restore the common offset, optionally doubling at acceptance. -/
def rewind (k : Int) (ok : ¬P ∣ k) := Pipe.change k table 0 1 ok (by decide)

theorem rewind_act (g k : Int) (ok : ¬P ∣ k) (i z n : Nat) :
    (rewind k ok).act (r.raw g i z n) = r.mix (k*g) i z n := by
  rw [rewind, raw, Pipe.change_act, mix]
  simp only [mul_assoc, mul_zero, zero_mul, zero_add, one_mul]

/-- Install the table in the pure power channel. -/
def load := (Pipe.port 1 0 1 (-1) (by decide) (by decide)).chain
  (Pipe.change r.base (r.word 0+table*r.base) 0 r.base r.safe r.safe)

theorem load_act (k : Nat) :
    SameLine (r.load.act (ray 1 (P^(k+1)) 1)) (r.mix 1 0 k (k+1)) := by
  refine Pipe.follow (Pipe.port_act _ _ _ _) ?_
  rw [wire, Pipe.change_act, mix]
  exact scaled (s := P) (by decide) (by rw [pow_succ']; ring) (by ring)

private theorem evenBase : ¬P ∣ 2*r.base := by
  intro hit
  exact r.safe ((codingPrime_isPrime.int_dvd_mul hit).resolve_left (by decide))

/-- After the final data marker both cyclic streams are at index zero. -/
def strip := Pipe.change r.base (2*(ready*r.base-r.word 0)) 0 (2*r.base) r.safe r.evenBase

theorem strip_act {i n : Nat} (time : r.size ∣ i) (pos : 0 < n) :
    SameLine (r.strip.act (r.raw 2 i (n-1) n)) (idle n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have nz : r.base ≠ 0 := fun h => r.safe (h ▸ dvd_zero P)
  rw [strip, raw, Pipe.change_act, idle, wire, Nat.succ_sub_one, reset r time]
  refine ⟨((2*r.base*r.base : Int) : Rat)/P, ?_, ?_⟩
  · have hp : (P : Rat) ≠ 0 := by decide
    exact div_ne_zero (by exact_mod_cast mul_ne_zero (mul_ne_zero (by decide : (2:Int) ≠ 0) nz) nz) hp
  · simp only [integerVector, Vec2.scale, pow_succ']
    push_cast
    have hp : (codingPrime : Rat) ≠ 0 := by decide
    congr 1 <;> field_simp <;> ring

/-- Tail of the single 4,4,2 exit, after its initial deletion. -/
def unload := (((rewind 1 (by decide)).chain (Pipe.cut (table+4))).chain
  (rewind 1 (by decide))).chain ((Pipe.cut (table+2)).chain r.strip)

end Ribbon
end Planar.Sieve
