import Planar.Cell

/-! Two periodic streams on one line, advanced a cell at a time. -/

namespace Planar.Sieve
open Mortality Compiler Tape

/-- Base-p evaluation, low end first. -/
def digits : List Int → Int
  | [] => 0
  | g::gs => g+P*digits gs

/-- Install a fixed prefix on a homogeneous pair. -/
def wrap (ds : List Int) (x y : Int) := integerVector (digits ds*y+P^ds.length*x) y

theorem wrapped (ds : List Int) (x : Int) {y : Int} (hy : ¬P ∣ y) :
    Spells (wrap ds x y) ds (integerVector x y) := by
  induction ds with
  | nil => simp [wrap,digits]; exact .nil (.refl _)
  | cons g ds ih =>
    have eq : digits (g::ds)*y+P^(g::ds).length*x =
        g*y + P*(digits ds*y+P^ds.length*x) := by
      rw [digits, List.length_cons, pow_succ']; ring
    rw [wrap,eq]
    refine .cons ⟨_,_,hy,?_,.refl _⟩ ?_ ih
    · rw [add_sub_cancel_left]
      exact dvd_mul_right _ _
    · rw [Pipe.cut_act,add_sub_cancel_left]
      exact scaled (s := P) (by decide) rfl rfl

theorem wrap_append (xs ys : List Int) (x y : Int) :
    wrap (xs++ys) x y = wrap xs (digits ys*y + P^ys.length*x) y := by
  have h : digits (xs++ys) = digits xs + P^xs.length*digits ys := by
    induction xs with
    | nil => simp [digits]
    | cons g gs ih => rw [List.cons_append, digits, ih, digits, List.length_cons, pow_succ']; ring
  rw [wrap,h,List.length_append,pow_add,wrap]
  congr 1
  ring

/-- Base for a seven-position cell. -/
def cellBase : Int := P^7

/-- Exponent of a data stream with n ordinary cells and one marker cell. -/
def sizeOfData (n : Nat) := 7*(n+1)

/-- A cyclic table with a specified delimiter. -/
structure Ribbon where
  /-- Period in cells. -/
  size : Nat
  positive : 0 < size
  /-- Periodic stream. -/
  cell : Nat → Cell
  cycle : ∀ i, cell (i+size) = cell i
  delimiter : ∀ i, cell i = .endMark ↔ size ∣ i+1

namespace Ribbon
variable (r : Ribbon)

/-- The unmodified cell value. -/
def entry (c : Cell) := digits (c.digits false false)

/-- Constant bias after activation. -/
def bias (post : Bool) : Int := if post then Q else 0

theorem stamp (c : Cell) (post marker : Bool) :
    digits (c.digits post marker) =
      entry c + bias post*(1-cellBase) - ink*P^6*(if marker then 1 else 0) := by
  cases c <;> cases post <;> cases marker <;> rfl

/-- Low-order value of k consecutive cells. -/
def pack (i : Nat) : Nat → Int
  | 0 => 0
  | k+1 => entry (r.cell i) + cellBase*pack (i+1) k

/-- Numerator of the periodic table at index i. -/
def word (i : Nat) := r.pack i r.size

/-- Table denominator. -/
def base := 1-cellBase^r.size

theorem safe : ¬P ∣ r.base := by
  rw [base,cellBase, ← pow_mul]
  exact power_unit _ (by have := r.positive; omega)

private theorem last (i k : Nat) :
    r.pack i (k+1) = r.pack i k + cellBase^k*entry (r.cell (i+k)) := by
  induction k generalizing i with
  | zero => simp [pack]
  | succ k ih =>
    rw [pack, ih, show r.pack i (k+1) = entry (r.cell i) + cellBase*r.pack (i+1) k from rfl, show i+1+k=i+(k+1) by omega, pow_succ]
    ring

theorem rotate (i : Nat) : r.word i = entry (r.cell i)*r.base + cellBase*r.word (i+1) := by
  have h := r.last i r.size
  rw [pack, r.cycle] at h
  unfold word base
  rw [show cellBase*r.pack (i+1) r.size = r.pack i r.size+cellBase^r.size*entry (r.cell i)-entry (r.cell i) by omega]
  ring

private theorem turn (i k : Nat) : r.pack (i+r.size) k = r.pack i k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [pack, r.cycle, show i+r.size+1=i+1+r.size by omega, ih, show r.pack i (k+1) = entry (r.cell i) + cellBase*r.pack (i+1) k from rfl]

theorem reset {i : Nat} (h : r.size ∣ i) : r.word i = r.word 0 := by
  obtain ⟨k, rfl⟩ := h
  unfold word
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, turn, ih]

/-- Countdown to the next marker cell. -/
def next (n : Nat) : Nat → Nat | 0 => n | z+1 => z

/-- Denominator of the sum of the two streams. -/
def den (n : Nat) := r.base*(1-P^sizeOfData n)

theorem unit (n : Nat) : ¬P ∣ r.den n := by
  intro hit
  exact (power_unit (sizeOfData n) (by unfold sizeOfData; omega))
    ((codingPrime_isPrime.int_dvd_mul hit).resolve_left r.safe)

/-- Numerator of the superposition. -/
def num (post : Bool) (i z n : Nat) :=
  bias post*r.den n + r.word i*(1-P^sizeOfData n) - ink*P^6*cellBase^z*r.base

/-- The table and data at the start of one cell. -/
def mix (post : Bool) (i z n : Nat) := integerVector (r.num post i z n) (r.den n)

private theorem decrement (z n : Nat) :
    cellBase^z = (if z==0 then (1:Int) else 0)*(1-P^sizeOfData n)+cellBase*cellBase^(next n z) := by
  cases z with
  | zero => simp [next, sizeOfData, pow_mul, cellBase, pow_succ']
  | succ z => simp [next, pow_succ']

theorem cell_eq (post : Bool) (i z n : Nat) :
    r.mix post i z n = wrap ((r.cell i).digits post (z==0))
      (r.num post (i+1) (next n z) n) (r.den n) := by
  have len : ((r.cell i).digits post (z==0)).length = 7 := by cases post <;> rfl
  rw [mix, wrap, stamp, len]
  congr 1
  change _ = _ + cellBase*_
  unfold num den
  rw [r.rotate i,decrement z n]
  ring

theorem read (post : Bool) (i z n : Nat) :
    Spells (r.mix post i z n) ((r.cell i).digits post (z==0))
      (r.mix post (i+1) (next n z) n) := by
  rw [r.cell_eq]
  exact wrapped _ _ (r.unit n)

theorem begins (post : Bool) (i z n : Nat) : Window (r.mix post i z n) (Cell.start post) := by
  have data := r.read post i z n
  simp only [Cell.digits, Cell.lead,List.append_assoc] at data
  obtain ⟨_,front,_⟩ := data.cut
  exact front.initial

theorem activate (i z n : Nat) :
    SameLine ((Pipe.shift Q).act (r.mix false i z n)) (r.mix true i z n) := by
  rw [mix,Pipe.shift,Pipe.change_act,mix]
  have eq : 1*r.num false i z n + Q*r.den n = r.num true i z n := by
    simp only [num,bias,Bool.false_eq_true,↓reduceIte]
    ring
  rw [eq, mul_zero, zero_mul, zero_add, one_mul]
  exact .refl _

end Ribbon
end Planar.Sieve
