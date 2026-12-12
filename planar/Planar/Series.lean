import Planar.Bounds

/-!
# Sparse signals

A signal is a quotient of Laurent polynomials evaluated at an integer
base. Exponents are affine functions of the split positions. We need
only their order, not an evaluation of the large integers involved.
-/

namespace Planar.Sieve.Calendar

/-- A sparse sum of monomials, with exponent first. -/
abbrev Series := List (Form × Int)

namespace Series
open Form

/-- Evaluate each exponent and sum in the rationals, allowing negative powers. -/
def value (z : Int) (v : List Int) : Series → Rat
  | [] => 0
  | (x,d)::l => (z : Rat)^x.atV v*d+value z v l

/-- Estimate for the magnitude of any coefficient, including coincidences. -/
def mass : Series → Int
  | [] => 0
  | (_,d)::l => |d|+mass l

/-- Embed a sum into a region with one more coordinate. -/
def push (a : Series) : Series := a.map fun (x,d) => (x.push,d)

/-- Shift all exponents by an integer. -/
def slide (a : Series) (n : Int) : Series := a.map fun (x,d) => (x.move n,d)

/-- Divide through by the selected monomial. -/
def align (a : Series) (k : Form) : Series := a.map fun (x,d) => (x.diff k,d)

/-- Multiply through by a monomial. -/
def delay (a : Series) (k : Form) : Series := a.map fun (x,d) => (x.plus k,d)

/-- Negate all coefficients. -/
def neg (a : Series) : Series := a.map fun (x,d) => (x,-d)

/-- Scale all coefficients by the same integer. -/
def scale (a : Series) (m : Int) : Series := a.map fun (x,d) => (x,m*d)

/-- Lexicographic order for collecting like terms, independent of evaluation. -/
def before (x y : Form) : Bool :=
  x.c<y.c || x.c==y.c && decide (x.w<y.w)

/-- Merge terms with equal formal exponents. Order affects efficiency only. -/
def merge : Nat → Series → Series → Series
  | 0, a, b => a++b
  | _+1, [], b => b
  | _+1, a, [] => a
  | n+1, (x,d)::a, (y,e)::b =>
    if x==y then
      if d+e==0 then merge n a b else (x,d+e)::merge n a b
    else if before x y then (x,d)::merge n a ((y,e)::b)
    else (y,e)::merge n ((x,d)::a) b

/-- Add two sparse sums, cancelling opposite coefficients. -/
def join (a b : Series) : Series := merge (a.length+b.length) a b

/-- Identify coincident exponents on a particular region. -/
def fuse (x y : Form) : Series → Series
  | [] => []
  | (t,d)::l =>
    if t==x then join [(y,d)] l else join [(t,d)] (fuse x y l)

variable (z : Int) (v : List Int) (a b : Series)

theorem push_at (m : Int) : value z (m::v) (push a)=value z v a := by
  induction a with
  | nil => rfl
  | cons p a ih =>
    obtain ⟨x,d⟩ := p
    change value z (m::v) ((x.push,d)::push a)=_
    rw [value,value,Form.push_at,ih]

theorem neg_at : value z v a.neg= -value z v a := by
  induction a with
  | nil => simp [neg,value]
  | cons p a ih =>
    obtain ⟨x,d⟩ := p
    change value z v ((x,-d)::neg a)=_
    rw [value,value,ih,Int.cast_neg]
    ring

theorem scale_at (m : Int) : value z v (a.scale m)=m*value z v a := by
  induction a with
  | nil => simp [scale,value]
  | cons p a ih =>
    obtain ⟨x,d⟩ := p
    change value z v ((x,m*d)::scale a m)=_
    rw [value,value,ih,Int.cast_mul]
    ring

theorem align_at (hz : (z : Rat) ≠ 0) (k : Form) :
    value z v a=(z : Rat)^k.atV v*value z v (a.align k) := by
  induction a with
  | nil => simp [value,align]
  | cons p a ih =>
    obtain ⟨x,d⟩ := p
    change _= _*value z v ((x.diff k,d)::align a k)
    rw [value,value,Form.diff_at,mul_add,← mul_assoc,← zpow_add₀ hz,
      show k.atV v+(x.atV v-k.atV v)=x.atV v by ring,← ih]

theorem slide_at (hz : (z : Rat) ≠ 0) (n : Int) :
    value z v (a.slide n)=(z : Rat)^n*value z v a := by
  induction a with
  | nil => simp [value,slide]
  | cons p a ih =>
    obtain ⟨x,d⟩ := p
    change value z v ((x.move n,d)::slide a n)=_
    rw [value,value,Form.move_at,ih,zpow_add₀ hz]; ring

theorem delay_at (hz : (z : Rat) ≠ 0) (k : Form) :
    value z v (a.delay k)=(z : Rat)^k.atV v*value z v a := by
  induction a with
  | nil => simp [value,delay]
  | cons p a ih =>
    obtain ⟨x,d⟩ := p
    change value z v ((x.plus k,d)::delay a k)=_
    rw [value,value,Form.plus_at,ih,zpow_add₀ hz]; ring

private theorem value_append : value z v (a++b)=value z v a+value z v b := by
  induction a with
  | nil => simp [value]
  | cons p a ih => obtain ⟨x,d⟩ := p; rw [List.cons_append,value,value,ih,add_assoc]

theorem merge_at (n : Nat) : value z v (merge n a b)=value z v a+value z v b := by
  induction n generalizing a b with
  | zero => exact value_append z v a b
  | succ n ih =>
    cases a with
    | nil => simp [merge,value]
    | cons p a =>
      obtain ⟨x,d⟩ := p
      cases b with
      | nil => simp [merge,value]
      | cons q b =>
        obtain ⟨y,e⟩ := q
        rw [merge]
        split
        · rename_i eq
          obtain rfl := eq_of_beq eq
          split
          · rename_i cancel
            have eq : (d : Rat)+e=0 := by exact_mod_cast eq_of_beq cancel
            rw [ih,value,value]
            linear_combination -((z : Rat)^x.atV v)*eq
          · rw [value,ih,value,value,Int.cast_add]; ring
        · split
          · rw [value,ih,value,value]; ring
          · rw [value,ih,value,value]; ring

theorem join_at : value z v (join a b)=value z v a+value z v b :=
  merge_at z v a b _

theorem fuse_at {x y : Form} (eq : x.atV v=y.atV v) :
    value z v (fuse x y a)=value z v a := by
  induction a with
  | nil => rfl
  | cons p a ih =>
    obtain ⟨t,d⟩ := p
    rw [fuse]
    split
    · rename_i hit
      obtain rfl := eq_of_beq hit
      rw [join_at,value,value,value,add_zero,eq]
    · rw [join_at,value,value,value,add_zero,ih]

end Series
end Planar.Sieve.Calendar
