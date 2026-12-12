import Planar.Base
import Mathlib.Tactic.Ring

/-!
# Linear certificates for the pulse calculation

Each exponent has a known residue modulo seven. Its remaining part
is a linear form in the input lengths and any later split times.
A certificate of nonnegativity lists inequalities to add. Index
zero selects another copy of the strict opposite of the claim.
-/

namespace Planar.Sieve.Calendar

/-- Coefficients of the sevenfold part. New variables go at the front. -/
abbrev Weights := List Int

namespace Weights

/-- Pair coordinates in order, treating missing entries as zeros. -/
def dot : Weights → List Int → Int
  | [], _ | _, [] => 0
  | a :: l, b :: m => a*b+dot l m

/-- Coefficientwise sum with implicit trailing zeros. -/
def plus : Weights → Weights → Weights
  | [], m => m
  | l, [] => l
  | a :: l, b :: m => (a+b) :: plus l m

theorem dot_plus (a b : Weights) (v : List Int) :
    dot (plus a b) v=dot a v+dot b v := by
  induction a generalizing b v with
  | nil => simp [plus,dot]
  | cons x a ih =>
    cases b with
    | nil => simp [plus,dot]
    | cons y b =>
      cases v with
      | nil => simp [plus,dot]
      | cons t v => rw [plus,dot,ih,dot,dot]; ring

theorem dot_scale (a : Weights) (v : List Int) (n : Int) :
    dot (a.map (n*·)) v=n*dot a v := by
  induction a generalizing v with
  | nil => simp [dot]
  | cons x a ih =>
    cases v with
    | nil => simp [dot]
    | cons y v => rw [List.map_cons,dot,ih,dot]; ring

theorem dot_zero (a : Weights) (v : List Int) (h : a.all (· == 0)) :
    dot a v=0 := by
  induction a generalizing v with
  | nil => rfl
  | cons x a ih =>
    have split : x=0 ∧ a.all (· == 0) := by simpa using h
    cases v with
    | nil => rfl
    | cons y v => simp [dot,split.1,ih v split.2]

end Weights

/-- The exponent c + 7⟨w,v⟩. -/
structure Form where
  /-- Constant term, fixing the exponent modulo seven. -/
  c : Int
  /-- Coefficients of the integer variables after factoring out seven. -/
  w : Weights
  deriving BEq, ReflBEq, LawfulBEq

namespace Form

/-- Evaluate the exponent at integer parameters. -/
def atV (x : Form) (v : List Int) := x.c + 7 * x.w.dot v

/-- Add a fixed displacement. -/
def move (x : Form) (n : Int) : Form := ⟨x.c+n,x.w⟩

/-- Sum of two exponents. -/
def plus (x y : Form) : Form := ⟨x.c+y.c,x.w.plus y.w⟩

/-- Integer multiple of an exponent. -/
def scale (x : Form) (n : Int) : Form := ⟨n*x.c,x.w.map (n*·)⟩

/-- Signed distance between two exponents. -/
def diff (x y : Form) := x.plus (y.scale (-1))

/-- Keep the exponent unchanged when introducing a new first variable. -/
def push (x : Form) : Form := ⟨x.c,0::x.w⟩

/-- An independent time with prescribed residue modulo seven. -/
def fresh (x : Form) (r : Int) : Form := ⟨r,1::x.w.map (fun _ => 0)⟩

variable (x y : Form) (v : List Int) (n : Int)

theorem move_at : (x.move n).atV v=x.atV v+n := by simp only [move,atV]; ring

theorem plus_at : (x.plus y).atV v=x.atV v+y.atV v := by
  simp only [plus,atV,Weights.dot_plus]; ring

theorem scale_at : (x.scale n).atV v=n*x.atV v := by
  simp only [scale,atV,Weights.dot_scale]; ring

theorem diff_at : (x.diff y).atV v=x.atV v-y.atV v := by
  rw [diff,plus_at,scale_at]; ring

theorem push_at : x.push.atV (n::v)=x.atV v := by simp [push,atV,Weights.dot]

theorem fresh_at (r : Int) : (x.fresh r).atV (n::v)=r+7*n := by
  have h := Weights.dot_zero (x.w.map (fun _ => 0)) v (by simp)
  simp only [fresh,atV,Weights.dot,h,one_mul,add_zero]

theorem phase : x.atV v%7=x.c%7 := by unfold atV; omega

/-- Rounding each constraint before summing is valid for integer variables. -/
def lower (x : Form) : Form := ⟨x.c/7,x.w⟩

/-- Evaluate without the factor of seven, for rounded bounds. -/
def small (x : Form) (v : List Int) := x.c+x.w.dot v

theorem lower_nonneg : 0≤x.lower.small v ↔ 0≤x.atV v := by
  unfold lower small atV
  dsimp
  omega

theorem small_plus : (x.plus y).small v=x.small v+y.small v := by
  simp only [plus,small,Weights.dot_plus]; ring

/-- Strict complement: −x−1 is nonnegative exactly when x is negative. -/
def opposite (x : Form) := (x.scale (-1)).move (-1)

theorem opposite_at : x.opposite.atV v= -x.atV v-1 := by
  rw [opposite,move_at,scale_at]; ring

end Form

/-- Each entry is constrained to be nonnegative. -/
abbrev Region := List Form

namespace Region
open Form

/-- All inequalities of the region hold simultaneously. -/
def Holds (s : Region) (v : List Int) := ∀ x ∈ s, 0≤x.atV v

/-- Add the selected rounded inequalities to the rounded starting form. -/
def total (s : Region) (r : Form) : List Nat → Form
  | [] => r.lower
  | i::w => (s[i]?.getD r).lower.plus (total s r w)

/-- Check that assuming a negative value gives a negative constant ≥ 0. -/
def proves (s : Region) (w : List Nat) (x : Form) : Bool :=
  let u := x.opposite
  let y := total (u::s) u w
  y.c<0 && y.w.all (· == 0)

variable {s : Region} {x : Form} {v : List Int}

theorem Holds.cons (h : Holds s v) (e : 0≤x.atV v) : Holds (x::s) v := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl|a
  · exact e
  · exact h z a

theorem Holds.push (h : Holds s v) (n : Int) : Holds (s.map Form.push) (n::v) := by
  intro z hz
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
  rw [push_at]
  exact h t ht

private theorem bound (h : Holds s v) (r : Form) (pos : 0≤r.atV v) (w : List Nat) :
    0≤(total s r w).small v := by
  induction w with
  | nil =>
    exact (lower_nonneg r v).mpr pos
  | cons i w ih =>
    rw [total,small_plus]
    refine add_nonneg ((lower_nonneg _ _).mpr ?_) ih
    cases hit : s[i]? with
    | none => exact pos
    | some a => exact h a (List.mem_of_getElem? hit)

theorem cert (h : Holds s v) {w : List Nat} (ok : proves s w x=true) : 0≤x.atV v := by
  by_contra! neg
  have low : 0≤x.opposite.atV v := by rw [opposite_at]; omega
  let r := x.opposite
  have hi := bound (h.cons low) r low w
  let t := total (x.opposite::s) r w
  have bad : t.c<0 ∧ t.w.all (· == 0) := by simpa [proves] using ok
  change 0≤t.small v at hi
  rw [small,Weights.dot_zero _ _ bad.2,add_zero] at hi
  exact (not_lt_of_ge hi) bad.1

end Region
end Planar.Sieve.Calendar
