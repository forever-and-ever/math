import Planar.Street

/-!
# Separating counter, slot and column

The column occupies less than one hundredth of a slot. A whole
number of slots encodes one logical increment. Only the cleanup
column extends through all the slots.
-/

namespace Planar.Street
open Mortality OneCounter Sieve
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

/-- Divisible by seven and by each denominator. -/
abbrev scale : Nat := 210
/-- Width of a slot. -/
abbrev width : Nat := 100000000
/-- Logical counter stride before scaling. -/
abbrev stride : Nat := width*slots
/-- Offset between the multiplicative data and the physical address. -/
abbrev bias : Nat := stride-width/2

/-- The logical address relation, avoiding truncated subtraction. -/
def Code (n x l c : Nat) : Prop := n + scale*c = scale*(stride*x+width*l+width/2)

/-- Physical exponent of a site. -/
def pack (x l c : Nat) := scale*(stride*x+width*l+width/2)-scale*c

/-- The set of permitted exponents. -/
def valid (n : Nat) : Prop := ∃ x l c, Code n x l c ∧ Site x l c

variable {n m x l c y j d : Nat}

theorem Site.bound (p : Site x l c) : l < 100000000000 ∧ c ≤ 360000 :=
  ⟨p.slot,p.hi⟩

theorem encode (p : Site x l c) : Code (pack x l c) x l c := by
  have := p.bound
  norm_num [pack, Code, scale, stride, width, slots]
  omega

theorem Code.unique (a : Code n x l c) (p : Site x l c) (b : Code n y j d) (q : Site y j d) :
    x=y ∧ l=j ∧ c=d := by
  have := p.bound
  have := q.bound
  norm_num [Code,scale,stride,width,slots] at a b
  have same : x=y := by omega
  omega

theorem Code.size (a : Code n x l c) (p : Site x l c) : 100 ≤ n := by
  have := p.bound
  norm_num [Code,scale,stride,width,slots] at a
  omega

theorem cycle (n : Nat) (h : 0 < n) : valid (n+30*scale*stride) ↔ valid n := by
  constructor
  · rintro ⟨x,l,c,code,site⟩
    have := site.bound
    norm_num [Code,scale,stride,width,slots] at code
    have bound : 30 ≤ x := by omega
    refine ⟨x-30,l,c,by norm_num [Code,scale,stride,width,slots]; omega,Site.periodic.mp ?_⟩
    rwa [Nat.sub_add_cancel bound]
  · rintro ⟨x,l,c,code,site⟩
    refine ⟨x+30,l,c,?_,Site.periodic.mpr site⟩
    norm_num [Code,scale,stride,width,slots] at code ⊢
    omega

theorem spaced (n : Nat) (h : valid n) : 7 ∣ n := by
  obtain ⟨x,l,c,code,_⟩ := h
  norm_num [Code,scale,stride,width,slots] at code
  omega

theorem outside (n : Nat) (h : 30*scale*stride ∣ n) : ¬valid n := by
  rintro ⟨x,l,c,code,site⟩
  have := site.bound
  have small : 21000000000 ∣ n := dvd_trans (by decide : 21000000000 ∣ 30*scale*stride) h
  norm_num [Code,scale,stride,width,slots] at code
  omega

/-- Charge for an operation of slope a/b. It sends the origin of
the key interval in the last row to the first input in row zero. -/
def fee (r : Ratio) :=
  scale*(bias+12) - (r.num*scale*(bias+origin r-width*last))/r.den

/-- The entire address program, independent of the input number. -/
def program : Stencil where
  span := 900*stride
  positive := by decide
  legal := valid
  spaced := spaced
  outside := outside
  cycle := cycle
  skip e := if e then scale*width else scale
  rise := scale*(4*width)
  fee := fee

theorem closed : program.Closed := by
  intro n m ok op
  have grid := spaced _ ok
  cases op with
  | slide e pos eq =>
    change n=m+(if e then scale*width else scale) at eq
    cases e <;> norm_num [scale,width] at eq <;> omega
  | grow =>
    change 7 ∣ n+scale*(4*width)
    exact dvd_add grid (dvd_mul_of_dvd_left (by decide : 7 ∣ scale) _)
  | contract r _ _ eq bill =>
    change m+fee r=_ at bill
    have cover : 7 ∣ fee r := by cases r <;> decide
    cases r <;> simp only [Ratio.den,Ratio.num] at eq bill <;> omega

end Planar.Street
