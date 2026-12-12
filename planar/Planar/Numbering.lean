import Planar.Street

/-! The address occupies a small fraction of a stride. Equality of
physical exponents therefore separates into equality of logical values
and equality of addresses, even after clearing a denominator of five. -/

namespace Planar.Street
open Mortality OneCounter Sieve
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

/-- Scale divisible by the three denominators and the delimiter spacing. -/
abbrev scale : Nat := 210
/-- Width of one slot, leaving a gap after its largest column. -/
abbrev width : Nat := 600000
/-- Spacing of logical counter values, before scaling. -/
abbrev stride : Nat := 100000000000
/-- Offset available to pay each routine's fixed subtraction. -/
abbrev bias : Nat := 2*stride

/-- Relation between physical exponent n and logical counter, slot and column. -/
def Code (n x l c : Nat) : Prop :=
  n + scale*(bias+width*l+c) = scale*stride*(x+1)

/-- Exponent constructed for a logical address. -/
def pack (x l c : Nat) := scale*stride*(x+1)-scale*(bias+width*l+c)

/-- Periodic predicate, independent of the numerical size of the exponent. -/
def valid (n : Nat) : Prop := ∃ x l c, Code n x l c ∧ Site x l c

variable {n m x l c y j d : Nat}

theorem Code.unique (a : Code n x l c) (p : Site x l c) (b : Code n y j d) (q : Site y j d) :
    x=y ∧ l=j ∧ c=d := by
  have := p.slot
  have := p.hi
  have := q.slot
  have := q.hi
  norm_num [Code, scale, stride, bias, width] at a b
  have same : x=y := by omega
  omega

theorem Code.size (a : Code n x l c) (p : Site x l c) : 10 ≤ n := by
  have := p.slot
  have := p.lo
  have := p.hi
  norm_num [Code, scale, stride, bias, width] at a
  have low : 2 ≤ x := by omega
  omega

theorem encode (p : Site x l c) (hx : 4 ≤ x) : Code (pack x l c) x l c := by
  have := p.slot
  have := p.hi
  norm_num [pack, Code, scale, stride, bias, width]
  omega

theorem cycle (n : Nat) (h : 0 < n) : valid (n+30*scale*stride) ↔ valid n := by
  constructor
  · rintro ⟨x, l, c, code, site⟩
    have pos := site.lo
    norm_num [Code, scale, stride, bias, width] at code
    have bound : 30 ≤ x := by omega
    refine ⟨x-30, l, c, by norm_num [Code, scale, stride, bias, width]; omega, Site.periodic.mp ?_⟩
    rwa [Nat.sub_add_cancel bound]
  · rintro ⟨x, l, c, code, site⟩
    exact ⟨x+30, l, c, by norm_num [Code, scale, stride, bias, width] at code ⊢; omega, Site.periodic.mpr site⟩

theorem spaced (n : Nat) (h : valid n) : 7 ∣ n := by
  obtain ⟨x, l, c, code, _⟩ := h
  norm_num [Code, scale, stride, bias, width] at code
  omega

theorem outside (n : Nat) (h : 30*scale*stride ∣ n) : ¬valid n := by
  rintro ⟨x, l, c, code, site⟩
  have := site.slot
  have := site.lo
  have := site.hi
  norm_num [Code, scale, stride, bias, width] at code h
  omega

/-- The three translations: four slots, one slot and one column. -/
def jump : Edit → Nat | .row => 4*width | .lane => width | .column => 1

/-- Exponent removed after a proportional operation, so the key becomes an input column. -/
def fee (r : Ratio) :=
  scale*(bias+12) - (r.num*scale*(bias+3200*width+(Job.cut r).origin))/r.den

/-- Exponent added by a test or the cleanup loop. -/
def rise (k : Bool) :=
  scale*(3200*width+(Job.add k).origin-12+(if k then stride else 0))

/-- Single periodic program installed in the six-instruction reader. -/
def program : Stencil where
  span := 30*scale*stride
  positive := by decide
  aligned := by decide
  legal := valid
  spaced := spaced
  outside := outside
  cycle := cycle
  skip e := scale*jump e-1
  fee := fee
  rise := rise

/-- Numerical effect of an arithmetic choice, without its scanner side conditions. -/
def Job.applies : Job → Nat → Nat → Prop
  | .cut r, n, m => r.den*(m+fee r)=r.num*n
  | .add k, n, m => m=n+rise k

theorem closed : program.Closed := by
  intro n m ok op
  have grid := spaced _ ok
  cases op with
  | slide e pos eq =>
    change n=m+(scale*jump e-1)+1 at eq
    cases e <;> norm_num [jump, scale, width] at eq <;> omega
  | grow k =>
    change 7 ∣ n+rise k
    exact dvd_add grid (dvd_mul_of_dvd_left (by decide : 7 ∣ scale) _)
  | contract r pos long big input output =>
    change m+fee r=_ at output
    have cover : 7 ∣ fee r := by cases r <;> decide
    cases r <;> simp only [Ratio.den, Ratio.num] at input output <;> omega

theorem slide_decode {e : Edit} (source : Code n x l c) (src : Site x l c)
    (target : Code m y j d) (dst : Site y j d) (eq : n=m+program.board.skip e+1) :
    x=y ∧ (match e with
      | .row => j=l+4 ∧ d=c
      | .lane => j=l+1 ∧ d=c
      | .column => j=l ∧ d=c+1) := by
  have := src.slot
  have := src.hi
  have := dst.slot
  have := dst.hi
  norm_num [Code, scale, stride, bias, width] at source target
  change n=m+(scale*jump e-1)+1 at eq
  have same : x=y := by cases e <;> norm_num [jump, scale, width] at eq <;> omega
  cases e <;> norm_num [jump, scale, width] at eq ⊢ <;> omega

theorem slide_encode (e : Edit) (source : Code n x l c) (target : Code m x j d)
    (dst : Site x j d)
    (eq : match e with
      | .row => j=l+4 ∧ d=c
      | .lane => j=l+1 ∧ d=c
      | .column => j=l ∧ d=c+1) : program.Step n m := by
  have big := target.size dst
  refine ⟨.slide e (by omega) ?_, ⟨x, j, d, target, dst⟩⟩
  change n=m+(scale*jump e-1)+1
  norm_num [Code, scale, stride, bias, width] at source target
  cases e <;> norm_num [jump, scale, width] <;> omega

end Planar.Street
