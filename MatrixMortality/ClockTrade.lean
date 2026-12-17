import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Two forced trades on a binary alphabet

Nine independently chosen powers occur in a single product. If the output
is a power, its size and two disequalities on the lengths force one of two
complete schedules. The input is initially assumed only to be small.
-/

namespace MatrixMortality.ClockTrade

/-- A scale with room between consecutive powers. -/
structure Dial where
  /-- Ratio of consecutive marks. -/
  q : ℚ
  pos : 0 < q
  small : q ≤ 1/10000

/-- A strictly positive delay, represented by its contraction factor. -/
def Mark (t : Dial) (x : ℚ) : Prop := ∃ n : ℕ, x = t.q^(n+1)

variable {t : Dial} {a b c x y z : ℚ}

namespace Mark

private theorem mul (hx : Mark t x) (hy : Mark t y) : Mark t (x*y) := by
  obtain ⟨n,rfl⟩ := hx
  obtain ⟨m,rfl⟩ := hy
  exact ⟨n+1+m, by rw [← pow_add, add_assoc (n+1)]⟩

private theorem pos (hx : Mark t x) : 0 < x := by
  obtain ⟨n,rfl⟩ := hx
  exact pow_pos t.pos _

private theorem small (hx : Mark t x) : x ≤ 1/10000 := by
  obtain ⟨n,rfl⟩ := hx
  exact (pow_le_of_le_one t.pos.le (by linarith [t.small]) (Nat.succ_ne_zero n)).trans t.small

private theorem gap (hx : Mark t x) (hy : Mark t y) (lt : x < y) : 100*x ≤ y := by
  obtain ⟨n,rfl⟩ := hx
  obtain ⟨m,rfl⟩ := hy
  have unit : t.q ≤ 1 := by linarith [t.small]
  have gt : m < n := by
    by_contra! le
    exact lt.not_ge (pow_le_pow_of_le_one t.pos.le unit (Nat.succ_le_succ le))
  have up := pow_le_pow_of_le_one t.pos.le unit (Nat.succ_le_succ gt)
  rw [pow_succ t.q (m+1)] at up
  calc
    100*t.q^(n+1) ≤ 100*(t.q^(m+1)*t.q) := mul_le_mul_of_nonneg_left up (by norm_num)
    _ ≤ t.q^(m+1) := by
      linarith [mul_le_mul_of_nonneg_left t.small (pow_pos t.pos (m+1)).le,
        pow_pos t.pos (m+1)]

end Mark

private def UnitBand (a : ℚ) := 9/10 ≤ a ∧ a ≤ 11/10
private def Tight (a : ℚ) := 99/100 ≤ a ∧ a ≤ 101/100

private theorem Tight.band (ha : Tight a) : UnitBand a :=
  ⟨by linarith [ha.1], by linarith [ha.2]⟩

private theorem Tight.mul (ha : Tight a) (hb : Tight b) : UnitBand (a*b) := by
  have lo := mul_le_mul ha.1 hb.1 (by norm_num) (by linarith [ha.1])
  have hi := mul_le_mul ha.2 hb.2 (by linarith [hb.1]) (by norm_num)
  exact ⟨by linarith, by linarith⟩

private theorem scaled (hx : Mark t x) (ha : UnitBand a) :
    9*x ≤ 10*(x*a) ∧ 10*(x*a) ≤ 11*x :=
  ⟨by linarith [mul_le_mul_of_nonneg_left ha.1 hx.pos.le],
   by linarith [mul_le_mul_of_nonneg_left ha.2 hx.pos.le]⟩

private theorem same (hx : Mark t x) (hy : Mark t y) (ha : UnitBand a) (hb : UnitBand b)
    (eq : x*a = y*b) : x = y := by
  obtain ⟨x₁,x₂⟩ := scaled hx ha
  obtain ⟨y₁,y₂⟩ := scaled hy hb
  rcases lt_trichotomy x y with h | h | h
  · linarith [hx.gap hy h, hx.pos]
  · exact h
  · linarith [hy.gap hx h, hy.pos]

private theorem single (hx : Mark t x) (hy : Mark t y) (hz : Mark t z)
    (ha : UnitBand a) (hb : UnitBand b) (hc : UnitBand c)
    (eq : x*a = y*b + z*c) : x = y ∨ x = z := by
  obtain ⟨x₁,x₂⟩ := scaled hx ha
  obtain ⟨y₁,y₂⟩ := scaled hy hb
  obtain ⟨z₁,z₂⟩ := scaled hz hc
  rcases lt_trichotomy x y with h | h | h
  · linarith [hx.gap hy h, hx.pos, hz.pos]
  · exact Or.inl h
  · rcases lt_trichotomy x z with l | l | l
    · linarith [hx.gap hz l, hx.pos, hy.pos]
    · exact Or.inr l
    · linarith [hy.gap hx h, hz.gap hx l, hx.pos]

private theorem double (hx : Mark t x) (hy : Mark t y) (hz : Mark t z)
    (ha : UnitBand a) (hb : UnitBand b) (hc : UnitBand c)
    (eq : 2*(x*a) = y*b + z*c) : x = y ∧ x = z := by
  obtain ⟨x₁,x₂⟩ := scaled hx ha
  obtain ⟨y₁,y₂⟩ := scaled hy hb
  obtain ⟨z₁,z₂⟩ := scaled hz hc
  have ly : y ≤ x := le_of_not_gt fun h => by linarith [hx.gap hy h, hz.pos, hx.pos]
  have lz : z ≤ x := le_of_not_gt fun h => by linarith [hx.gap hz h, hy.pos, hx.pos]
  constructor
  · exact ly.eq_of_not_lt (fun h => by linarith [hy.gap hx h, hx.pos]) |>.symm
  · exact lz.eq_of_not_lt (fun h => by linarith [hz.gap hx h, hx.pos]) |>.symm

private theorem tight_one : Tight 1 := by norm_num [Tight]

private theorem Tight.reduce (ha : Tight a) (hx : Mark t x) :
    0 < x*a ∧ x*a ≤ 1/1000 := by
  obtain ⟨lo,hi⟩ := scaled hx ha.band
  exact ⟨by linarith [hx.pos], by linarith [hx.small]⟩

private theorem tight_sub (hx : Mark t x) : Tight (1-x) :=
  ⟨by linarith [hx.small], by linarith [hx.pos]⟩

private theorem tight_ratio {p r : ℚ} (lo : 996/1000 ≤ p) (hi : p ≤ 1004/1000)
    (low : 996/1000 ≤ r) (high : r ≤ 1004/1000) (eq : p*x = r) : Tight x := by
  have pos : 0 < p := by linarith
  exact ⟨(mul_le_mul_iff_right₀ pos).mp (by linarith),
    (mul_le_mul_iff_right₀ pos).mp (by linarith)⟩

variable {s r e u v w h i j d g f o : ℚ}

/-- The scalar equations in order of action. The input is z, the output o.
The nine other parameters are listed in matrix order. -/
structure Passage (s r e u v w h i j z o : ℚ) where
  /-- Reciprocal from the input. -/
  d : ℚ
  /-- Denominator before the product of two delays. -/
  g : ℚ
  /-- Value before the sixth delay. -/
  x : ℚ
  /-- Coefficient at the fifth delay. -/
  f : ℚ
  /-- Coefficient of the output comparison. -/
  a : ℚ
  start : (1-2*z+2*j)*d = 1
  drain : g = 1+i-j*d
  pair : (g+2*h*i)*x = g+h*i
  bend : (1-2*w*x+v*(1-w*x))*f = 1-w*x
  fork : a = 1+u*(1+v*f)+e
  exit : o*((2+r*(1-s))*a-e) = 2*s*r*a

private theorem inner (hw : Mark t w) (hv : Mark t v) (hx : Tight x) :
    Tight (1-w*x) ∧ Tight (1-2*w*x+v*(1-w*x)) := by
  obtain ⟨lo,hi⟩ := hx.reduce hw
  have mid : Tight (1-w*x) := ⟨by linarith, by linarith⟩
  obtain ⟨p,q⟩ := mid.reduce hv
  exact ⟨mid, by constructor <;> linarith⟩

private theorem Passage.bands (p : Passage s r e u v w h i j z o)
    (he : Mark t e) (hu : Mark t u) (hv : Mark t v) (hw : Mark t w)
    (hh : Mark t h) (hi : Mark t i) (hj : Mark t j) (input : |z| ≤ 1/1000) :
    Tight p.d ∧ Tight p.g ∧ Tight p.x ∧ Tight p.f ∧ Tight p.a := by
  obtain ⟨low,high⟩ := abs_le.mp input
  have hd := tight_ratio (by linarith [hj.pos]) (by linarith [hj.small])
    (by norm_num) (by norm_num) p.start
  obtain ⟨j₁,j₂⟩ := hd.reduce hj
  have ratio : 999/1000 ≤ p.g ∧ p.g ≤ 1001/1000 :=
    ⟨by linarith [p.drain, hi.pos], by linarith [p.drain, hi.small]⟩
  obtain ⟨g₁,g₂⟩ := ratio
  have hg : Tight p.g := ⟨by linarith, by linarith⟩
  have joint := hh.mul hi
  have hx := tight_ratio (by linarith [joint.pos]) (by linarith [joint.small])
    (by linarith [joint.pos]) (by linarith [joint.small]) p.pair
  obtain ⟨w₁,w₂⟩ := hx.reduce hw
  obtain ⟨v₁,v₂⟩ := (inner hw hv hx).1.reduce hv
  have hf := tight_ratio (by linarith) (by linarith) (by linarith) (by linarith) p.bend
  obtain ⟨f₁,f₂⟩ := hf.reduce hv
  have lift : Tight (1+v*p.f) := ⟨by linarith, by linarith⟩
  obtain ⟨u₁,u₂⟩ := lift.reduce hu
  exact ⟨hd,hg,hx,hf,by constructor <;> linarith [p.fork, he.pos, he.small]⟩

private theorem front (hs : Mark t s) (hr : Mark t r) (he : Mark t e)
    (hu : Mark t u) (hv : Mark t v) (ho : Mark t o) (sep : r ≠ s)
    (hf : Tight f) (ha : Tight a) (fork : a = 1+u*(1+v*f)+e)
    (eq : o*((2+r*(1-s))*a-e) = 2*s*r*a) :
    o = s*r ∧ e = r ∧ u = s ∧ s*s = (1-s)*(r+s*v*f) := by
  have small := tight_sub hs
  obtain ⟨v₁,v₂⟩ := hf.reduce hv
  have lift : Tight (1+v*f) := ⟨by linarith, by linarith⟩
  obtain ⟨lo,hi⟩ := scaled hr (small.mul ha)
  have out : UnitBand (((2+r*(1-s))*a-e)/2) := by
    constructor <;> linarith [ha.1,ha.2,hr.pos,hr.small,he.pos,he.small]
  have first := same ho (hs.mul hr) out ha.band (by linear_combination eq/2)
  have rate : e = r*((1-s)*a) := by
    refine mul_left_cancel₀ (hs.mul hr).pos.ne' ?_
    rw [first] at eq
    linear_combination -eq
  have second := same he hr tight_one.band (small.mul ha) (by simpa using rate)
  have one := mul_left_cancel₀ hr.pos.ne' (show r*1 = r*((1-s)*a) by
    rw [← rate, second, mul_one])
  have split : s*1 = r*(1-s) + u*((1-s)*(1+v*f)) := by
    rw [second] at fork
    linear_combination one + (1-s)*fork
  have fourth := (single hs hr hu tight_one.band small.band
    (small.mul lift) split).resolve_left (Ne.symm sep)
  refine ⟨first,second,fourth.symm,?_⟩
  rw [← fourth] at split
  linear_combination split

private theorem short (hs : Mark t s) (hv : Mark t v) (hw : Mark t w)
    (hx : Tight x) (hf : Tight f)
    (bend : (1-2*w*x+v*(1-w*x))*f = 1-w*x)
    (pay : s*s = (1-s)*(s*s+s*v*f)) :
    v = s*s ∧ w = s ∧ x*(1+s+s*s) = 1+s := by
  have debt : s*s*1 = v*((1-s)*f) := by
    refine mul_left_cancel₀ hs.pos.ne' ?_
    linear_combination pay
  have fifth := same (hs.mul hs) hv tight_one.band ((tight_sub hs).mul hf) debt
  have paid : (1-s)*f = 1 := by
    rw [fifth] at debt
    exact (mul_left_cancel₀ hv.pos.ne' debt).symm
  rw [← fifth] at bend
  have balance : w*(x*(1+s+s*s)) = s*(1+s) := by
    linear_combination (1-2*w*x+s*s*(1-w*x))*paid - (1-s)*bend
  have low : Tight (1+s) := ⟨by linarith [hs.pos], by linarith [hs.small]⟩
  have high : Tight (1+s+s*s) :=
    ⟨by linarith [hs.pos, (hs.mul hs).pos], by linarith [hs.small, (hs.mul hs).small]⟩
  have sixth := same hw hs (hx.mul high) low.band balance
  rw [sixth] at balance
  exact ⟨fifth.symm,sixth,mul_left_cancel₀ hs.pos.ne' balance⟩

private theorem long (hs : Mark t s) (hr : Mark t r) (hw : Mark t w)
    (hx : Tight x) (bend : (1-2*w*x+s*(1-w*x))*f = 1-w*x)
    (pay : s*s = (1-s)*(r+s*s*f)) :
    r = s*(s*s) ∧ w = s ∧ x*(1+s*s+s*(s*s)) = 1+s*s := by
  have balance : 2*(s*(s*s)*(1-w*x)) =
      r*((1-s)*(1-2*w*x+s*(1-w*x))) + (s*s*w)*x := by
    linear_combination (1-2*w*x+s*(1-w*x))*pay + (1-s)*s*s*bend
  obtain ⟨low,high⟩ := inner hw hs hx
  obtain ⟨second,sixth⟩ := double (hs.mul (hs.mul hs)) hr ((hs.mul hs).mul hw)
    low.band ((tight_sub hs).mul high) hx.band balance
  have rate := mul_left_cancel₀ (hs.mul hs).pos.ne'
    (show s*s*s = s*s*w by linear_combination sixth)
  rw [← second, ← rate] at balance
  refine ⟨second.symm, rate.symm, mul_left_cancel₀ (hs.mul (hs.mul hs)).pos.ne' ?_⟩
  linear_combination -balance

private theorem middle (hs : Mark t s) (hr : Mark t r) (hv : Mark t v) (hw : Mark t w)
    (hx : Tight x) (hf : Tight f) (bend : (1-2*w*x+v*(1-w*x))*f = 1-w*x)
    (pay : s*s = (1-s)*(r+s*v*f)) :
    w = s ∧ ∃ k, Mark t k ∧ r = s*k ∧ x*(1+k+r) = 1+k ∧
      (k = s ∧ v = r ∨ k = s*s ∧ v = s) := by
  have split : s*s*1 = r*(1-s) + (s*v)*((1-s)*f) := by linear_combination pay
  rcases single (hs.mul hs) hr (hs.mul hv) tight_one.band
      (tight_sub hs).band ((tight_sub hs).mul hf) split with left | right
  · subst r
    obtain ⟨fifth,sixth,balance⟩ := short hs hv hw hx hf bend pay
    exact ⟨sixth,s,hs,rfl,balance,Or.inl ⟨rfl,fifth⟩⟩
  · have fifth := mul_left_cancel₀ hs.pos.ne' right
    subst v
    obtain ⟨second,sixth,balance⟩ := long hs hr hw hx bend pay
    exact ⟨sixth,s*s,hs.mul hs,second,by rwa [second],Or.inr ⟨rfl,rfl⟩⟩

private theorem back {k : ℚ} (hs : Mark t s) (hr : Mark t r) (hh : Mark t h)
    (hi : Mark t i) (hj : Mark t j) (hk : Mark t k) (sep : i ≠ j) (hd : Tight d) (hg : Tight g)
    (start : (1-2*z+2*j)*d = 1) (drain : g = 1+i-j*d) (pair : (g+2*h*i)*x = g+h*i)
    (rate : r = s*k) (balance : x*(1+k+r) = 1+k) :
    h = s ∧ i = k ∧ j = r ∧ z = r := by
  have debt : r*g = h*i*(1+k-r) := by
    linear_combination (g+2*h*i)*balance - (1+k+r)*pair
  have coeff : Tight (1+k-r) :=
    ⟨by linarith [hk.pos,hr.small], by linarith [hk.small,hr.pos]⟩
  have joint := same hr (hh.mul hi) hg.band coeff.band debt
  have paid : g = 1+k-r := by
    rwa [← joint, mul_right_inj' hr.pos.ne'] at debt
  have split : i*1 = k*(1-s) + j*d := by linear_combination paid - drain - rate
  have eighth :=
    (single hi hk hj tight_one.band (tight_sub hs).band hd.band split).resolve_right sep
  have seventh := mul_right_cancel₀ hk.pos.ne' (show h*k = s*k by
    rw [← eighth] at rate ⊢
    exact joint.symm.trans rate)
  have last : j*d = r*1 := by
    rw [eighth] at drain
    linear_combination drain - paid
  have ninth := same hj hr hd.band tight_one.band last
  have unit : d = 1 := mul_left_cancel₀ hj.pos.ne' (by rwa [← ninth] at last)
  rw [unit] at start
  exact ⟨seventh,eighth,ninth,by linarith⟩

/-- A mark at the output forces the entire schedule and certifies that
the input was itself a mark. The two disequalities can be imposed by residues. -/
theorem Passage.force (p : Passage s r e u v w h i j z o)
    (hs : Mark t s) (hr : Mark t r) (he : Mark t e) (hu : Mark t u)
    (hv : Mark t v) (hw : Mark t w) (hh : Mark t h) (hi : Mark t i) (hj : Mark t j)
    (diff : r ≠ s) (sep : i ≠ j) (input : |z| ≤ 1/1000) (hit : Mark t o) :
    o = s*r ∧ z = r ∧ e = r ∧ u = s ∧ w = s ∧ h = s ∧ j = r ∧
      ((r = s*s ∧ i = s ∧ v = r) ∨ (r = s*(s*s) ∧ i = s*s ∧ v = s)) := by
  obtain ⟨hd,hg,hx,hf,ha⟩ := p.bands he hu hv hw hh hi hj input
  obtain ⟨out,third,fourth,pay⟩ := front hs hr he hu hv hit diff hf ha p.fork p.exit
  obtain ⟨sixth,k,hk,rate,balance,choices⟩ := middle hs hr hv hw hx hf p.bend pay
  obtain ⟨seventh,eighth,ninth,source⟩ :=
    back hs hr hh hi hj hk sep hd hg p.start p.drain p.pair rate balance
  refine ⟨out,source,third,fourth,sixth,seventh,ninth,?_⟩
  rcases choices with ⟨rfl,fifth⟩ | ⟨rfl,fifth⟩
  · exact Or.inl ⟨rate,eighth,fifth⟩
  · exact Or.inr ⟨rate,eighth,fifth⟩

/-- Even an incorrectly timed product has small output. -/
theorem Passage.bound (p : Passage s r e u v w h i j z o)
    (hs : Mark t s) (hr : Mark t r) (he : Mark t e) (hu : Mark t u)
    (hv : Mark t v) (hw : Mark t w) (hh : Mark t h) (hi : Mark t i) (hj : Mark t j)
    (input : |z| ≤ 1/1000) : 0 < o ∧ o ≤ 1/1000 := by
  obtain ⟨_,_,_,_,ha⟩ := p.bands he hu hv hw hh hi hj input
  obtain ⟨lo,_⟩ := scaled hr ((tight_sub hs).mul ha)
  have denom : 1 ≤ (2+r*(1-s))*p.a-e := by linarith [hr.pos, he.small, ha.1]
  obtain ⟨low,_⟩ := ha.reduce (hs.mul hr)
  have pos : 0 < (2+r*(1-s))*p.a-e := by linarith
  obtain ⟨_,hi'⟩ := scaled (hs.mul hr) ha.band
  exact ⟨(mul_lt_mul_iff_left₀ pos).mp (by linarith [p.exit]),
    (mul_le_mul_iff_left₀ pos).mp (by linarith [p.exit, (hs.mul hr).small])⟩

/-- Both schedules work for every positive delay. -/
theorem offers (hs : Mark t s) :
    Nonempty (Passage s (s*s) (s*s) s (s*s) s s s (s*s) (s*s) (s*(s*s))) ∧
    Nonempty (Passage s (s*(s*s)) (s*(s*s)) s s s s (s*s) (s*(s*s))
      (s*(s*s)) (s*(s*(s*s)))) := by
  have p : 0 < s := hs.pos
  have cut : 0 < 1-s := by linarith [hs.small]
  constructor
  · have den : 0 < 1+s+s*s := by positivity
    refine ⟨⟨1,1+s-s*s,(1+s)/(1+s+s*s),1/(1-s),1/(1-s),
      by ring, by ring, ?_, ?_, ?_, ?_⟩⟩ <;> field_simp <;> ring
  · have den : 0 < 1+s*s+s*(s*s) := by positivity
    refine ⟨⟨1,1+s*s-s*(s*s),(1+s*s)/(1+s*s+s*(s*s)),(1-s+s*s)/(1-s),1/(1-s),
      by ring, by ring, ?_, ?_, ?_, ?_⟩⟩ <;> field_simp <;> ring

local notation "B" => (64 : ℚ)

/-- Normalized cleanup row. Only the last row of a cycle has cost k = 1. -/
def turn (b x : ℚ) (j k : ℕ) := (B^j + b*(1-B^j/x))/B^k

private theorem spacing {m n : ℕ} (lt : m < n) : B*B^m ≤ B^n := by
  rw [← pow_succ']
  exact pow_le_pow_right₀ (by norm_num) lt

/-- A final power checks the entire reading even on a decrement row. -/
theorem descent {j k : ℕ} (cost : k ≤ 1) (size : 4 ≤ j)
    (nz : b ≠ 0) (coeff : |b| ≤ 8) (big : 64 ≤ |x|) :
    64 ≤ turn b x j k ∧ ∀ m : ℕ, turn b x j k = B^m ↔ j = m+k ∧ x = B^j := by
  have large : B^4 ≤ B^j := pow_le_pow_right₀ (by norm_num) size
  have small : B^k ≤ B^1 := pow_le_pow_right₀ (by norm_num) cost
  have xp : 0 < |x| := by linarith
  have ratio : |B^j/x| ≤ B^j/64 := by
    rw [abs_div, abs_of_pos (show 0 < B^j by positivity)]
    exact (div_le_iff₀ xp).mpr (by
      linarith [mul_le_mul_of_nonneg_left big (pow_pos (by norm_num : 0 < B) j).le])
  have bound : |b*(1-B^j/x)| ≤ B^j/2 := by
    rw [abs_mul]
    have diff := abs_sub (1:ℚ) (B^j/x)
    rw [abs_one] at diff
    linarith [mul_le_mul_of_nonneg_right coeff (abs_nonneg (1-B^j/x))]
  obtain ⟨lo,hi⟩ := abs_le.mp bound
  have pk : 0 < B^k := by positivity
  constructor
  · exact (le_div_iff₀ pk).mpr (by linarith)
  · intro m
    rw [turn, div_eq_iff pk.ne', ← pow_add]
    constructor
    · intro eq
      have read : j = m+k := by
        rcases lt_trichotomy j (m+k) with lt | hit | lt
        · linarith [spacing lt]
        · exact hit
        · linarith [spacing lt]
      rw [← read] at eq
      have zero := (mul_eq_zero.mp (show b*(1-B^j/x) = 0 by linarith)).resolve_left nz
      exact ⟨read, ((div_eq_one_iff_eq (abs_pos.mp xp)).mp (by linarith : B^j/x = 1)).symm⟩
    · rintro ⟨rfl,rfl⟩
      rw [div_self (by positivity : B^(m+k) ≠ 0), sub_self, mul_zero, add_zero]

end MatrixMortality.ClockTrade
