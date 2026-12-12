import MatrixMortality.Pendulum.Alternation

/-!
# The extrapolated wait

A physical gap of length n+1 realizes wait n. At gap zero the
extrapolation is wait −1. In lists we use 0 as the placeholder at
the head of a passage; these four quantities include that correction.
-/

namespace MatrixMortality.Echo.Beacon
open RationalBlock

variable (p : Beacon)

/-- Radix of this program. -/
abbrev r := p.scale.r

theorem above : 1<p.r := p.scale.big
theorem positive : 0<p.r := lt_trans zero_lt_one p.above
theorem nonzero : p.r≠0 := p.positive.ne'

/-- Value of the input digits, including the extrapolation. -/
def bid (w : List ℕ) := value p.r w - 1
/-- Signed pulse polynomial, shifted back one tick. -/
def call (w : List ℕ) := pulse p.r w / (-p.r)
/-- Gain of the output clock, shifted back one tick. -/
def speed (w : List ℕ) := gain p.r w / (-p.r)
/-- Input cost relative to the blank period. -/
def charge (w : List ℕ) := p.bid w + (p.r^w.length-1)*p.readout p.scale 0
/-- Output cost relative to the regular pulse train, before the starting delay. -/
def toll (w : List ℕ) := -(p.b:ℚ)*p.call w + (p.speed w-1)*p.bias p.r
/-- Ratio of the two gains. -/
def ratio (w : List ℕ) := p.r^w.length/p.speed w
/-- A passage must start with the extrapolated gap. -/
def Entry (w : List ℕ) : Prop := ∃ t, w=0::t

theorem speed_ne (w : List ℕ) : p.speed w ≠ 0 := by
  have nz := neg_ne_zero.mpr p.nonzero
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (pow_ne_zero _ nz)) nz

theorem ratio_ne (w : List ℕ) : p.ratio w ≠ 0 :=
  div_ne_zero (pow_ne_zero _ p.nonzero) (p.speed_ne w)

theorem Entry.append {w : List ℕ} (entry : Entry w) (ds : List ℕ) : Entry (w++ds) := by
  obtain ⟨t,rfl⟩ := entry
  exact ⟨t++ds,rfl⟩

theorem speed_append (w v : List ℕ) : p.speed (w++v)=p.speed w*gain p.r v := by
  rw [speed,speed,gain_append]
  ring

theorem call_append (w v : List ℕ) :
    p.call (w++v)=p.call w+p.speed w*pulse p.r v := by
  rw [call,call,speed,pulse_append]
  ring

theorem charge_append (w v : List ℕ) :
    p.charge (w++v)=p.charge w+p.r^w.length*
      (value p.r v + (p.r^v.length-1)*p.readout p.scale 0) := by
  rw [charge,charge,bid,bid,value_append,List.length_append,pow_add]
  ring

theorem toll_append (w v : List ℕ) :
    p.toll (w++v)=p.toll w+p.speed w*
      (-(p.b:ℚ)*pulse p.r v + (gain p.r v-1)*p.bias p.r) := by
  rw [toll,toll,call_append,speed_append]
  ring

/-- Denominator-cleared aperture for one fixed starting column. -/
def Hit (m Y : ℚ) (w : List ℕ) : Prop := p.charge w + Y*p.toll w=m

end MatrixMortality.Echo.Beacon
