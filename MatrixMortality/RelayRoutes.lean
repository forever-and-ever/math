import MatrixMortality.RelayPlate

/-!
# What the complete packets deliver

The correction train signs and positions are computed in the Laurent
ring. Here we evaluate them in physical coordinates and keep every
power, including those past the last read of the segment.
-/

namespace MatrixMortality.HeptagonalRelay
open ReturnHinge

namespace Packet

/-- Predicted data in the coordinate before multiplication by the gain. -/
def pulse (a : ℚ) : Packet → ℚ
  | start => 1+a
  | earlyPlus | latePlus => 1
  | earlyMinus | lateMinus => -1
  | finish => -(1-a)

/-- Each copy of a correction is made by a signed translate of a full train. -/
def pay (p : Packet) (t : Track) (x : ℚ) := value x (p.correction t)*wheel x

/-- The only unabsorbed contributions in the storage area. -/
def stored (p : Packet) (t : Track) (x : ℚ) := value x (ones (p.bits t))

variable {q x : ℚ} {s : Place q}

private theorem scale (p : Packet) (m : Mesh s x) :
    value x p.target / wheel x = gear x * pulse (rim x) p := by
  have plus := numerator x
  have minus : value x (U.map fun (i,a) => (i,-a)) = -(tooth x*hub x) := by
    norm_num [U,value,tooth,hub,zpow_ofNat]
    ring
  cases p with
  | start =>
    rw [pulse,launch m.hub_ne]
    norm_num [value,target,tooth,zpow_ofNat]
    ring
  | earlyPlus | latePlus => rw [target,pulse,plus,mul_one,gear]
  | earlyMinus | lateMinus => rw [target,pulse,minus,neg_div,gear,mul_neg_one]
  | finish =>
    have id : value x finish.target = -(tooth x*(tooth x+hub x)) := by
      norm_num [value,target,tooth,hub,zpow_ofNat]
      ring
    have u := m.hub_ne
    have w := m.wheel_ne
    rw [id,rim,pulse,gear]
    field_simp
    ring

theorem signal (p : Packet) (m : Mesh s x) (hx : x ≠ 0) :
    value x N / wheel x * value x (ones p.pins) + p.pay .signal x =
      gear x * pulse (rim x) p + p.stored .signal x := by
  have moved : value x p.remainder + p.pay .signal x = p.stored .signal x := by
    simpa only [pay,stored,train,spill] using p.transfer .signal hx
  rw [← moved,← p.scale m,div_mul_eq_mul_div,p.route hx,train,add_div,
    mul_div_cancel_left₀ _ m.wheel_ne,add_assoc]

theorem front (p : Packet) (hx : x ≠ 0) :
    value x (ones p.pins) + p.pay .before x = p.stored .before x := by
  simpa only [pay,stored,train,spill] using p.transfer .before hx

theorem back (p : Packet) (hx : x ≠ 0) :
    -value x (ones p.pins) + p.pay .after x = p.stored .after x := by
  have neg (l : List ℤ) : value x (l.map fun i => (i,-1)) = -value x (ones l) := by
    induction l with
    | nil => simp [value,ones]
    | cons d ds ih =>
      rw [List.map_cons,value,ih,ones,ones,List.map_cons,value]
      push_cast
      ring
  simpa only [pay,stored,train,spill,neg] using p.transfer .after hx

end Packet

theorem early (x : ℚ) : (1-x)*wheel x = 1-x^7 := by rw [wheel]; ring

theorem late {x : ℚ} (hx : x ≠ 0) :
    (x^(-6:ℤ)-x^(-7:ℤ))*wheel x = 1-x^(-7:ℤ) := by
  simp only [zpow_neg,zpow_ofNat]
  field_simp
  rw [wheel]
  ring

namespace Plate

variable {q : ℚ} {s : Place q} {B : ℕ} {p : Plate q}

/-- Marker and challenge response at the origin of the packet. -/
def notch (p : Plate q) := (q^7)⁻¹+p.challenge

/-- The entire high response, with the lag removed. -/
def high (p : Plate q) := p.notch+p.twin*(value p.x N/wheel p.x)

/-- High contributions of individual pins, at their physical offsets. -/
def fire (p : Plate q) (t : ℤ) (pins : List ℤ) :=
  (pins.map fun i => (q^7)^(t+i*p.pitch-p.lag)*(p.mask-p.taps)).sum

namespace Ready

variable (a : p.Ready s B) (h : Quiet q (fee B))

theorem shift_ne (p : Plate q) (h : Quiet q (fee B)) : p.x ≠ 0 :=
  pow_ne_zero _ (pow_ne_zero _ h.sign.ne)

include a h

theorem shift : p.mask-p.taps = (q^7)^p.lag * p.high := by
  have nz : q^7 ≠ 0 := pow_ne_zero _ h.sign.ne
  have hx := shift_ne p h
  have lag := a.lag
  have bit : (q^7)^p.lag*(q^7)⁻¹ = (q^7)^(p.lag-1) := by
    rw [← div_eq_mul_inv,div_eq_iff nz,← pow_succ,Nat.sub_add_cancel (by omega)]
  have count : (q^7)^(p.lag-p.pitch)*p.x = (q^7)^p.lag := by
    rw [x,← pow_add,Nat.sub_add_cancel (by omega)]
  change p.mask-p.taps = (q^7)^p.lag*((q^7)⁻¹+p.challenge+p.twin*(value p.x N/wheel p.x))
  rw [Plate.mask,← impulse hx]
  linear_combination -bit + (p.twin * value p.x N / wheel p.x)*count

theorem fire_eq (t : ℤ) (l : List ℤ) :
    p.fire t l = (q^7)^t*(value p.x (ones l)*p.high) := by
  have nz : q^7 ≠ 0 := pow_ne_zero _ h.sign.ne
  induction l with
  | nil => simp [fire,ones,value]
  | cons d ds ih =>
    have shot : (q^7)^(t+d*p.pitch-p.lag)*(p.mask-p.taps) =
        (q^7)^t*p.x^d*p.high := by
      rw [a.shift h,← mul_assoc,← zpow_natCast ((q^7)) p.lag,← zpow_add₀ nz,
        sub_add_cancel,zpow_add₀ nz,mul_comm d,zpow_mul,zpow_natCast,x]
    rw [fire,List.map_cons,List.sum_cons,shot,← fire,ih,
      ones,ones,List.map_cons,value,Int.cast_one,mul_one]
    ring

theorem train_eq (t : ℤ) :
    p.fire t [0,1,2,3,4,5,6] =
      (q^7)^t*(wheel p.x*p.notch + p.twin*value p.x N) := by
  have m := a.mesh h
  rw [a.fire_eq h,show ones [0,1,2,3,4,5,6] = D from rfl,train,Plate.high,
    mul_add,mul_left_comm (wheel p.x) p.twin,mul_div_cancel₀ _ m.wheel_ne]

theorem packet (t : ℤ) (c : Packet) :
    p.fire t c.pins + (q^7)^t*(p.twin*c.pay .signal p.x) =
      (q^7)^t*(value p.x (ones c.pins)*p.notch+
        p.dial.gain*Packet.pulse p.dial.edge c+p.twin*c.stored .signal p.x) := by
  have eq := c.signal (a.mesh h) (shift_ne p h)
  rw [a.fire_eq h,Plate.high]
  change _ = (q^7)^t*(value p.x (ones c.pins)*p.notch+
    p.twin*gear p.x*Packet.pulse (rim p.x) c+p.twin*c.stored .signal p.x)
  linear_combination (q^7)^t * p.twin * eq

theorem endpin (t : ℤ) :
    p.fire t [0] = (q^7)^t*(p.notch-p.dial.gain*p.dial.device.delta-p.twin*p.x⁻¹) := by
  have eq := (a.mesh h).restore (shift_ne p h)
  rw [a.fire_eq h,Plate.high,eq]
  change _ = (q^7)^t*(p.notch-p.twin*gear p.x*(rim p.x-1/rim p.x)-p.twin*p.x⁻¹)
  simp only [ones,List.map_cons,List.map_nil,value,zpow_zero,Int.cast_one]
  ring

theorem reset : p.base-p.challenge =
    p.bed+(q^7)^p.frame*(p.base-p.challenge-p.mask) := by
  have u := (a.periodic h).1
  rw [Plate.base]
  field_simp
  ring

end Ready
end Plate
end MatrixMortality.HeptagonalRelay
