import MatrixMortality.Pendulum.Rudder

/-!
# Approach to a prescribed kernel

At a hit the kernel has some slope ρ. The last passage aims the
current column at that line. It leaves one congruence on the input
coefficient of the preceding affine passage.
-/

namespace MatrixMortality.Echo.Beacon.Seed
variable {p : Beacon} (v : Seed p)

/-- Pull a possible hit line back through a passage with ratio −r.
The two numbers L and Z specify the resulting line in the chart
(x, x+y); their common scale is immaterial. -/
structure Approach (u d : p.coins) where
  /-- Word acting just before the hit. -/
  turn : List ℕ
  entry : Entry turn
  ratio : p.ratio turn= -p.r
  /-- Passage detecting the computation. -/
  hit : List ℕ
  cut : Entry hit
  paid : p.Hit v.m v.Y hit
  /-- Slope of the kernel of the detecting passage. -/
  slope : ℚ
  kernel : p.ratio hit*slope=1
  /-- First coefficient of the pulled-back equation. -/
  L : p.coins
  /-- Second coefficient, before applying the ratio. -/
  Z : p.coins
  left : (1+p.r)*(L:ℚ)=
    slope*v.m-(slope-1)*p.charge turn+p.r*((1+p.r)*Z)
  right : (1+p.r)*(Z:ℚ)=v.m+(slope-1)*(v.Y*p.toll turn)
  solve : ∃ a : p.coins, d*u∣L*a-u

theorem approach {d u : p.coins} (nz : d≠0) (cost : v.m=(((1+p.rate)*u:p.coins):ℚ))
    (run : p.Extinct 0 v.bits) : Nonempty (v.Approach u d) := by
  have un : u≠0 := by
    intro zero
    exact v.m_ne (by simpa [zero] using cost)
  obtain ⟨j,hits⟩ := v.hits p run
  obtain ⟨bound,k,h,t,power,factor,choose⟩ :=
    p.target j (u := u) (mul_ne_zero nz un)
  obtain ⟨hit,start,paid,kernel⟩ := hits k
  obtain ⟨c,sync,low,whole⟩ := p.choose_time bound
  let n := p.b*c
  have room : 6≤n := by unfold n; omega
  have ev : n%2=0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right
    (dvd_trans (Nat.dvd_of_mod_eq_zero p.even) sync) p.b)
  let M := (1+p.rate)*u
  let Z := u+t*v.echo n
  let w := (1+p.rate)*u+h*(M-p.tilt c)+p.rate*(t*v.echo n)
  have prime : 1+p.rate∣w-h := by
    obtain ⟨a,ha⟩ := p.tilt_odd whole
    obtain ⟨b,hb⟩ := v.echo_even room ev
    refine ⟨u+h*(u-a)+p.rate*t*b,?_⟩
    unfold w M
    linear_combination -h*ha+p.rate*t*hb
  have regular : t∣w-(1+p.rate)*u := by
    refine ⟨p.orbit*(M-p.tilt c)+p.rate*v.echo n,?_⟩
    unfold w
    rw [factor]
    ring
  obtain ⟨l,a,lt,ok⟩ := choose w prime regular
  have small : l≤n := by unfold n; omega
  let L := w-l*h*p.rate^2*(1+p.rate)*(p.rate-1)
  refine ⟨⟨rudder n l,rudder_entry _ _,(p.rudder_timing room small ev).1,hit,start,paid,
    _,kernel,L,Z,?_,?_,a,ok⟩⟩
  · have eq : L=(1+(1+p.rate)*h)*u -
        h*(p.tilt c+l*p.rate^2*(1+p.rate)*(p.rate-1))+p.rate*Z := by
      unfold L w M Z
      ring
    have out := congrArg p.coins.subtype power
    simp at out
    rw [eq,p.rudder_cost room sync small,cost,out]
    simp
    ring
  · have out := congrArg p.coins.subtype power
    simp at out
    rw [cost,out,factor]
    simp [Z]
    linear_combination -(1+p.r)*(t:ℚ)*v.echo_value room small ev

end MatrixMortality.Echo.Beacon.Seed
