import MatrixMortality.Pendulum.Spare

/-!
# Steering through the vertical line

Advancing one pulse changes the output by (1+r) times a unit. Repeating
the same change makes both costs multiples of any prescribed modulus.
-/

namespace MatrixMortality.Echo.Beacon
open RationalBlock
variable (p : Beacon)

/-- One nick after the initial neutral passage changes the output by this many units. -/
def exit (Y : p.coins) := -Y*p.R*p.b*p.rate^p.h

theorem nick_price : ∃ a : p.coins, p.price p.nick=(a:ℚ) := by
  let n := p.period*2
  have align : p.period∣n := dvd_mul_right _ _
  have high : p.span=p.b*n := by unfold span periodSize n; ring
  refine ⟨p.ink p.nick-p.bill n,?_⟩
  rw [price,p.nick_form.1,high]
  simp [p.bill_val align]
  ring

/-- Sum of the gains preceding n copies. -/
def steps (n : ℕ) := ∑ i ∈ Finset.range n, p.R^i

theorem steps_next (n : ℕ) : p.steps (n+1) = 1+p.R*p.steps n := by
  rw [steps,steps,Finset.sum_range_succ',Finset.mul_sum,add_comm,pow_zero]
  simp only [pow_succ']

theorem steps_mod (c : p.coins) (unit : c≠0) :
    ∃ n, p.steps n≠0 ∧ c ∣ p.steps n := by
  have high : 1 < (p.R:ℚ) := by
    rw [R_val]
    exact one_lt_pow₀ p.above (by unfold span; have := p.period_pos; omega)
  have nz : p.R-1≠0 := sub_ne_zero.mpr (fun h => high.ne
    (by rw [h]; simp))
  obtain ⟨S,s,fin,f,_,same⟩ := p.test (mul_ne_zero unit nz)
  obtain ⟨n,pos,pow⟩ := unit_cycle (p.R_unit.map f)
  obtain ⟨d,hd⟩ := (same (p.R^n) 1).mp (by rw [map_pow,pow,map_one])
  refine ⟨n,?_,d,mul_right_cancel₀ nz ?_⟩
  · intro zero
    have e : p.R^n=1 := sub_eq_zero.mp (by
      rw [← geom_sum_mul]
      change p.steps n*_=0
      rw [zero,zero_mul])
    have v : (p.R:ℚ)^n=1 := by
      change p.coins.subtype p.R ^ n=1
      rw [← map_pow,e,map_one]
    exact (one_lt_pow₀ high pos.ne').ne' v
  · rw [steps,geom_sum_mul,hd]; ring

private def repeatNick : ℕ → List ℕ
  | 0 => []
  | n+1 => p.nick ++ repeatNick n

private theorem repeated (n : ℕ) :
    let w := p.repeatNick n
    gain p.r w=p.r^w.length ∧
    p.price w=p.price p.nick*(p.steps n:ℚ) ∧
    (-(p.b:ℚ)*pulse p.r w+(gain p.r w-1)*p.bias p.r) =
      -p.b*p.r^p.h*(1+p.r)*(p.steps n:ℚ) := by
  induction n with
  | zero => simp [repeatNick,price,gain,value,pulse,steps]
  | succ n ih =>
    obtain ⟨time,paid,out⟩ := ih
    obtain ⟨size,mult,shock⟩ := p.nick_form
    dsimp only
    rw [repeatNick,gain_append,List.length_append,mult,size,pow_add,price_append,size,
      paid,pulse_append,mult,shock,p.steps_next]
    have ex : ((1+p.R*p.steps n:p.coins):ℚ)=1+p.r^p.span*(p.steps n:ℚ) := by simp
    rw [ex]
    refine ⟨by rw [time],by ring,?_⟩
    linear_combination p.r^p.span*out-p.bar_pulse

/-- The first passage is neutral; all subsequent nicks have the same input cost. -/
theorem detour {Y : p.coins} (n : ℕ) :
    ∃ w, Entry w ∧ p.speed w=p.r^w.length ∧
      p.charge w=p.charge p.idle+(p.R:ℚ)*p.price p.nick*(p.steps n:ℚ) ∧
      (Y:ℚ)*p.toll w=(((1+p.rate)*(p.exit Y*p.steps n):p.coins):ℚ) := by
  obtain ⟨time,paid,out⟩ := p.repeated n
  refine ⟨p.idle++p.repeatNick n,p.idle_entry.append _,?_,?_,?_⟩
  · rw [speed_append,time,idle_speed,List.length_append,idle_length,pow_add]
  · rw [charge_append,idle_length,← price,paid,R_val]; ring
  · rw [toll_append,idle_toll,idle_speed,out]
    simp [exit]
    ring

namespace Seed
variable {p} (v : Seed p)

/-- Scale-free cost of a single shifted pulse. -/
def punch := p.exit (p.rate^p.lag v.bits)

theorem punch_unit : IsUnit v.punch :=
  (((p.rate_unit.pow _).neg.mul p.R_unit).mul p.b_unit).mul (p.rate_unit.pow _)

theorem single :
    ∃ w, Entry w ∧ p.ratio w=1 ∧ v.Y*p.toll w=(((1+p.rate)*v.punch:p.coins):ℚ) := by
  obtain ⟨w,e,t,_,h⟩ := p.detour (Y := p.rate^p.lag v.bits) 1
  refine ⟨w,e,by rw [ratio,t,div_self (pow_ne_zero _ p.nonzero)],?_⟩
  simpa [steps,punch,Y,boost] using h

/-- A passage with any given rational pole, up to a translation in dR. -/
theorem pole (d : p.coins) (nz : d≠0) (z : ℚ) :
    ∃ (w : List ℕ) (k : p.coins), Entry w ∧ p.ratio w=1 ∧
      v.m-p.charge w=v.Y*p.toll w*(z+(d:ℚ)*k) := by
  let D : p.coins := z.den
  have hnz : D≠0 := Nat.cast_ne_zero.mpr z.den_ne_zero
  obtain ⟨n,nonzero,k,hk⟩ := p.steps_mod _ (mul_ne_zero p.plus_one_ne hnz)
  obtain ⟨w,e,level,fee,out⟩ := p.detour (Y := p.rate^p.lag v.bits) n
  obtain ⟨a,ha⟩ := p.nick_price
  obtain ⟨b,hb⟩ := p.idle_cost
  let g := v.punch*p.steps n
  have gnz : g≠0 := mul_ne_zero v.punch_unit.ne_zero nonzero
  have made : v.Y*p.toll w=(((1+p.rate)*g:p.coins):ℚ) := by
    simpa [Y,boost,punch,g] using out
  have price : p.charge w=(((1+p.rate)*(b+p.R*a*D*k):p.coins):ℚ) := by
    rw [fee,hb,ha,hk]
    simp
    ring
  let x : p.coins := v.punch*(1+p.rate)*k*z.num
  have xval : (x:ℚ)=(g:ℚ)*z := by
    simp only [g,x,hk,D]
    push_cast
    rw [← Rat.mul_den_eq_num z]
    ring
  obtain ⟨u,cost⟩ := v.credit
  obtain ⟨t,l,start,ratio,same,hit,j,hj⟩ :=
    p.adjust e level price _ (u-x) (mul_ne_zero nz gnz)
  refine ⟨t,-j,start,ratio,?_⟩
  have rel : u-l=x+g*d*(-j) := by linear_combination -hj
  rw [same,made,cost,hit]
  have eq := congrArg p.coins.subtype rel
  simp [xval] at eq
  simp
  linear_combination (1+p.r)*eq

end Seed
end MatrixMortality.Echo.Beacon
