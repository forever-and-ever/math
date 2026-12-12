import MatrixMortality.Pendulum.Force

/-! # Extending any passage by whole blank periods -/

namespace MatrixMortality.Echo.Beacon
open RationalBlock
variable (p : Beacon)

/-- A run of n full blank periods. -/
def coast (n : ℕ) := p.score 0 (List.replicate (p.period*n) false)

theorem coast_times (n : ℕ) :
    (p.coast n).length=p.periodSize*n ∧ (p.coast n).sum=p.periodSize*n+p.stride*n := by
  rw [coast,score_length,score_sum,sent_blank,List.length_replicate,
    List.length_replicate,periodSize,stride,periodSize]
  have h : 1≤2*p.period := by have := p.pos; omega
  rw [Nat.sub_mul,Nat.sub_mul,one_mul,Nat.add_sub_cancel' (by
    exact Nat.mul_le_mul_right _ (le_mul_of_one_le_left (by omega) h))]
  constructor <;> ring

theorem coast_append (w : List ℕ) (n : ℕ) :
    p.charge (w++p.coast n)=p.charge w ∧ p.toll (w++p.coast n)=p.toll w ∧
    p.ratio (w++p.coast n)=p.ratio w/p.r^(p.stride*n) := by
  have sync : p.period∣(List.replicate (p.period*n) false).length := by simp
  obtain ⟨bill,cast⟩ := p.score_cycle p.scale sync
  rw [marks_blank,add_zero] at bill
  rw [sent_blank,marks_blank,add_zero] at cast
  have beat : gain p.r (p.coast n)=p.r^(p.coast n).sum := by
    have ev : (List.replicate (p.period*n) false).length%2=0 :=
      Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.dvd_of_mod_eq_zero p.even) sync)
    rw [coast,score_gain,score_sum,neg_pow_of_even 1 ev,one_pow,one_mul]
  rw [charge_append,toll_append,ratio,ratio,speed_append,beat,List.length_append,pow_add]
  refine ⟨?_,?_,?_⟩
  · rw [coast,bill,score_length]; ring
  · rw [neg_mul,coast,cast]; ring
  · obtain ⟨left,right⟩ := p.coast_times n
    rw [left,right,pow_add p.r (p.periodSize*n)]
    have unit := p.speed_ne w
    have := p.nonzero
    field_simp

/-- If the input halts, a whole arithmetic progression of lines is killed. -/
theorem Seed.hits (v : Seed p) (run : p.Extinct 0 v.bits) :
    ∃ j : ℕ, ∀ k : ℕ, ∃ w, Entry w ∧ p.Hit v.m v.Y w ∧
      p.ratio w * p.r^(2*p.b*j+p.stride*k)=1 := by
  have live : 0<v.pending.length := by
    have := v.pending_room
    have := p.pos
    omega
  obtain ⟨ks,ok,ali⟩ := (v.pending_iff.mpr run).realize live
  let w := v.launch++ks
  have hit : p.Hit v.m v.Y w := (v.launch_iff _).mpr ok
  have sync : p.periodSize∣ks.length := by simpa using ali.1
  let T := v.base.sum+p.b*(p.sent 0 v.extended).length+v.base.sum+ks.sum
  have speed : p.speed w=p.r^T := by
    have multiple : 2∣p.periodSize :=
      dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero p.even) _
    have left := Nat.mod_eq_zero_of_dvd (dvd_trans multiple sync)
    have right := Nat.mod_eq_zero_of_dvd (dvd_trans (dvd_mul_right _ _) ali.2)
    rw [show w=v.launch++ks from rfl,speed_append,v.launch_speed,gain,
      neg_pow_of_even 1 left,one_pow,one_mul,neg_pow_of_even p.r right,← pow_add]
  have total : p.periodSize∣w.length := by
    rw [List.length_append,v.launch_length]
    exact dvd_add (dvd_mul_of_dvd_right v.width_sync _) sync
  have high : 2*p.b∣T := dvd_add v.launch_aligned ali.2
  have small : 2*p.b∣w.length := dvd_trans
    (mul_dvd_mul_right (Nat.dvd_of_mod_eq_zero p.even) _) total
  let a := w.length
  have big : a ≤ T+p.stride*a :=
    le_trans (le_mul_of_one_le_left (by omega) p.stride_pos) (Nat.le_add_left _ _)
  have mult : 2*p.b∣p.stride := dvd_mul_of_dvd_right
    (mul_dvd_mul_right (Nat.dvd_of_mod_eq_zero p.even) _) _
  obtain ⟨j,hj⟩ := Nat.dvd_sub (dvd_add high (dvd_mul_of_dvd_left mult a)) small
  refine ⟨j,fun k => ?_⟩
  obtain ⟨same,quiet,turn⟩ := p.coast_append w (a+k)
  refine ⟨w++p.coast (a+k),(v.launch_entry.append ks).append _,?_,?_⟩
  · rw [Hit,same,quiet]; exact hit
  · have align : w.length+(2*p.b*j+p.stride*k)=T+p.stride*(a+k) := by
      rw [Nat.mul_add]
      unfold a at big hj ⊢
      omega
    rw [turn,ratio,speed]
    have pow := congrArg (p.r^·) align
    rw [pow_add,pow_add p.r T] at pow
    have := p.nonzero
    field_simp
    linear_combination pow

end MatrixMortality.Echo.Beacon
