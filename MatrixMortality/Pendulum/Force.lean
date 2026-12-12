import MatrixMortality.Pendulum.Launch

/-! # No passage can skip part of the launch -/

namespace MatrixMortality.Echo
open RationalBlock

namespace Scale.Stream

theorem Bound.relax {s : Scale} {v : s.Stream} {m n : ℤ} (h : v.Bound m) (le : m≤n) :
    v.Bound n := fun i => (h i).trans le

theorem digits {s : Scale} {xs : List ℕ} {b : ℕ} (bound : ∀ k ∈ xs, k≤b) :
    (finite s xs).Bound b := by
  intro i
  change |(xs.getD i 0:ℤ)|≤_
  rw [abs_of_nonneg (by positivity)]
  by_cases low : i<xs.length
  · rw [List.getD_eq_getElem _ _ low]
    exact_mod_cast bound _ (List.getElem_mem low)
  · rw [List.getD_eq_default _ _ (by omega)]
    omega

end Scale.Stream

namespace Beacon
open Scale
variable (p : Beacon)

theorem ample : 8*(2*(p.b:ℤ))<p.scale.q := by
  have even := p.even
  have pos := p.pos
  have large : 2≤p.stride :=
    le_mul_of_le_of_one_le (by omega) p.period_pos
  have le := mul_le_mul_of_nonneg_left (show (2:ℤ)≤p.stride by exact_mod_cast large)
    (by positivity : 0≤8*(p.b:ℤ)+1)
  change _<(8*(p.b:ℤ)+1)*p.stride
  omega

theorem toll_small (w : List ℕ) :
    p.scale.Has (-p.r*p.toll w) (4*(2*(p.b:ℤ))) := by
  let s := p.scale
  have sig : s.Has (pulse p.r w) 1 := ⟨s.sounds w,s.sounds_value w,s.sounds_bound w⟩
  have back := ((p.bias_small s).turn w.sum).signMul w.length
  have full := ((sig.mul (-(p.b:ℤ))).add back).add ((p.bias_small s).delay 1)
  obtain ⟨v,eq,low⟩ := full
  refine ⟨v,?_,low.relax (by rw [abs_neg,abs_of_nonneg (Int.natCast_nonneg _)]; omega)⟩
  rw [eq,toll,call,speed,gain,pow_one,Int.cast_neg,Int.cast_natCast]
  have := p.nonzero
  change - (p.b:ℚ)*pulse p.r w + (-1:ℚ)^w.length*((-p.r)^w.sum*p.bias p.r) +
    p.r*p.bias p.r=_
  field_simp
  ring

namespace Seed
variable {p} (v : Seed p)

theorem m_ne : v.m≠0 := by
  intro zero
  let E := p.drum p.scale 0
  let one := Stream.one p.scale
  have base : one.Bound 1 := fun i => by simp only [one,Stream.single]; split <;> norm_num
  have b := p.b_pos
  obtain ⟨tail,eq,small⟩ := Has.const p.scale 0
  have test : value p.r v.launch=(one.add E).val 0-
      p.r^v.launch.length*E.val 0+p.r^1*tail.val 0 := by
    have paid := v.launch_charge.trans zero
    rw [charge,bid] at paid
    simp only [Stream.add,one,Stream.one,Stream.finite,List.drop_zero,value,eq]
    change _ = _ + p.readout p.scale 0 - _ * p.readout p.scale 0 + _
    push_cast
    linear_combination paid
  have check := Stream.observe _ _ _ _ p.room
    ((base.add (p.drum_small p.scale 0)).relax (by omega))
    (p.drum_small p.scale 0) (small.relax (by simp)) v.launch v.launch.length 1 test
    (show 0<1 by decide)
  obtain ⟨ds,h⟩ := v.launch_entry
  have two := (p.limits 0).2.mpr (dvd_zero _)
  simp [h,one,Stream.add,Stream.single,Stream.delay,drum,periodic,two] at check

private theorem early {w : List ℕ} (hit : p.Hit v.m v.Y w)
    {i : ℕ} (low : i<p.lag v.bits-1) :
    (w.getD i 0 : ℤ) = (v.launch.getD i 0 : ℤ) +
      (if i<v.launch.length then 0 else (p.program (i-v.launch.length) : ℤ)) -
      (if i<w.length then 0 else (p.program (i-w.length) : ℤ)) := by
  let E := p.drum p.scale 0
  let start := (Stream.finite p.scale v.launch).add (E.delay v.launch.length)
  have small : start.Bound (2*(2*p.b)) := by
    have cap : (Stream.finite p.scale v.launch).Bound (2*p.b) := by
      exact_mod_cast Stream.digits (s := p.scale) v.launch_small
    exact (cap.add ((p.drum_small p.scale 0).delay _)).relax (by omega)
  obtain ⟨tail,eq,good⟩ := p.toll_small w
  have test : value p.r w=start.val 0-p.r^w.length*E.val 0+
      p.r^(p.lag v.bits-1)*tail.val 0 := by
    have paid := hit.trans v.launch_charge.symm
    rw [charge,charge,bid,bid] at paid
    have exp : p.lag v.bits-1+1=p.lag v.bits := by
      have := p.period_pos
      unfold lag
      omega
    have power : p.r^(p.lag v.bits-1)*p.r=v.Y := by rw [← pow_succ,exp]; rfl
    simp only [start,Stream.add,Stream.delay_zero,Stream.finite,List.drop_zero,eq]
    change _ = value p.r v.launch+p.r^v.launch.length*p.readout p.scale 0 -
      p.r^w.length*p.readout p.scale 0 + _
    linear_combination paid + p.toll w*power
  have same := Stream.observe _ _ _ _ p.ample small
    ((p.drum_small p.scale 0).relax (by omega)) good _ _ _ test low
  simpa only [start,E,Stream.add,Stream.finite,Stream.delay,drum,periodic,
    zero_mul,zero_add] using same

private theorem span : p.b*v.bits.length+p.periodSize≤p.width v.bits := by
  have pos : 0<v.bits.length := List.length_pos_of_ne_nil v.live
  have hp := Nat.le_of_dvd pos v.sync
  rw [periodSize,mul_comm p.period,← Nat.mul_add,width]
  have : 2*v.bits.length≤p.extent v.bits :=
    Nat.mul_le_mul_right _ (by omega : 2≤8*p.period+8)
  exact Nat.mul_le_mul_left _ (by omega)

private theorem last_blank :
    v.launch.getD (v.launch.length-p.periodSize) 0=0 := by
  have high := v.span
  have h : (v.first++v.middle).length=2*p.width v.bits := by
    rw [List.length_append,v.first_length,v.middle_length]; omega
  rw [v.launch_length,launch,List.getD_append_right _ _ _ _ (by omega),h]
  have size : (p.mute.score 0 v.blanks).length=p.b*v.bits.length := by
    rw [score_length,blanks,List.length_replicate]; rfl
  rw [base,sleeve,List.getD_append_right _ _ _ _ (by omega)]
  simp [List.getD]

private theorem extent_of_hit {w : List ℕ} (hit : p.Hit v.m v.Y w) :
    v.launch.length≤w.length := by
  by_contra! short
  let N := p.periodSize
  have pos : 0<N := p.period_pos
  have whole : N∣v.launch.length := by
    rw [launch_length]
    exact dvd_mul_of_dvd_right v.width_sync _
  have space : v.launch.length+N≤p.lag v.bits-1 := by
    rw [launch_length,lag]
    change _+N≤_+3*N-1
    omega
  let i := v.launch.length+w.length%N
  have here : v.launch.length≤ i := by unfold i; omega
  have bound : i<v.launch.length+N := by
    have := Nat.mod_lt w.length pos
    unfold i
    omega
  have marker : N∣i-w.length := by
    have same : i%N=w.length%N := by
      unfold i
      rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd whole,zero_add,Nat.mod_mod,Nat.mod_mod]
    exact (Nat.modEq_iff_dvd' (short.le.trans here)).mp same.symm
  have sync : N∣w.length := by
    have atMark := v.early hit (bound.trans_le space)
    have two := (p.limits (i-w.length)).2.mpr marker
    rw [List.getD_eq_default _ _ here,List.getD_eq_default _ _ (by omega),
      if_neg (by omega),if_neg (by omega),two] at atMark
    have right := (p.limits (i-v.launch.length)).2.mp (by omega)
    have big : N∣i := (Nat.dvd_sub_iff_left here whole).mp right
    exact (Nat.dvd_sub_iff_right (by omega : w.length≤ i) big).mp marker
  have spare : N≤v.launch.length-w.length :=
    Nat.le_of_dvd (by omega) (Nat.dvd_sub whole sync)
  have last : N∣v.launch.length-N-w.length :=
    Nat.dvd_sub (Nat.dvd_sub whole (dvd_refl _)) sync
  have two := (p.limits _).2.mpr last
  have endAt := v.early hit (by omega : v.launch.length-N<p.lag v.bits-1)
  rw [List.getD_eq_default _ _ (by omega),if_pos (by omega),if_neg (by omega),two,
    v.last_blank] at endAt
  omega

theorem force {w : List ℕ} (hit : p.Hit v.m v.Y w) :
    ∃ ks, w=v.launch++ks := by
  have high := v.extent_of_hit hit
  have start : w.take v.launch.length=v.launch := by
    apply List.ext_getElem
    · rw [List.length_take,min_eq_left high]
    · intro i _ low
      have before : i<p.lag v.bits-1 := by
        have := p.period_pos
        rw [launch_length] at low
        unfold lag
        omega
      have eq := v.early hit before
      rw [if_pos low,if_pos (low.trans_le high),
        List.getD_eq_getElem _ _ (low.trans_le high),List.getD_eq_getElem _ _ low] at eq
      rw [List.getElem_take]
      omega
  refine ⟨w.drop v.launch.length,?_⟩
  simpa only [start] using (List.take_append_drop v.launch.length w).symm

theorem reflect {w : List ℕ} (hit : p.Hit v.m v.Y w) : p.Extinct 0 v.bits := by
  obtain ⟨ks,rfl⟩ := v.force hit
  exact v.pending_iff.mp (((v.launch_iff ks).mp hit).reflect v.pending_room)

end Seed
end Beacon
end MatrixMortality.Echo
