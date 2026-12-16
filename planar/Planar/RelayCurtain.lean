import Planar.RelayVacuum

/-!
# A uniform bound at every funded comparison

Looking only at the first protected region bounds the constant term
of the whole panel. No assumption about its exits is needed.
-/

namespace Planar.Relay
open MatrixMortality ReturnHinge Beam

variable {m : Rig} {x : Beam} {leave gate : Beam → Prop}

private theorem above (p : Shelter m.place m.radius 0 x.bias)
    {ds : List ℤ} (cap : ∀ d ∈ ds, Int.natAbs d ≤ m.radius) :
    Shelter m.place m.radius 0 (prepend m ds x).bias := by
  change Shelter m.place m.radius 0 (pack m.q ds x.bias)
  induction ds with
  | nil => exact p
  | cons d l ih =>
    exact (ih (fun e h => cap e (List.mem_cons_of_mem _ h))).digit m.fit
      (cap d List.mem_cons_self)

theorem Beam.SafeBack.bound (p : SafeBack m x) : Shelter m.place m.radius 0 x.bias := by
  have pay := p.opened (Meter.zero.relax (show (0:ℚ) ≤ 1000000 by norm_num))
  simpa only [eval,mul_zero,add_zero] using pay.lower m.fit (Nat.zero_le _)

theorem Beam.EdgeBack.bound (p : EdgeBack m x) : Shelter m.place m.radius 0 x.bias := by
  obtain ⟨a,b,c,d,_,_,ha,hb,hc,hd,_,bill,rfl⟩ := p
  exact above bill.constant.shelter (by simp [ha,hb,hc,hd])

theorem Panel.bound (p : Panel m leave gate true x) :
    Meter m.place (2*m.radius) x.bias := by
  have one := m.account.one
  suffices near : Shelter m.place m.radius 0 x.bias from
    ⟨near.integral,near.size m.fit⟩
  cases p with
  | ones back _ => exact above back.bound (by simp [one])
  | field cap back _ => exact above back.bound (by simp [one,cap])
  | @pair _ d b _ bits back _ =>
    have hd := (bits.small one d (by simp)).2
    have hb := (bits.small one b (by simp)).2
    exact above back.bound (by simp [one,hd,hb])
  | choose back _ _ => exact above back.bound (by simp [socket,one])
  | start cap back _ => exact above back.bound (by simp [filled,one,cap])
  | frame cap back _ => exact above back.bound (by simp [hollow,one,cap])
  | endAt cap back _ _ => exact above back.bound (by simp [hollow,one,cap])

end Planar.Relay
