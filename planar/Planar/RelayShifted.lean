import Planar.RelayTrial

/-!
# All shifted private checks leave bits

The only possible nonzero shift of a forecast is seven columns
away. At that shift the actual pin input is zero. The two spare
columns in the capacity test have opposite offsets.
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)

noncomputable section
open Classical

namespace Trial

variable {g : Scale} {target : ℕ} {p : Plan g target} {i t : ℤ}

private theorem spare (p : Plan g target) (high : 180*beat ≤ target)
    (r : Trigger) (nonzero : i ≠ 0) (t : ℤ) :
    p.grid.impulse r i t =
    -lamp (i = r.spare ∧ Trigger.On p r (t-i*Pace.J)) := by
  rw [p.impulse high,lamp.dark nonzero,zero_sub,neg_mul,lamp.select]

private theorem clashes (p : Plan g target) (high : 180*beat ≤ target) (i t : ℤ) :
    Bit (lamp (i ≠ 0)+p.grid.clash i t) := by
  by_cases z : i = 0
  · subst i
    rw [lamp.dark (not_not.mpr rfl),zero_add]
    exact p.unclashed high t
  · rw [lamp.lit z,Grid.clash,spare p high _ z,spare p high _ z]
    have safe : Bit (lamp (i = Trigger.wake.spare ∧ Trigger.On p .wake (t-i*Pace.J))+
        lamp (i = Trigger.close.spare ∧ Trigger.On p .close (t-i*Pace.J))) := by
      rw [lamp.exclusive]
      rintro ⟨a,_⟩ ⟨b,_⟩
      exact (show Trigger.wake.spare ≠ Trigger.close.spare by decide) (a.symm.trans b)
    unfold Bit at safe ⊢
    omega

private theorem no_pin (v : Post) (i : ℤ) (spill : i = (Trigger.report v).spare) :
    i+(v:ℤ) ∉ pinset := by
  intro h
  rcases (Trigger.report v).spare_range with pos|neg
  · exact Post.distinct v.mem h (by omega)
  · exact Post.distinct h v.mem (by omega)

private theorem pin_ok (p : Plan g target) (high : 180*beat ≤ target)
    (v : Post) (i t : ℤ) (b : Bool) :
    Bit (lamp (i = 0 ∧ b = true)+p.grid.verify v i t) := by
  by_cases z : i = 0
  · subst i
    rw [p.verify high,add_zero]
    exact lamp.bit _
  · rw [lamp.dark (fun h => z h.1),zero_add,Grid.verify,spare p high _ z]
    by_cases spill : i = (Trigger.report v).spare
    · rw [p.switched.off none _ t (no_pin v i spill),zero_sub,neg_neg]
      exact lamp.bit _
    · rw [lamp.dark (fun h => spill h.1),neg_zero,sub_zero]
      exact p.switched.bit ..

private theorem links (p : Plan g target) (w : Wire g target) (i t : ℤ) (b : Bool) :
    Bit (lamp (i = 6 ∨ (i ≠ -1 ∧ b = true)) + p.grid.chain w i t) := by
  by_cases l : i = -1
  · subst i
    simpa [lamp] using p.chain_left w t
  by_cases r : i = 6
  · subst i
    rw [lamp.lit (.inl rfl)]
    exact p.chain_right w t
  by_cases ok : 0 ≤ i ∧ i < 6
  · rw [p.chain w t ok.1 ok.2,add_zero]
    exact lamp.bit _
  · have one : ¬(0 ≤ i ∧ i ≤ 6) := by omega
    have two : ¬(0 ≤ i+1 ∧ i+1 ≤ 6) := by omega
    rw [Grid.chain,p.switched.off (some (w,false)) _ _ two,
      p.switched.off (some (w,true)) _ _ one,sub_zero,add_zero]
    exact lamp.bit _

theorem bits (p : Plan g target) (high : 180*beat ≤ target) (f : Field g target)
    (i t : ℤ) : Bit (value p.grid f i t) := by
  obtain ⟨⟨u,b⟩,_⟩ := f
  change Bit (bed i b u + read _ _ _ u)
  cases u with
  | count => rw [bed,read,zero_add]; exact p.total i t
  | clash => exact clashes p high i t
  | copy s => rw [read,p.link,add_zero]; exact backing ..
  | net v => rw [read,p.net,add_zero]; exact backing ..
  | chain w => exact links p w i t b
  | pin v => exact pin_ok p high v i t b

theorem pass (p : Plan g target) (high : 180*beat ≤ target) (t : ℤ) :
    Pass p.grid t := fun f i _ _ => bits p high f i t

end Trial
end

end Planar.Relay
