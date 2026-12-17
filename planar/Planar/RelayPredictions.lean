import Planar.RelayFiring

/-!
# Charging the arithmetic forecast

Each event contributes its full unsplit signal, independently of
the correction and control trains. Thus a settled ledger per plan
supplies the payment hypothesis for arbitrary legal phrases.
-/

namespace Planar.Relay
open Sieve Calendar Shuttle Shuttle.Scale MatrixMortality ReturnHinge HeptagonalRelay

namespace Plan

variable {g : Scale} {target k : ℕ} {r : Reel} {m : Rig}

/-- The event's convoy in digit coordinates. -/
def send (m : Rig) (x : Cue) : Convoy :=
  .event (m.plate.frame*x.1 : ℕ) x.2

/-- The data to pay for the entire plan. -/
def prediction (m : Rig) : Plan g target → ℚ
  | .line r _ => r.signal m.clock
  | .launch => 1 + m.dial.edge + m.Z^(200*beat + seed g)
  | .finish => -m.Z^target - m.r^(2*m.plate.frame*target+m.plate.frame)*(1-m.dial.edge)

theorem even (m : Rig) (k : ℕ) (a : Packet) :
    Convoy.signal m (send m (2*k,a)) = m.Z^k*Packet.pulse m.dial.edge a := by
  change m.r^((m.plate.frame*(2*k) : ℕ):ℤ)*_ = _
  rw [zpow_natCast,show m.plate.frame*(2*k) = 2*m.plate.frame*k by ring,m.period]

private theorem tick (valid : Booked g target r) (hi : k ≤ r.last) :
    (((r.cue k).map (send m)).map (Convoy.signal m)).sum =
      m.Z^(k+1)*(r.note k).digit := by
  rw [Reel.cue]
  rcases valid.trit hi with z|plus|minus
  · simp [z]
  · simp only [plus,one_ne_zero,if_false,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,add_zero,instant,even]
    unfold predict
    split <;> simp [Packet.pulse]
  · simp only [minus,neg_ne_zero.mpr one_ne_zero,if_false,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,add_zero,instant,even]
    unfold predict
    split <;> simp [Packet.pulse]

private theorem regular_sum (valid : Booked g target r) (hi : k ≤ r.last+1) :
    ((((List.range k).flatMap r.cue).map (send m)).map (Convoy.signal m)).sum =
      ∑ i ∈ Finset.range k, m.Z^(i+1)*(r.note i).digit := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.map_append,List.map_append,List.sum_append,Finset.sum_range_succ,
      ih (Nat.le_of_succ_le hi),tick valid (Nat.le_of_succ_le_succ hi)]

private theorem single (m : Rig) {t k : ℕ} (time : t = 2*k) :
    Convoy.signal m (send m (t,.latePlus)) = m.Z^k := by
  rw [time,even,Packet.pulse,mul_one]

private theorem extension (m : Rig) (i : ℕ) :
    Convoy.signal m (send m (instant i + spanBeat,.latePlus)) =
      m.Z^(i+1) * m.Z^beat := by
  rw [← pow_add]
  exact single m (by unfold instant spanBeat; ring)

private theorem opener (g : Scale) (m : Rig) :
    Convoy.signal m (send m (200*spanBeat + 2*seed g,.latePlus)) =
      m.Z^(200*beat + seed g) :=
  single m (by unfold spanBeat; ring)

private theorem pairSum {a b : Cue} {x y : ℚ}
    (ea : Convoy.signal m (send m a) = x) (eb : Convoy.signal m (send m b) = y) :
    (([a,b].map (send m)).map (Convoy.signal m)).sum = x+y := by
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,ea,eb,add_zero]

private theorem bonus {a : Cue} {x y : ℚ}
    (hit : Convoy.signal m (send m a) = x*y) (later : Bool) :
    (((if later then [a] else []).map (send m)).map (Convoy.signal m)).sum =
    x*(if later then y else 0) := by
  cases later <;> simp [hit]

private theorem lines (ok : Booked g target r) :
    (((line r ok : Plan g target).cues.map (send m)).map (Convoy.signal m)).sum =
      (line r ok : Plan g target).prediction m := by
  rw [cues,List.map_append,List.map_append,List.sum_append,
    regular_sum ok le_rfl,prediction,Reel.signal]
  refine congrArg ((∑ i ∈ Finset.range (r.last+1), m.Z^(i+1)*(r.note i).digit) + ·) ?_
  exact bonus (x := m.Z^(r.last+1)) (y := m.Z^beat) (extension m r.last) r.later

private theorem entrySum :
    (((launch : Plan g target).cues.map (send m)).map (Convoy.signal m)).sum =
      (launch : Plan g target).prediction m := by
  rw [cues,prediction]
  have first : Convoy.signal m (send m (0,.start)) = 1+m.dial.edge := by
    simpa [Packet.pulse] using even m 0 .start
  exact pairSum first (opener g m)

private theorem exitSum :
    (((finish : Plan g target).cues.map (send m)).map (Convoy.signal m)).sum =
      (finish : Plan g target).prediction m := by
  rw [cues,prediction]
  have final : Convoy.signal m (send m (2*target+1,.finish)) =
      m.r^(2*m.plate.frame*target+m.plate.frame)*(-(1-m.dial.edge)) := by
    change m.r^((m.plate.frame*(2*target+1):ℕ):ℤ)*(-(1-m.dial.edge)) = _
    rw [zpow_natCast,show m.plate.frame*(2*target+1) = 2*m.plate.frame*target+
      m.plate.frame by ring]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,even,final,
    Packet.pulse,mul_one,mul_neg,sub_eq_add_neg]

theorem sum (p : Plan g target) (m : Rig) :
    ((p.cues.map (send m)).map (Convoy.signal m)).sum = p.prediction m := by
  cases p with
  | line r ok => exact lines ok
  | launch => exact entrySum
  | finish => exact exitSum

/-- The ordinary word for each admissible forecast. -/
def Paid (m : Rig) (g : Scale) (target : ℕ) :=
  ∀ p : Plan g target, Balance m.dial (m.plate.frame*p.extent) (p.prediction m)

theorem casting (paid : Paid m g target) (pos : 0 < target) : Casting m g target where
  launch := by
    have ok := paid .launch
    rw [extent,prediction,spanBeat,show m.plate.frame*(200*(2*beat)) =
      2*m.plate.frame*(200*beat) by ring] at ok
    exact ⟨_,ok⟩
  plans := by
    intro k v h
    obtain ⟨r,p,len,eq⟩ := Reel.arrange pos h
    have ok := paid (.line r p)
    rw [extent,instant,len,prediction,eq,show m.plate.frame*(2*k) =
      2*m.plate.frame*k by ring] at ok
    exact ok
  finish := by
    have ok := paid .finish
    rw [extent,prediction,show m.plate.frame*(2*target+1) =
      2*m.plate.frame*target+m.plate.frame by ring] at ok
    exact ok

end Plan

end Planar.Relay
