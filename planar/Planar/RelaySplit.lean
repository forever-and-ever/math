import Planar.RelayVerse

/-!
# Cutting a payment at its first tick

The chosen cut point comes from the suffix of an actual word. Hence it
has a continuation to a final price. Prefix reachability will put it
in the finite reserve.
-/

namespace Planar.Relay.Fare
open Sieve Calendar Shuttle Shuttle.Scale MatrixMortality ReturnHinge

/-- Full payment from one exact boundary, with the predicted data v. -/
def Bill (m : Rig) (a : ℚ) (k : ℕ) (v : ℚ) :=
  ∃ l : List ReturnHinge.Stroke, l.length+1 = width m*k ∧
    (port m a).eval v = ReturnHinge.Stroke.charge m.dial l
      (ReturnHinge.input m.dial m.dial.device.delta)

variable {m : Rig} {g : Scale} {target n k : ℕ} {s : Cursor}
  {v a : ℚ} {d : ℤ} {later : Bool}

theorem Bill.last (bill : Bill m a 1 (m.Z*(d+forecast m.clock later)))
    (hd : d = 0 ∨ d = 1 ∨ d = -1) : a ∈ ends m := by
  obtain ⟨l,len,pay⟩ := bill
  rw [port_eval] at pay
  exact ⟨l,by simpa using len,d,hd,later,sub_eq_iff_eq_add.mp pay⟩

theorem Bill.split (bill : Bill m a (k+1) (m.Z*(d+v))) (pos : 0 < k) :
    ∃ (l : List ReturnHinge.Stroke) (b : ℚ), l.length = width m ∧
      a = fee m l d + m.Z*b ∧ Bill m b k v := by
  obtain ⟨w,len,pay⟩ := bill
  rw [Nat.mul_succ] at len
  have wide : 0 < width m := Nat.mul_pos (by decide) m.tick.length
  have rest := Nat.mul_pos wide pos
  let l := w.take (width m)
  let t := w.drop (width m)
  let z := ReturnHinge.input m.dial m.dial.device.delta
  let b := ReturnHinge.Stroke.charge m.dial t z + m.dial.gain*v
  have enough : l.length = width m := List.length_take_of_le (by omega)
  have done : (port m b).eval v = ReturnHinge.Stroke.charge m.dial t z := by
    rw [port_eval]
    exact add_sub_cancel_right ..
  have here := pull_eval done l
  have join : l++t = w := List.take_append_drop ..
  rw [join,spread,enough,show m.r^width m = m.Z from m.tick.period.symm,
    port_eval] at here
  rw [port_eval] at pay
  have same : a = fee m l d + m.Z*b := by
    rw [fee,sub_eq_iff_eq_add.mp pay,← here]
    ring
  exact ⟨l,b,enough,same,t,by rw [show t = w.drop (width m) from rfl,List.length_drop]; omega,done⟩

theorem Bill.continues (bill : Bill m a k v) (plan : Verse m g target s n k v) :
    ∃ z ∈ ends m, Lattice.Chain m.Z (fees m) a z := by
  induction plan generalizing a with
  | last ord => exact ⟨a,bill.last ord.digit,.nil a⟩
  | @wait s n k v tail ih =>
    have step : Bill m a (k+1) (m.Z*((↑(0:ℤ))+v)) := by simpa using bill
    obtain ⟨l,b,size,eq,paid⟩ := step.split tail.pos
    obtain ⟨z,final,path⟩ := ih paid
    exact ⟨z,final,eq.symm ▸ Lattice.Chain.step (d := fee m l 0) ⟨l,size,0,.inl rfl,rfl⟩ path⟩
  | @read s n d t k v hit _ tail ih =>
    obtain ⟨l,b,size,eq,paid⟩ := bill.split tail.pos
    obtain ⟨z,final,path⟩ := ih paid
    exact ⟨z,final,eq.symm ▸ Lattice.Chain.step (d := fee m l d) ⟨l,size,d,.inr hit.1,rfl⟩ path⟩

theorem reserve_reached (h : a ∈ reserve m) : Lattice.Chain m.Z (fees m) m.dial.base a := by
  rcases Set.mem_insert_iff.mp h with rfl|inside
  · exact .nil _
  · exact inside.1

end Planar.Relay.Fare
