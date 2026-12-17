import Planar.RelayTimecard

/-!
# Reading the confirmed digit prefix back out of the records
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)
open MatrixMortality ReturnHinge

noncomputable section
open Classical

variable {g : Scale} {target : ℕ}

open Beam

namespace Plan

variable {p q : Reel} {j : ℕ} {old : Booked g target p} {fresh : Booked g target q}

theorem digit_at {a : Packet} (le : j ≤ p.last) :
    (instant j,a) ∈ (line p old).cues ↔
    (p.note j).digit ≠ 0 ∧ a = predict (instant j) (p.note j).digit := by
  rw [inside (by unfold instant; omega)]
  refine ⟨?_,fun h => ⟨j,rfl,h⟩⟩
  rintro ⟨k,eq,nz,kind⟩
  have : j = k := by unfold instant at eq; omega
  subst k
  exact ⟨nz,kind⟩

theorem same_digit (left : j ≤ p.last) (right : j ≤ q.last)
    (same : ∀ a, (instant j,a) ∈ (line p old).cues ↔
      (instant j,a) ∈ (line q fresh).cues) :
    (p.note j).digit = (q.note j).digit := by
  simp only [digit_at left,digit_at right] at same
  by_cases dark : (p.note j).digit = 0
  · by_contra bad
    have nz : (q.note j).digit ≠ 0 := by omega
    exact ((same _).mpr ⟨nz,rfl⟩).1 dark
  have hit := (same _).mp ⟨dark,rfl⟩
  have l := old.trit left
  have r := fresh.trit right
  have eq := hit.2
  unfold predict at eq
  split_ifs at eq <;> first | contradiction | omega

end Plan

namespace Grid.Retains

variable {p q : Reel} {v : Booked g target p} {w : Booked g target q}
  {k i n : ℕ} {s : Cursor} (keep : Retains (.line p v) (.line q w) k)
include keep

theorem credit (pos : 0 < k) (le : 2*i ≤ k) (left : i ≤ p.last) (right : i ≤ q.last)
    (m : Rig) : p.tally m i = q.tally m i := by
  refine Finset.sum_congr rfl fun j mem => ?_
  have lt := Finset.mem_range.mp mem
  have eq := Plan.same_digit (by omega : j ≤ p.last) (by omega : j ≤ q.last)
    (keep.cues pos.ne' (show instant j ≤ k+Plan.horizon by unfold instant; omega))
  rw [eq]

theorem cursor (pos : 0 < k) (le : 2*i ≤ k) (left : i ≤ p.last) (right : i ≤ q.last)
    (seat : (p.note i).At g target s n) : (q.note i).At g target s n := by
  have eq := (Plan.label_eq.mp (keep.label pos.ne' (show 2*i ≤ k+Plan.horizon by omega))).2.2.2.1
  have meet := (Plan.dial_eq (by omega : 2*i/2 ≤ p.last) (by omega : 2*i/2 ≤ q.last)).mp eq
  rw [show 2*i/2 = i by omega] at meet
  exact ⟨meet.1.symm.trans seat.1,meet.2.symm.trans seat.2⟩

end Grid.Retains

end

end Planar.Relay
