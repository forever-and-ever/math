import Planar.RelayPredictions

/-!
# Cutting and joining complete reels

Equality of stamps suffices. The left reel supplies the ticks before
the seam; the right reel supplies the tick at the seam and the entire
remainder, including any anticipation.
-/

namespace Planar.Relay
open Sieve Calendar Shuttle Shuttle.Scale MatrixMortality ReturnHinge

namespace Reel

/-- Join two reels at the indicated tick indices. -/
def graft (p : Reel) (i : ℕ) (q : Reel) (j : ℕ) : Reel :=
  ⟨i+(q.last-j),fun k => if k < i then p.note k else q.note (k-i+j),q.later⟩

variable {g : Scale} {target i j k l : ℕ} {p q : Reel}

theorem left (p q : Reel) (j : ℕ) (h : k < i) :
    (p.graft i q j).note k = p.note k := if_pos h

theorem right (p q : Reel) (h : i ≤ k) (eq : k+j=l+i) :
    (p.graft i q j).note k = q.note l := by
  change (if k < i then _ else _) = _
  rw [if_neg (Nat.not_lt.mpr h),show k-i+j=l by omega]

theorem grafted (a : Booked g target p) (b : Booked g target q)
    (hi : i ≤ p.last) (hj : j ≤ q.last)
    (same : (q.note j).At g target (p.note i).seat (p.note i).age) :
    Booked g target (p.graft i q j) := by
  let r := p.graft i q j
  have last : r.last = i+(q.last-j) := rfl
  have seam : r.note i = q.note j := right p q le_rfl (Nat.add_comm _ _)
  refine ⟨?_,?_,?_⟩
  · rcases Nat.eq_zero_or_pos i with z | pos
    · change (r.note 0).At _ _ _ _
      rw [← z,seam]
      rw [z] at same ⊢
      exact ⟨same.1.trans a.start.1,same.2.trans a.start.2⟩
    · rw [left p q j pos]
      exact a.start
  · intro k hk
    change k < r.last at hk
    rcases lt_or_ge k i with before | after
    · rw [left p q j before]
      have step := a.next k (before.trans_le hi)
      rcases Nat.eq_or_lt_of_le before with atCut | near
      · rw [show k+1=i from atCut,seam]
        rw [show i=k+1 from atCut.symm] at same
        exact step.replace same
      · rw [left p q j near]
        exact step
    · let t := k-i+j
      have span : k+j=t+i := by unfold t; omega
      rw [right p q after span,
        right p q (Nat.le.step after) (show k+1+j=t+1+i by omega)]
      exact b.next t (by omega)
  · have eq := right p q (i := i) (j := j) (k := r.last) (l := q.last)
      (by omega) (by omega)
    change Order g target (r.note r.last).seat ((r.note r.last).age+1)
      (r.note r.last).digit q.later
    rw [show r.note r.last = q.note q.last from eq]
    exact b.last

end Reel

end Planar.Relay
