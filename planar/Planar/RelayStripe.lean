import Planar.RelaySeam

/-!
# Frame positions on the two sides of a join

A tick with index k issues its packet two frames after frame 2k.
At a seam in either of these two frames its packet belongs to the
right reel.
-/

namespace Planar.Relay
open Sieve Calendar Shuttle Shuttle.Scale MatrixMortality ReturnHinge HeptagonalRelay

namespace Plan

variable {g : Scale} {target x y i j t u : ℕ} {a : Packet} {p q r : Reel}

theorem inside {ok : Booked g target p} (h : t ≤ instant p.last) :
    (t,a) ∈ (line p ok).cues ↔ ∃ k, t = instant k ∧ (p.note k).digit ≠ 0 ∧
      a = predict t (p.note k).digit := by
  constructor
  · intro mem
    rcases regular.mp mem with ⟨k,_,nz,eq,act⟩ | ⟨_,late,_⟩
    · exact ⟨k,eq,nz,act⟩
    · have pos : 0 < spanBeat := by decide
      omega
  · rintro ⟨k,time,nz,cmd⟩
    have le : k ≤ p.last := by unfold instant at h time; omega
    exact regular.mpr (.inl ⟨k,le,nz,time,cmd⟩)

theorem before {old : Booked g target p} {fresh : Booked g target r}
    (left : x/2 ≤ p.last) (right : x/2 ≤ r.last)
    (same : ∀ k < x/2, r.note k = p.note k) (h : t ≤ x) :
    (t,a) ∈ (line r fresh).cues ↔ (t,a) ∈ (line p old).cues := by
  rw [inside (by unfold instant; omega),inside (by unfold instant; omega)]
  refine exists_congr fun k => and_congr_right fun tick => ?_
  rw [same k (by unfold instant at tick; omega)]

theorem beyond {old : Booked g target q} {fresh : Booked g target r}
    (length : r.last+y/2=q.last+x/2) (parity : x%2=y%2) (future : r.later = q.later)
    (same : ∀ k l, x/2 ≤ k → k+y/2=l+x/2 → r.note k = q.note l)
    (cross : t+y=u+x) (h : x < t) (early : t < 72*spanBeat ↔ u < 72*spanBeat) :
    (t,a) ∈ (line r fresh).cues ↔ (u,a) ∈ (line q old).cues := by
  have design (d : ℤ) : predict t d = predict u d := by
    simp only [predict,early]
  rw [regular,regular,future]
  refine or_congr ?_ (and_congr_right fun _ => and_congr_left fun _ => ?_)
  · constructor
    · rintro ⟨k,hi,nz,time,eq⟩
      unfold instant at time
      let l := k+y/2-x/2
      have join : k+y/2=l+x/2 := by unfold l; omega
      rw [same k l (by omega) join] at nz eq
      rw [design] at eq
      exact ⟨l,by omega,nz,by unfold instant; omega,eq⟩
    · rintro ⟨l,hi,nz,time,eq⟩
      unfold instant at time
      let k := l+x/2-y/2
      have join : k+y/2=l+x/2 := by unfold k; omega
      rw [← same k l (by omega) join] at nz eq
      rw [← design] at eq
      exact ⟨k,by omega,nz,by unfold instant; omega,eq⟩
  · unfold instant
    omega

end Plan

end Planar.Relay
