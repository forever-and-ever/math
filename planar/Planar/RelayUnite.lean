import Planar.RelayLabel

/-!
# The coloured path is closed under joins

The absolute time at a cut may differ between two witnesses.
Only its parity and its initial clipped value matter. The gates
move with the suffix.
-/

namespace Planar.Relay
open Sieve Calendar Shuttle Shuttle.Scale MatrixMortality ReturnHinge HeptagonalRelay

namespace Plan

/-- Keep the history of a up to x and the future of b from y.
The colour at the join belongs to both histories. -/
structure Joined {g : Scale} {target : ℕ} (a : Plan g target) (x : ℕ)
    (b : Plan g target) (y : ℕ) (c : Plan g target) : Prop where
  length : c.extent+y = b.extent+x
  earlier : ∀ t ≤ x, c.label t = a.label t
  later : ∀ t u, x ≤ t → t+y = u+x → c.label t = b.label u

variable {g : Scale} {target x y t u : ℕ} {p q r : Reel}
  {old : Booked g target p} {other : Booked g target q} {fresh : Booked g target r}

theorem Joined.self (a : Plan g target) (x : ℕ) : Joined a x a x a :=
  ⟨rfl,fun _ _ => rfl,fun _ _ _ eq => congrArg a.label (Nat.add_right_cancel eq)⟩

private theorem past (hx : x/2 ≤ p.last) (hr : x/2 ≤ r.last)
    (same : r.later = p.later) (seam : (r.note (x/2)).At g target (p.note (x/2)).seat
      (p.note (x/2)).age)
    (left : ∀ k < x/2, r.note k = p.note k) (le : t ≤ x) :
    (line r fresh).label t = (line p old).label t := by
  refine label_eq.mpr ⟨congrArg Style.line same,rfl,rfl,?_,
    fun _ => before hx hr left le,?_⟩
  · rw [dial_eq (by omega) (by omega)]
    rcases eq_or_lt_of_le (show t/2 ≤ x/2 by omega) with atCut|lt
    · rw [atCut]
      exact seam
    · rw [left _ lt]
      exact Note.At.refl ..
  · rw [extent,extent]
    unfold instant
    omega

private theorem future (parity : x%2=y%2) (clipped : date target x = date target y)
    (length : r.last+y/2=q.last+x/2) (endAt : r.later = q.later)
    (right : ∀ k l, x/2 ≤ k → k+y/2=l+x/2 → r.note k = q.note l)
    (lt : x < t) (eq : t+y = u+x) :
    (line r fresh).label t = (line q other).label u := by
  obtain ⟨time,early⟩ := late clipped lt.le eq
  refine label_eq.mpr ⟨congrArg Style.line endAt,time,by omega,?_,
    fun _ => beyond length parity endAt right eq lt early,?_⟩
  · by_cases h : t/2 ≤ r.last
    · rw [dial_eq h (by omega),right (t/2) (u/2) (by omega) (by omega)]
      exact Note.At.refl ..
    · rw [dial,dial,dif_neg h,dif_neg (show ¬ u/2 ≤ q.last by omega)]
  · rw [extent,extent]
    unfold instant
    omega

private theorem connect (a : Booked g target p) (b : Booked g target q)
    (hx : x < instant p.last) (hy : y < instant q.last)
    (matchAt : (line p a).label x = (line q b).label y) :
    ∃ c, Joined (line p a) x (line q b) y c := by
  obtain ⟨kind,clipped,parity,gauge,_⟩ := label_eq.mp matchAt
  have finish : p.later = q.later := Style.line.inj kind
  have hi : x/2 ≤ p.last := by unfold instant at hx; omega
  have hj : y/2 ≤ q.last := by unfold instant at hy; omega
  have same := (dial_eq hj hi).mp gauge.symm
  let r := p.graft (x/2) q (y/2)
  have valid : Booked g target r := Reel.grafted a b hi hj same
  have length : r.last = x/2 + (q.last-y/2) := rfl
  have left (t : ℕ) (h : t ≤ x) : (line r valid).label t = (line p a).label t := by
    have seam := Reel.right p q (i := x/2) (k := x/2) (j := y/2) (l := y/2)
      le_rfl (Nat.add_comm ..)
    exact past hi (by omega) (show r.later = p.later from finish.symm)
      (by rw [show r.note (x/2) = _ from seam]; exact same) (fun _ => Reel.left p q (y/2)) h
  refine ⟨.line r valid,?_,left,?_⟩
  · rw [extent,extent]
    unfold instant
    omega
  · intro t u lo eq
    rcases lo.eq_or_lt with atCut|lt
    · rw [← atCut,show u=y by omega,left x le_rfl,matchAt]
    · exact future parity clipped (by omega) rfl (fun _ _ => Reel.right p q) lt eq

/-- Complete plans can be joined at any two identically coloured
positions strictly before the gate. -/
theorem unite {a b : Plan g target} (hx : x < a.extent) (hy : y < b.extent)
    (matchAt : a.label x = b.label y) : ∃ c, Joined a x b y c := by
  obtain ⟨kind,clipped,_⟩ := label_eq.mp matchAt
  cases a <;> cases b <;> simp only [style,reduceCtorEq] at kind
  case line.line => exact connect _ _ hx hy matchAt
  case launch.launch =>
    have eq : y = x := by
      rw [extent] at hx
      rw [date_eq] at clipped
      unfold cap at clipped
      omega
    subst y
    exact ⟨_,Joined.self ..⟩
  case finish.finish =>
    have eq : y = x := by
      rw [extent] at hx
      rw [date_eq] at clipped
      unfold cap at clipped
      omega
    subst y
    exact ⟨_,Joined.self ..⟩

end Plan

end Planar.Relay
