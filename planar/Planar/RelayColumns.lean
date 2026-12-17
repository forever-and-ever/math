import Planar.RelayPace

/-!
# All three tracks fit the same layout

Six shifts of a full train have to fit after the first activation.
Consequently the latest late correction starts in column −8, not
column −2. This difference is essential when a pulse is anticipated.
-/

namespace Planar.Relay
open Sieve Calendar Shuttle Shuttle.Scale MatrixMortality ReturnHinge HeptagonalRelay

instance trackEq : DecidableEq Packet.Track := by
  intro a b
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (fun h => nomatch h)

instance trackAlphabet : Fintype Packet.Track :=
  Fintype.ofList [.signal,.before,.after] (by intro a; cases a <;> simp)

namespace Pace

/-- Only the early challenge copy is advanced by a beat. -/
def jump (s : Packet.Track) : ℤ := if s = .before then H else 0

/-- Long delay for negative columns and short delay for positive ones. -/
def shift (a : Packet) : ℤ := if Opening a then early else late

/-- Lead time of a correction train relative to its event. -/
def credit (a : Packet) (s : Packet.Track) (i : ℤ) := jump s + shift a - i*J

variable {g : Scale} {target : ℕ} {p : Plan g target}
  {a : Packet} {s : Packet.Track} {t z i x : ℤ}

theorem jump_bounds (s : Packet.Track) : 0 ≤ jump s ∧ jump s ≤ H := by
  have pos := high
  rw [jump]
  split <;> omega

theorem shift_bounds (a : Packet) : early ≤ shift a ∧ shift a ≤ late := by
  have gap := order
  rw [shift]
  split <;> omega

/-- Room for the packet terms after they have been corrected. -/
theorem storage (bit : i ∈ a.bits s) :
    (Opening a = true ∧ 34 ≤ i ∧ i ≤ 103) ∨ (Opening a = false ∧ -64 ≤ i ∧ i ≤ -16) := by
  have range := List.all_eq_true.mp (a.placement s).2.1 i bit
  simp only [Bool.and_eq_true,decide_eq_true_eq] at range
  cases a <;> simp [Opening,Packet.store,Packet.room] at range ⊢ <;> omega

theorem Window.store (w : Window a t z) (bit : i ∈ a.bits s) :
    1 ≤ t-jump s+i*J ∧ t-jump s+i*J+2 ≤ z := by
  have bounds := jump_bounds s
  have gap := order
  have size := margins
  obtain ⟨first,last,cutoff,long⟩ := w
  have earlyRoom : H+10 ≤ 2*J := by decide
  have nonneg : 0 ≤ t := by rcases first with ⟨_,eq⟩ | ⟨_,lo⟩ <;> omega
  rcases storage bit with ⟨up,lo,hi⟩|⟨down,lo,hi⟩
  · have beginAt := cutoff.mp up
    have left := scale lo
    have right := scale hi
    omega
  · have endAt := mt cutoff.mpr (Bool.eq_false_iff.mp down)
    have left := scale lo
    have right := scale hi
    omega

/-- Bounds on the starts, including the one-column launch exception. -/
theorem columns (part : (i,x) ∈ a.correction s) :
    (Opening a = true ∧ 0 ≤ i ∧ i ≤ 97 ∧
      (a = .start → (s = .signal ∧ 1 ≤ i) ∨ 2 ≤ i)) ∨
    (Opening a = false ∧ -64 ≤ i ∧ i ≤ -8) := by
  have range := List.all_eq_true.mp (a.placement s).2.2 (i,x) part
  simp only [Bool.and_eq_true,decide_eq_true_eq] at range
  cases a <;> cases s <;> simp [Packet.reach,Opening] at range ⊢ <;> omega

theorem Window.correction (w : Window a t z) (part : (i,x) ∈ a.correction s) :
    Active z (t-credit a s i) := by
  have bounds := jump_bounds s
  have gap := order
  have size := margins
  have room : 98*J+72*H+Plan.lead ≤ 180*H := by decide
  have lateRoom : headroom + Plan.lead ≤ 8*J+late := by decide
  obtain ⟨first,last,cutoff,long⟩ := w
  rw [Active,credit,shift]
  rcases columns part with ⟨up,lo,hi,launch⟩ | ⟨down,lo,hi⟩
  · rw [if_pos up]
    have beginAt := cutoff.mp up
    have left := scale lo
    have right := scale hi
    rcases first with ⟨rfl,eq⟩ | ⟨_,enough⟩
    · rcases launch rfl with ⟨rfl,low⟩ | low
      · have cost := scale low
        rw [jump,if_neg (by decide)]
        omega
      · have cost := scale low
        have spare : H+Pace.early ≤ 2*J := by decide
        omega
    · have spare : H+Pace.early ≤ clearance := by decide
      omega
  · rw [if_neg (Bool.eq_false_iff.mp down)]
    have endAt := mt cutoff.mpr (Bool.eq_false_iff.mp down)
    have left := scale lo
    have right := scale hi
    omega

theorem route (high : 180*beat ≤ target) (part : (i,x) ∈ a.correction s) :
    Plan.Routed g target (.event a) (credit a s i) where
  near := by
    have h := jump_bounds s
    have k := shift_bounds a
    have size := order
    refine nearby (by omega) ?_
    rcases columns part with ⟨_,lo,hi,_⟩|⟨_,lo,hi⟩ <;> omega
  room _ _ hit := (window high hit).correction part

end Pace

end Planar.Relay
