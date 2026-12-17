import Planar.RelayCadence

/-!
# One entry per tick

The label records the cursor and the elapsed time before the next
tick, and the signed digit at that tick. Only the finite stamp of
the elapsed time matters. The last tick can also order a pulse
one beat beyond the segment.
-/

namespace Planar.Relay
open Sieve Calendar Shuttle Shuttle.Scale MatrixMortality ReturnHinge

/-- One step of the gap counter. -/
structure Note where
  /-- Cursor governing the pending tick. -/
  seat : Cursor
  /-- Representative of elapsed time before this tick. -/
  age : ℕ
  /-- Pulse polarity or zero. -/
  digit : ℤ

/-- Coincidence of the relevant clock data, not necessarily of the times. -/
def Note.At (a : Note) (g : Scale) (target : ℕ) (s : Cursor) (n : ℕ) :=
  a.seat = s ∧ stamp g target a.age = stamp g target n

/-- A continued tick, possibly followed by a change of clock representative. -/
def Note.Links (a : Note) (g : Scale) (target : ℕ) (b : Note) :=
  ∃ t j, March g a.seat a.age a.digit t j ∧ b.At g target t j

/-- A nonempty strand of ticks. The last index starts at zero. -/
structure Reel where
  /-- Index of the tick at the gate. -/
  last : ℕ
  /-- Labels from zero through the last index. -/
  note : ℕ → Note
  /-- Whether to forecast a positive pulse beyond the gate. -/
  later : Bool

/-- The rule book through the last tick. Nothing is required of labels
past the end. -/
structure Booked (g : Scale) (target : ℕ) (r : Reel) : Prop where
  start : (r.note 0).At g target (.band .reflection) 0
  next : ∀ i, i < r.last → (r.note i).Links g target (r.note (i+1))
  last : let a := r.note r.last
    Order g target a.seat (a.age+1) a.digit r.later

variable {g : Scale} {target i j k n : ℕ} {a b : Note} {r : Reel}
  {s t : Cursor} {d : ℤ} {later : Bool}

/-- The data in the arithmetic chart, before any decision at the first tick. -/
def Reel.signal (r : Reel) (c : Clock) :=
  (∑ i ∈ Finset.range (r.last+1), c.Z^(i+1)*(r.note i).digit) +
    c.Z^(r.last+1)*forecast c r.later

theorem Note.At.refl (g : Scale) (target : ℕ) (a : Note) :
    a.At g target a.seat a.age := ⟨rfl,rfl⟩

theorem Note.At.march (h : a.At g target s n) (m : March g a.seat a.age d t j) :
    ∃ k, March g s n d t k ∧ stamp g target j = stamp g target k := by
  rcases m with ⟨rfl,rfl,rfl⟩ | ⟨ne,turn,hit,rfl⟩
  · exact ⟨n+1,.inl ⟨rfl,h.1,rfl⟩,stamp.next h.2⟩
  · have step := (stamp.strike (stamp.next h.2)).mp hit
    rw [h.1] at step
    exact ⟨0,.inr ⟨ne,turn,step,rfl⟩,rfl⟩

theorem Note.Links.move (step : a.Links g target b) (h : a.At g target s n) :
    ∃ t j, March g s n a.digit t j ∧ b.At g target t j := by
  obtain ⟨t,j,m,v⟩ := step
  obtain ⟨k,next,eq⟩ := h.march m
  exact ⟨t,k,next,v.1,v.2.trans eq⟩

theorem Note.Links.replace (step : a.Links g target b) {c : Note}
    (rep : c.At g target b.seat b.age) : a.Links g target c := by
  obtain ⟨t,j,m,v⟩ := step
  exact ⟨t,j,m,rep.1.trans v.1,rep.2.trans v.2⟩

theorem Note.Links.quiet (step : a.Links g target b) (h : a.At g target s n)
    (zero : a.digit = 0) : b.At g target s (n+1) := by
  obtain ⟨_,_,⟨_,rfl,rfl⟩ | ⟨ne,_⟩,next⟩ := step.move h
  · exact next
  · exact (ne zero).elim

theorem Note.Links.loud (step : a.Links g target b) (h : a.At g target s n)
    (nz : a.digit ≠ 0) :
    ∃ t, t ≠ .band .reflection ∧ Strike g s (n+1) a.digit t ∧ b.At g target t 0 := by
  obtain ⟨_,_,go,next⟩ := step.move h
  obtain ⟨_,turn,hit,rfl⟩ := go.resolve_left fun z => nz z.1
  exact ⟨_,turn,hit,next⟩

namespace Booked

variable (p : Booked g target r)
include p

theorem seated (hi : i ≤ r.last) : Within (r.note i).seat := by
  induction i with
  | zero => rw [p.start.1]; trivial
  | succ i ih =>
    obtain ⟨t,_,go,next⟩ := p.next i hi
    rw [next.1]
    rcases go with ⟨_,rfl,_⟩ | ⟨_,_,hit,_⟩
    · exact ih (Nat.le_of_succ_le hi)
    · exact hit.seated

theorem close (h : (r.note r.last).At g target s n) :
    Order g target s (n+1) (r.note r.last).digit r.later := by
  have terminal := stamp.order (stamp.next h.2) p.last
  rwa [h.1] at terminal

theorem trit (hi : i ≤ r.last) :
    (r.note i).digit = 0 ∨ (r.note i).digit = 1 ∨ (r.note i).digit = -1 := by
  rcases hi.eq_or_lt with rfl | lt
  · exact p.last.sign.1
  · obtain ⟨_,_,⟨z,_⟩ | ⟨_,_,hit,_⟩,_⟩ := p.next i lt
    · exact .inl z
    · exact .inr hit.1

/-- Charge the remaining inspection time to the tick budget, or identify
a silent short plan. -/
theorem budget (hi : i ≤ r.last) (atTime : (r.note i).At g target s n) :
    reserveTime s * beat ≤ n + (r.last+1-i) ∨
    (s = .band .reflection ∧ n + (r.last+1-i) = beat ∧ r.later = false ∧
      ∀ j, i ≤ j → j ≤ r.last → (r.note j).digit = 0) := by
  induction hi using Nat.decreasingInduction generalizing s n with
  | self =>
    have terminal := (p.close atTime).allowance
    rw [show r.last+1-r.last = 1 by omega]
    rcases terminal with long | ⟨same,len,z,b⟩
    · exact .inl long
    · refine .inr ⟨same,len,b,?_⟩
      intro j lo top
      rwa [le_antisymm top lo]
  | of_succ i hi ih =>
    have step := p.next i hi
    by_cases z : (r.note i).digit = 0
    · rcases ih (step.quiet atTime z) with long | ⟨same,len,b,rest⟩
      · exact .inl (by omega)
      · refine .inr ⟨same,by omega,b,?_⟩
        intro j lo top
        rcases lo.eq_or_lt with rfl | lt
        · exact z
        · exact rest j lt top
    · obtain ⟨t,ne,hit,next⟩ := step.loud atTime z
      have charge := hit.allowance
      have cost := (ih next).resolve_right fun bad => ne bad.1
      exact .inl (by omega)

theorem length :
    180*beat ≤ r.last+1 ∨
    (r.last+1 = beat ∧ r.later = false ∧ ∀ i ≤ r.last, (r.note i).digit = 0) := by
  simpa [reserveTime] using p.budget (Nat.zero_le _) p.start

end Booked

end Planar.Relay
