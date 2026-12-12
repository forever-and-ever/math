import Planar.Packet

/-!
# The control tests

Only the eighteenth beat needs to inspect the data. Two short prefixes
on the first two beats rule out the exceptional phase arrows.
-/

namespace Planar.Drum
open Mortality Sieve

/-- Low digits after the arithmetic prefix. -/
def First (u : Nat) :=
  u%25=5 ∨ u%25=6 ∨ u%25=10 ∨ u%25=11 ∨ u%25=15 ∨ u%25=16

/-- Appending a one to a zero or a one. -/
def Second (u : Nat) := u%25=1 ∨ u%25=6

/-- A permissible position before applying the residue test z. -/
structure Site (e u z : Nat) : Prop where
  phase : e ∈ phases
  entry : e=0 → Gain (u%125)
  first : e=beat 1 → First u
  second : e=beat 2 → Second u
  gate : e=beat 18 → Gate u z
  plain : e≠beat 18 → z=0

/-- The logical machine sees the residue test directly. -/
def Live (e u y : Nat) := ∃ z, Site e u z ∧ Check y z

variable {e u v w z j i y c s : Nat}

theorem Site.unique (h : Site e u z) (g : Site e u j) : z=j := by
  by_cases last : e=beat 18
  · exact (h.gate last).unique (g.gate last)
  · exact (h.plain last).trans (g.plain last).symm

theorem Site.transfer (h : Site e u z) (same : v ≡ u [MOD width]) : Site e v z := by
  have short : v%25=u%25 := same.of_dvd (by decide)
  refine ⟨h.phase,fun zero => ?_,fun one => ?_,fun two => ?_,fun last => ?_,h.plain⟩
  · rw [show v%125=u%125 from same.of_dvd (by decide)]
    exact h.entry zero
  · unfold First; rw [short]; exact h.first one
  · unfold Second; rw [short]; exact h.second two
  · obtain ⟨s,t,a,b,x,lo,hi,r,k,p⟩ := h.gate last
    exact ⟨s,t,a,b,x,lo,hi,r,k,(same.of_dvd (by decide : 5^32 ∣ width)).trans p⟩

theorem Live.transfer (h : Live e u y) (same : v ≡ u [MOD width]) : Live e v y := by
  obtain ⟨z,law,test⟩ := h
  exact ⟨z,law.transfer same,test⟩

theorem escape (h : First u) (k : Second w) (step : 6*u ≡ w [MOD width]) : False := by
  have bad : 6*u%25=w%25 := step.of_dvd (by decide)
  unfold First at h
  unfold Second at k
  omega

theorem phase_marks (lo : 1 ≤ i) (hi : i≤18) :
    beat i ≠ 0 ∧ (beat i=beat 1 → i=1) ∧ (beat i=beat 2 → i=2) ∧
    (beat i=beat 18 → i=18) := by
  have test : ∀ k : Fin 19, 1 ≤ k.val →
      beat k.val ≠ 0 ∧ (beat k.val=beat 1 → k.val=1) ∧
      (beat k.val=beat 2 → k.val=2) ∧ (beat k.val=beat 18 → k.val=18) := by decide
  exact test ⟨i,by omega⟩ lo

theorem between (lo : 1 ≤ i) (hi : i≤18) (bit : j≤1) (u y : Nat) :
    Live ((2+j)*beat i) u y := by
  have test : ∀ k : Fin 19, 1 ≤ k.val → ∀ b : Fin 2,
      let e := (2+b.val)*beat k.val
      e ≠ 0 ∧ e≠beat 1 ∧ e≠beat 2 ∧ e≠beat 18 := by decide
  obtain ⟨p,q,r,t⟩ := test ⟨i,by omega⟩ lo ⟨j,by omega⟩
  refine ⟨0,⟨?_,fun h => (p h).elim,fun h => (q h).elim,fun h => (r h).elim,
    fun h => (t h).elim,fun _ => rfl⟩,.inl rfl⟩
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
  · exact (beat_mem hi).2.1
  · exact (beat_mem hi).2.2

theorem entry (lead : Gain (u%125)) (y : Nat) : Live 0 u y :=
  ⟨0,⟨(beat_mem (i := 0) (by decide)).1,fun _ => lead,
    fun eq => ((by decide : 0≠beat 1) eq).elim,fun eq => ((by decide : 0≠beat 2) eq).elim,
    fun eq => ((by decide : 0≠beat 18) eq).elim,fun _ => rfl⟩,.inl rfl⟩

theorem ready (s y : Nat) (eq : u ≡ card s [MOD 5^14]) : Live 0 u y :=
  entry (.inl (Eq.trans (eq.of_dvd (by decide : 125 ∣ 5^14)) (card_low s))) y

end Planar.Drum
