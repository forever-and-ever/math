import Planar.Packet

/-!
# Tests at the two ends of an instruction

At phase zero the low digit counts the initial sixes. At beat seventeen
the whole record must describe an instruction and its proposed test.
All other positions have only a phase condition.
-/

namespace Planar.Drum
open Mortality Sieve

/-- The three values of the label suffix after zero, one or two sixes. -/
def Entry (u : Nat) := 6*u%25=6 ∨ 6*u%25=11 ∨ 6*u%25=16

/-- A permissible position before applying its residue test. -/
structure Site (e u z : Nat) : Prop where
  phase : e ∈ phases
  entry : e=0 → Entry u
  gate : e=beat 17 → Gate u z
  plain : e≠beat 17 → z=0

/-- The logical machine sees the residue test directly. -/
def Live (e u y : Nat) := ∃ z, Site e u z ∧ Check y z

variable {e u v w z j i y c : Nat}

theorem Site.unique (h : Site e u z) (g : Site e u j) : z=j := by
  by_cases endAt : e=beat 17
  · exact (h.gate endAt).unique (g.gate endAt)
  · exact (h.plain endAt).trans (g.plain endAt).symm

theorem Site.transfer (h : Site e u z) (same : v ≡ u [MOD width]) : Site e v z := by
  have short : 6*v%25=6*u%25 := (same.mul_left 6).of_dvd (by decide)
  refine ⟨h.phase,fun zero => ?_,fun endAt => ?_,h.plain⟩
  · unfold Entry; rw [short]; exact h.entry zero
  · obtain ⟨s,t,a,b,x,lo,hi,r,k,p⟩ := h.gate endAt
    exact ⟨s,t,a,b,x,lo,hi,r,k,(same.of_dvd (by decide : 5^57 ∣ width)).trans p⟩

theorem Live.transfer (h : Live e u y) (same : v ≡ u [MOD width]) : Live e v y := by
  obtain ⟨z,law,test⟩ := h
  exact ⟨z,law.transfer same,test⟩

/-- Positions with no label or data check. -/
def Free (e : Nat) := e ∈ phases ∧ e≠0 ∧ e≠beat 17

theorem Free.live (h : Free e) (u y : Nat) : Live e u y :=
  ⟨0,⟨h.1,fun eq => (h.2.1 eq).elim,fun eq => (h.2.2 eq).elim,fun _ => rfl⟩,.inl rfl⟩

theorem interiors (hi : i≤17) :
    Free (afterU i) ∧ Free (afterV i) ∧ Free (afterVH i) ∧
    (i<17 → Free (afterUV i)) ∧ (i<17 → Free (beat i)) ∧ beat i≠0 := by
  obtain ⟨a,b,c,d,e⟩ := places hi
  obtain ⟨_,_,_,_,_,_,_,_,_,⟨nz,whenAt⟩,p,q,r,s⟩ := diagram hi
  exact ⟨⟨b,p⟩,⟨c,q⟩,⟨e,r⟩,fun room => ⟨d,s room⟩,
    fun room => ⟨a,nz,fun h => room.ne (whenAt h)⟩,nz⟩

theorem entry (lead : Entry u) (y : Nat) : Live 0 u y :=
  ⟨0,⟨by decide,fun _ => lead,fun eq => ((by decide : 0≠beat 17) eq).elim,fun _ => rfl⟩,.inl rfl⟩

theorem ready (s y : Nat) (eq : 6*u ≡ card s [MOD 5^22]) : Live 0 u y :=
  entry (.inl (Eq.trans (eq.of_dvd (by decide : 25 ∣ 5^22)) (card_low s))) y

end Planar.Drum
