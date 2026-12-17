import Planar.RelaySpur

/-!
# No private check reuses a source

Each tap is signed and has a distinct nominal site within its field.
These two facts also control the unintended response to a write made
at a different site.
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)

noncomputable section
open Classical

variable {g : Scale} {target : ℕ} {s : Spur g target}

namespace Spur

theorem separate (f : Driver g target) (b : Bool) (a d : ℤ) :
    ((row f b a d).map site).Nodup := by
  rw [row,List.map_map]
  exact List.Nodup.map (by intro i j h; simpa using h) (Finset.nodup_toList _)

theorem sites {f : Driver g target} {b : Bool} {a d : ℤ} {v : Site g target}
    (h : v ∈ (row f b a d).map site) : ∃ e, v = some (.edge e,b) := by
  rw [row,List.map_map] at h
  obtain ⟨e,_,eq⟩ := List.mem_map.mp h
  exact ⟨e,eq.symm⟩

/-- Bounds before converting phase differences to integral delays. -/
def Fits (s : Spur g target) :=
  (s.sign = 1 ∨ s.sign = -1) ∧ -33 ≤ s.column ∧ s.column ≤ 33 ∧
  0 ≤ s.delay ∧ s.delay ≤ Pace.late

theorem fitsRow {f : Driver g target} {b : Bool} {a d : ℤ}
    (hit : s ∈ row f b a d) (unit : a = 1 ∨ a = -1) (lo : 0 ≤ d) (hi : d ≤ Pace.late) :
    s.Fits := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hit
  exact ⟨unit,by norm_num,by norm_num,lo,hi⟩

theorem fitsPair {r : Trigger} {a : ℤ} (hit : s ∈ pair r a) (unit : a = 1 ∨ a = -1) :
    s.Fits := by
  have gap := Pace.order
  have cols (b : Bool) : -33 ≤ r.column b ∧ r.column b ≤ 33 := by
    unfold Trigger.column
    split <;> split <;> decide
  have rate : 0 ≤ r.delay ∧ r.delay ≤ Pace.late := by unfold Trigger.delay; split <;> omega
  simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl
  · exact ⟨unit,(cols false).1,(cols false).2,rate⟩
  · exact ⟨by change -a = 1 ∨ -a = -1; omega,(cols true).1,(cols true).2,rate⟩

end Spur

namespace Trial
open Spur

theorem unique (u : Trial g target) : (u.inputs.map site).Nodup := by
  cases u with
  | count => exact separate ..
  | clash => simp [inputs,pair,probe]
  | copy a =>
    rw [inputs,List.map_cons,List.nodup_cons]
    refine ⟨fun h => ?_,separate ..⟩
    obtain ⟨e,eq⟩ := sites h
    exact a.property e (Option.some.inj eq)
  | net v =>
    rw [inputs,List.map_append]
    refine (separate ..).append (separate ..) ?_
    intro i hi hu
    obtain ⟨_,eq⟩ := sites hi
    obtain ⟨_,line⟩ := sites hu
    rw [line] at eq
    cases eq
  | chain w => simp [inputs]
  | pin v => simp [inputs,pair,probe]

theorem inputs_fit {u : Trial g target} (mem : s ∈ u.inputs) : s.Fits := by
  have gap := Pace.order
  cases u with
  | count => exact fitsRow mem (.inl rfl) le_rfl (by omega)
  | clash =>
    rcases List.mem_append.mp mem with h|h <;> exact fitsPair h (.inl rfl)
  | copy a =>
    rcases List.mem_cons.mp mem with rfl|h
    · exact ⟨.inl rfl,by norm_num,by norm_num,le_rfl,show 0 ≤ Pace.late by omega⟩
    · exact fitsRow h (.inr rfl) le_rfl (by omega)
  | net v =>
    rcases List.mem_append.mp mem with h|h
    · exact fitsRow h (.inl rfl) le_rfl (by omega)
    · exact fitsRow h (.inr rfl) (by decide) (by omega)
  | chain w =>
    simp only [inputs,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact ⟨.inl rfl,by norm_num,by norm_num,le_rfl,show 0 ≤ Pace.late by omega⟩
    · exact ⟨.inr rfl,by norm_num,by norm_num,Pace.positive.le,show Pace.J ≤ Pace.late by omega⟩
  | pin v =>
    rcases List.mem_cons.mp mem with rfl|h
    · have size := v.bounds
      have ok : -33 ≤ -(v:ℤ) ∧ -(v:ℤ) ≤ 33 := by omega
      exact ⟨.inl rfl,ok.1,ok.2,le_rfl,show 0 ≤ Pace.late by omega⟩
    · exact fitsPair h (.inr rfl)

end Trial
end

end Planar.Relay
