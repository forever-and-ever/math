import Planar.RelayWeigh

/-!
# The narrow polynomials carried by a single family
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)

noncomputable section
open Classical

variable {g : Scale} {target : ℕ}

open MatrixMortality.HeptagonalRelay

/-- A polynomial in the train separation, supported inside the
columns to which the offset separation theorem applies. -/
structure Freight (X : ℚ) (f : ℤ → ℤ) (v : ℚ) : Prop where
  price : Weigh X f v
  narrow : ∀ i, f i ≠ 0 → Narrow i

namespace Freight

variable {X v w : ℚ} {f h : ℤ → ℤ}

theorem sub (a : Freight X f v) (b : Freight X h w) :
    Freight X (fun i => f i - h i) (v-w) := by
  refine ⟨a.price.sub b.price,fun i nz => ?_⟩
  by_cases hit : f i = 0
  · exact b.narrow i (fun off => nz (by simp [hit,off]))
  · exact a.narrow i hit

theorem point (X : ℚ) {a : ℤ} (h : Narrow a) :
    Freight X (fun i => lamp (i = a)) (X^a) := by
  refine ⟨Weigh.lamp_at X a,fun i nz => ?_⟩
  have eq : i = a := of_not_not fun ne => nz (lamp.dark ne)
  exact eq.symm ▸ h

theorem spread (X : ℚ) {l : List ℤ} (nd : l.Nodup)
    (inside : ∀ i ∈ l, Narrow i) :
    Freight X (fun i => lamp (i ∈ l)) (value X (ones l)) := by
  refine ⟨⟨l.toFinset,?_,?_⟩,?_⟩
  · exact fun i nz => List.mem_toFinset.mpr (of_not_not fun ne => nz (lamp.dark ne))
  · have eq : ∑ i ∈ l.toFinset, X^i * (lamp (i ∈ l) : ℚ) =
        ∑ i ∈ l.toFinset, X^i := by
      refine Finset.sum_congr rfl fun i hit => ?_
      rw [lamp.lit (List.mem_toFinset.mp hit),Int.cast_one,mul_one]
    rw [eq,List.sum_toFinset _ nd]
    clear nd inside eq
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.map_cons,List.sum_cons,ih,ones,ones,List.map_cons,value,Int.cast_one,mul_one]
  · exact fun i nz => inside i (of_not_not fun ne => nz (lamp.dark ne))

theorem seven (X : ℚ) : Freight X (fun i => sectionBit i 0) (wheel X) := by
  have wide : ∀ i ∈ ([0,1,2,3,4,5,6] : List ℤ), Narrow i := by unfold Narrow; decide
  have price := spread X (by decide) wide
  have shape : (fun i => lamp (i ∈ ([0,1,2,3,4,5,6] : List ℤ))) =
      (fun i => sectionBit i 0) := by
    funext i
    rw [sectionBit,lamp.iff]
    simp
    omega
  rw [shape,show ones [0,1,2,3,4,5,6] = D from rfl,train] at price
  exact price

theorem raw (X : ℚ) (l : Terms) :
    Weigh X (fun i => (l.map fun e => e.2 * lamp (i = e.1)).sum) (value X l) := by
  induction l with
  | nil => exact Weigh.zero _
  | cons e l ih =>
    obtain ⟨d,a⟩ := e
    rw [value,mul_comm]
    simp only [List.map_cons,List.sum_cons]
    exact ((Weigh.lamp_at X d).mul a).add ih

theorem teeth (X : ℚ) : Freight X trainCoeff (value X N) := by
  refine ⟨?_,fun i nz => ?_⟩
  · rw [show trainCoeff = _ from funext trainCoeff_eq]
    exact raw X N
  · have range := ((trainCoeff_range i).resolve_right nz).2
    unfold Narrow
    omega

theorem pin (X : ℚ) (a : Packet) :
    Freight X (fun i => lamp (i ∈ a.pins)) (value X (ones a.pins)) := by
  refine spread X (Post.slots a).1 fun i h => ?_
  have range := Pace.pin_bounds h
  unfold Narrow
  omega

theorem storage (X : ℚ) (a : Packet) (s : Packet.Track) :
    Freight X (fun i => lamp (i ∈ a.bits s)) (a.stored s X) := by
  refine spread X (a.placement s).1 fun i h => ?_
  have range := Pace.storage h
  unfold Narrow
  omega

end Freight

end

end Planar.Relay
