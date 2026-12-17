import Planar.RelayLoom

/-!
# The value of an entire list of emissions
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)

noncomputable section
open Classical

variable {g : Scale} {target : ℕ}

namespace Plan

variable (p : Plan g target)

/-- All starts at this slot. The cutoff is only a way to enumerate
the finite set; the characteristic predicate is the graph's. -/
def starts (s : Slot g target) :=
  ((Finset.Icc (0:ℤ) p.extent).filter (p.Sends s.1.driver)).toList

theorem starts_iff (s : Slot g target) (u : ℤ) :
    u ∈ p.starts s ↔ p.Sends s.1.driver u := by
  rw [starts,Finset.mem_toList,Finset.mem_filter,Finset.mem_Icc]
  exact ⟨And.right,fun h => ⟨by have := h.active; omega,h⟩⟩

/-- The train family, including shifted high responses. -/
def relayAt (s : Slot g target) (d : ℤ) (f : ℤ → ℤ) : Fabric :=
  fun i t => f i * lamp (p.Sends s.1.driver (t-d-i*Pace.J))

theorem relayAt_eq (s : Slot g target) (d : ℤ) (f : ℤ → ℤ) (i t : ℤ) :
    p.relayAt s d f i t =
      ((p.starts s).map fun u => runout f (u+d) i t).sum := by
  have nd : (p.starts s).Nodup := Finset.nodup_toList _
  have right (u : ℤ) : runout f (u+d) i t =
      if t-d-i*Pace.J = u then f i else 0 := by
    have eq : t = u+d+i*Pace.J ↔ t-d-i*Pace.J = u := by omega
    simp [runout,lamp,eq]
  simp only [right,← List.sum_toFinset _ nd,Finset.sum_ite_eq,List.mem_toFinset,
    starts_iff,relayAt,lamp,mul_ite,mul_one,mul_zero]

theorem emits (s : Slot g target) (i t : ℤ) :
    p.grid (some s) i t = p.relayAt s 0 (fun j => sectionBit j 0) i t := by
  simp only [grid,train,relayAt,sub_zero,sectionBit,← lamp.select,and_assoc]

/-- The end pin separated from all packet groups. -/
theorem pins (i t : ℤ) :
    p.grid none i t =
      p.scatter Pace.H (fun a k => lamp (k ∈ a.pins)) i t +
      runout (fun k => lamp (k = 0)) (p.extent-Pace.H) i t := by
  have pinPacket {a : Packet} (h : i ∈ a.pins) : i ∈ pinset.erase 0 := ((Post.slots a).2 i h).1
  by_cases mem : i ∈ pinset.erase 0
  · let v : Post := ⟨i,mem⟩
    have ne := v.nz
    rw [grid,pin_at (v := v),Trigger.report_iff,runout,lamp.dark ne,zero_mul,add_zero,scatter]
    have single : ({a : Packet | i ∈ a.pins ∧ p.On (.event a) (t+Pace.H-i*Pace.J)} :
        Set Packet).Subsingleton := by
      rintro a ⟨_,r,hr,left⟩ b ⟨_,u,hu,right⟩
      have eq : r = u := by omega
      subst u
      exact unique left right
    have one := lamp.subset single Set.univ
    simp only [Set.mem_univ,lamp.lit trivial,mul_one,Set.mem_setOf_eq] at one
    simp only [← lamp.select,one,lamp.iff,Pace.place]
    constructor
    · rintro ⟨a,r,h,hit,eq⟩
      exact ⟨a,⟨h,r,by change t = (r:ℤ)+(-Pace.H+i*Pace.J) at eq; omega,hit⟩,trivial⟩
    · rintro ⟨a,⟨h,r,eq,hit⟩,_⟩
      exact ⟨a,r,h,hit,by change t = (r:ℤ)+(-Pace.H+i*Pace.J); omega⟩
  · have empty : ∀ a : Packet, i ∉ a.pins := fun _ h => mem (pinPacket h)
    have pinOnly : p.pin i t ↔ i = 0 ∧ Trigger.EndPin p t := by
      refine ⟨?_,Or.inl⟩
      rintro (h | ⟨v,rfl,_⟩)
      · exact h
      · exact (mem v.property).elim
    rw [grid,pinOnly,scatter]
    simp only [runout,lamp.dark (empty _),zero_mul,Finset.sum_const_zero,zero_add,
      ← lamp.select,lamp.iff,Trigger.EndPin]
    by_cases h : i = 0
    · subst i; simp; omega
    · simp [h]

end Plan

end

end Planar.Relay
