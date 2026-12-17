import Planar.RelayAccount

/-!
# A superposition at the packet anchor times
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

theorem events (t : ℤ) (f : Packet → ℤ) :
    ∑ a, f a * lamp (p.On (.event a) t) =
      (p.cues.map fun c => f c.2 * lamp (t = (c.1:ℤ))).sum := by
  rw [← List.sum_toFinset _ p.distinct]
  by_cases hit : ∃ a, p.On (.event a) t
  · obtain ⟨a,n,rfl,h⟩ := hit
    have here : p.On (.event a) n := ⟨n,rfl,h⟩
    rw [Fintype.sum_eq_single a,Finset.sum_eq_single_of_mem (n,a) (List.mem_toFinset.mpr h)]
    · rw [lamp.lit here,lamp.lit rfl]
    · rintro ⟨m,b⟩ mem ne
      refine mul_eq_zero_of_right _ (lamp.dark ?_)
      intro eq
      have same : n = m := Int.ofNat_inj.mp eq
      subst m
      exact ne (congrArg (Prod.mk n) (unique (List.mem_toFinset.mp mem) h))
    · intro b ne
      refine mul_eq_zero_of_right _ (lamp.dark ?_)
      rintro ⟨m,eq,inList⟩
      have same := Int.ofNat_inj.mp eq
      subst m
      exact ne (unique inList h)
  · have empty : ∀ c ∈ p.cues.toFinset, t ≠ (c.1:ℤ) :=
      fun c mem eq => hit ⟨c.2,c.1,eq,List.mem_toFinset.mp mem⟩
    rw [Finset.sum_eq_zero (fun a _ => mul_eq_zero_of_right (f a)
      (lamp.dark (not_exists.mp hit a)))]
    exact (Finset.sum_eq_zero fun c mem => mul_eq_zero_of_right _ (lamp.dark (empty c mem))).symm

theorem scatter_eq (d : ℤ) (f : Packet → ℤ → ℤ) (i t : ℤ) :
    p.scatter d f i t =
    (p.cues.map fun c => f c.2 i * lamp (t = c.1-d+i*Pace.J)).sum := by
  rw [scatter,p.events (t+d-i*Pace.J) (fun a => f a i)]
  refine congrArg List.sum (List.map_congr_left fun c _ => congrArg (f c.2 i * ·) ?_)
  rw [lamp.iff]
  omega

/-- A displayed bit from any of the three storage polynomials. -/
def stash (s : Packet.Track) :=
  p.scatter (Pace.jump s) (fun a i => lamp (i ∈ a.bits s))

theorem stash_eq (s : Packet.Track) (i t : ℤ) :
    p.stash s i t = lamp (∃ (a : Packet) (r : ℕ),
      i ∈ a.bits s ∧ (r,a) ∈ p.cues ∧ t = r-Pace.jump s+i*Pace.J) := by
  let active := {a : Packet | i ∈ a.bits s ∧ p.On (.event a) (t+Pace.jump s-i*Pace.J)}
  have uniqueAt : active.Subsingleton := by
    rintro a ⟨_,r,hr,left⟩ b ⟨_,u,hu,right⟩
    have eq : r = u := by omega
    subst u
    exact unique left right
  have eq : p.stash s i t = ∑ a, lamp (a ∈ active) := by
    rw [stash,scatter]
    exact Finset.sum_congr rfl fun _ _ => (lamp.select ..).symm
  rw [eq,← lamp.recover (lamp.total.mpr uniqueAt)]
  have one := lamp.subset uniqueAt Set.univ
  simp only [Set.mem_univ,lamp.lit trivial,mul_one] at one
  rw [one,lamp.one,lamp.iff]
  constructor
  · rintro ⟨a,⟨mem,r,eq',hit⟩,_⟩
    exact ⟨a,r,mem,hit,by omega⟩
  · rintro ⟨a,r,mem,hit,eq'⟩
    exact ⟨a,⟨mem,r,by omega,hit⟩,trivial⟩

theorem stash_bit (s : Packet.Track) (i t : ℤ) : Bit (p.stash s i t) := by
  rw [stash_eq]
  exact lamp.bit _

theorem binary (high : 180*beat ≤ target) (i t : ℤ) :
    Bit (p.stash .before i t + p.stash .after i t) := by
  rw [stash_eq,stash_eq,lamp.exclusive]
  rintro ⟨a,r,_,hit,left⟩ ⟨b,u,_,mem,right⟩
  have same := add_right_cancel (left.symm.trans right)
  have impossible := (anchor high hit mem (i := true) (j := false) same).2.2
  contradiction

end Plan

end

end Planar.Relay
