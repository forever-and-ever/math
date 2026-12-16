import Planar.RelayRack

/-!
# Exact completeness of finite funding

Having a payment for every admissible phrase is equivalent to having
a finite table of payments. The forward implication uses contraction,
denominator cancellation and a finite set of residual subsets. The
reverse implication concatenates payments and needs no contraction.
-/

namespace Planar.Relay
open Sieve Calendar Shuttle Shuttle.Scale MatrixMortality ReturnHinge

variable {m : Rig} {g : Scale} {target : ℕ}

theorem Casting.table (c : Casting m g target) :
    ∃ l : List Docket, Funding m g target l := by
  obtain ⟨book,all⟩ := Purse.rack m g target
  let pages := Purse.start c :: book
  let table := pages.map Purse.row
  have pick (p : Purse m g target) :
      ∃ b : Purse m g target, b.row ∈ table ∧ Serves g target b.row p.cursor p.elapsed ∧
        b.states = p.states := by
    obtain ⟨b,mem,here,time,eq⟩ := all p
    exact ⟨b,List.mem_map_of_mem (List.mem_cons_of_mem _ mem),⟨here,time⟩,eq⟩
  refine ⟨table,?_,c.launch,c.finish,?_,?_,?_⟩
  · have h : (Purse.start c).row ∈ table := List.mem_map_of_mem List.mem_cons_self
    rwa [Purse.initial] at h
  · intro a mem
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp mem
    obtain ⟨t,s,time,link⟩ := p.wait
    obtain ⟨b,page,atTick,same⟩ := pick t
    rw [s,time] at atTick
    rw [← same] at link
    exact ⟨b.row,page,atTick,link.row⟩
  · intro a mem d t hit ne
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp mem
    obtain ⟨q,s,time,link⟩ := p.move hit ne
    obtain ⟨b,page,atTick,same⟩ := pick q
    rw [s,time] at atTick
    rw [← same] at link
    exact ⟨b.row,page,atTick,link.row⟩
  · intro a mem d later ord
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp mem
    exact Purse.gate ord

/-- The unbounded phrase quantifier on the payment side costs no
additional hypothesis beyond the finite table. -/
theorem casting_iff (m : Rig) (g : Scale) (positive : 0 < target) :
    Casting m g target ↔ ∃ l, Funding m g target l :=
  ⟨Casting.table,fun ⟨_,h⟩ => h.casting positive⟩

end Planar.Relay
