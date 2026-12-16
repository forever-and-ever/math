import Planar.RelayPurse

/-!
# Finite representatives for the funding table

A key consists of the control position, the two clocks and a subset
of the reserve. Keep one representative of each inhabited key.
-/

namespace Planar.Relay.Purse
open Sieve Calendar Shuttle Shuttle.Scale MatrixMortality ReturnHinge

variable {m : Rig} {g : Scale} {target n : ℕ} {s : Cursor} {d : ℤ}
  {p t : Purse m g target}

/-- One representative for each possible finite key. -/
theorem thin {α β : Type} [Finite β] (key : α → β) :
    ∃ l : List α, ∀ a, ∃ b ∈ l, key b = key a := by
  classical
  have has (y : Set.range key) : ∃ b, key b = y.val := y.property
  choose pick law using has
  have finite := Set.finite_range pick
  refine ⟨finite.toFinset.toList,?_⟩
  intro a
  let y : Set.range key := ⟨key a,a,rfl⟩
  exact ⟨pick y,Finset.mem_toList.mpr (finite.mem_toFinset.mpr ⟨y,rfl⟩),law y⟩

theorem rack (m : Rig) (g : Scale) (target : ℕ) :
    ∃ l : List (Purse m g target), ∀ p : Purse m g target,
      ∃ b ∈ l, b.cursor = p.cursor ∧
        stamp g target b.elapsed = stamp g target p.elapsed ∧ b.states = p.states := by
  letI : Finite (𝒫 (Fare.reserve m)) := (Fare.reserve_finite m).powerset
  let key (p : Purse m g target) :=
    ((⟨p.cursor,p.small⟩ : Seat),stamp g target p.elapsed,
      (⟨p.states,p.inside⟩ : 𝒫 (Fare.reserve m)))
  obtain ⟨l,all⟩ := thin key
  refine ⟨l,fun p => ?_⟩
  obtain ⟨b,mem,eq⟩ := all p
  have same := Prod.mk.inj eq
  have rest := Prod.mk.inj same.2
  exact ⟨b,mem,congrArg Subtype.val same.1,rest.1,congrArg Subtype.val rest.2⟩

/-- All prices are put at the exact tick, with no inset. -/
noncomputable def row (p : Purse m g target) : Docket :=
  let finite := (Fare.reserve_finite m).subset p.inside
  ⟨p.cursor,p.elapsed,0,finite.toFinset.toList.map (Fare.port m)⟩

theorem mem_row {x : Beam} : x ∈ p.row.ports ↔ ∃ a ∈ p.states, Fare.port m a = x := by
  simp only [row,List.mem_map,Finset.mem_toList,Set.Finite.mem_toFinset]

theorem initial (h : Casting m g target) : (start h).row = root m := by
  have eq : ((Fare.reserve_finite m).subset (start h).inside).toFinset = {m.dial.base} := by
    ext a
    rw [Set.Finite.mem_toFinset,Finset.mem_singleton]
    rfl
  simp only [row,eq,Finset.toList_singleton,List.map_singleton]
  rfl

theorem Link.row (h : Link m p.states d t.states) : Fare.Link m p.row d t.row := by
  intro y mem
  obtain ⟨b,hb,rfl⟩ := mem_row.mp mem
  obtain ⟨a,ha,l,len,eq⟩ := h b hb
  exact ⟨_,mem_row.mpr ⟨a,ha,rfl⟩,l,congrArg (· + 0) len,Fare.turn len eq⟩

theorem gate {later : Bool} (h : Order g target p.cursor (p.elapsed+1) d later) :
    Fare.Paid m p.row 1 (m.Z*(d+forecast m.clock later)) := by
  obtain ⟨a,mem,l,len,eq⟩ := p.covers (.last h)
  exact ⟨_,mem_row.mpr ⟨a,mem,rfl⟩,l,len,eq⟩

end Planar.Relay.Purse
