import Planar.RelaySplit

/-!
# The sets of states needed to pay all suffixes

A purse contains a subset of the finite reserve. For every legal
completion some state in the purse pays for it. On reading one digit
take all possible successors still in the reserve. The choice of a
predecessor may depend on the suffix; the set of successors does not.
-/

namespace Planar.Relay
open Sieve Calendar Shuttle Shuttle.Scale MatrixMortality ReturnHinge

/-- Prices which jointly cover the remaining legal plans. Empty purses
are allowed exactly where there is no legal completion. -/
structure Purse (m : Rig) (g : Scale) (target : ℕ) where
  /-- Logical position. -/
  cursor : Cursor
  /-- Elapsed ticks since the preceding command. -/
  elapsed : ℕ
  /-- Candidate prices. -/
  states : Set ℚ
  small : Within cursor
  inside : states ⊆ Fare.reserve m
  covers : ∀ {k v}, Verse m g target cursor elapsed k v → ∃ a ∈ states, Fare.Bill m a k v

namespace Purse

variable {m : Rig} {g : Scale} {target n : ℕ} {s : Cursor} {d : ℤ}

/-- Pullbacks at a tick from one finite set of prices to another. -/
def Link (m : Rig) (S : Set ℚ) (d : ℤ) (T : Set ℚ) :=
  ∀ b ∈ T, ∃ a ∈ S, ∃ l : List ReturnHinge.Stroke,
    l.length = Fare.width m ∧ a = Fare.fee m l d + m.Z*b

/-- The singleton initial state is sufficient exactly under the
all-phrases condition used in the reverse reduction. -/
def start (p : Casting m g target) : Purse m g target where
  cursor := .band .reflection
  elapsed := 0
  states := {m.dial.base}
  small := trivial
  inside := Set.singleton_subset_iff.mpr (Set.mem_insert ..)
  covers := by
    intro k v plan
    have phrase := plan.phrase
    rw [zero_add,pow_zero,one_mul] at phrase
    obtain ⟨l,len,eq⟩ := p.plans phrase
    refine ⟨_,Set.mem_singleton _,l,len,?_⟩
    rw [Fare.port_eval,ReturnHinge.Stroke.charge,len]
    exact eq_sub_iff_add_eq.mpr eq

variable (p : Purse m g target)

/-- All successors of the current prices for digit d, restricted to
states admitting paths to a terminal price. -/
def next (d : ℤ) :=
  {b ∈ Fare.reserve m | ∃ a ∈ p.states, ∃ l : List ReturnHinge.Stroke,
    l.length = Fare.width m ∧ a = Fare.fee m l d + m.Z*b}

theorem step (hd : d = 0 ∨ d = 1 ∨ d = -1) (small : Within s)
    (lift : ∀ {k v}, Verse m g target s n k v →
      Verse m g target p.cursor p.elapsed (k+1) (m.Z*(d+v))) :
    ∃ b : Purse m g target, b.cursor = s ∧ b.elapsed = n ∧ Link m p.states d b.states := by
  refine ⟨⟨s,n,p.next d,small,fun _ h => h.1,?_⟩,rfl,rfl,fun _ h => h.2⟩
  intro k v plan
  obtain ⟨a,mem,bill⟩ := p.covers (lift plan)
  obtain ⟨l,b,len,eq,pay⟩ := bill.split plan.pos
  have stroke : Lattice.Chain m.Z (Fare.fees m) a b :=
    eq.symm ▸ Lattice.Chain.step (d := Fare.fee m l d) ⟨l,len,d,hd,rfl⟩ (.nil _)
  have path := (Fare.reserve_reached (p.inside mem)).join stroke
  have reached : b ∈ Fare.reserve m :=
    Set.mem_insert_of_mem _ ⟨path,pay.continues plan⟩
  exact ⟨b,⟨reached,a,mem,l,len,eq⟩,pay⟩

theorem wait : ∃ b : Purse m g target, b.cursor = p.cursor ∧
    b.elapsed = p.elapsed+1 ∧ Link m p.states 0 b.states := by
  refine p.step (.inl rfl) p.small ?_
  intro k v flow
  rw [Int.cast_zero,zero_add]
  exact .wait flow

theorem move (h : Strike g p.cursor (p.elapsed+1) d s) (ne : s ≠ .band .reflection) :
    ∃ b : Purse m g target, b.cursor = s ∧ b.elapsed = 0 ∧ Link m p.states d b.states :=
  p.step (.inr h.1) h.seated (fun tail => .read h ne tail)

end Purse
end Planar.Relay
