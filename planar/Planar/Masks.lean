import Planar.Pad

/-!
# Three tests for a guessed transition

Write the same mask shifted by k. The first field forces k to name a
state j. The second superimposes the forbidden differences on the old
state i. In the two copies of the last field, the central digits are
d − label(j) and d − label(j) + 1. Their common test forces equality.
Away from the center, the ruler tells us which sign needs a backing 1.
-/

namespace Planar.Prism
open Mortality Compiler Tape Sieve
open scoped Classical
noncomputable section

/-- States record the last transition. A state can never follow itself. -/
structure Graph (V : Type) where
  /-- Spacing of the states. -/
  u : Ruler V
  /-- Successor relation. -/
  edge : V → V → Prop
  apart : ∀ {i j}, edge i j → i ≠ j
  /-- Prescribed input digit. -/
  label : V → Int
  small : ∀ j, -1 ≤ label j ∧ label j ≤ 1

/-- Admissible ordinary digits. -/
def Bit (d : Int) := d=0 ∨ d=1

/-- Exact range; there is no carry or borrow within it. -/
def Mild (d : Int) := -200 ≤ d ∧ d ≤ 200

/-- All digits of a list meet one test. -/
def Every (Q : Int → Prop) (l : List Int) := ∀ d ∈ l, Q d

namespace Graph
variable {V : Type} (g : Graph V)

/-- Signed location. -/
def atV (i : V) := (g.u.loc i : Int)

theorem range (i : V) : 0≤g.atV i ∧ g.atV i≤g.u.span := ⟨by unfold atV; omega,
  by unfold atV; exact_mod_cast g.u.short i⟩

theorem inj : Function.Injective g.atV :=
  fun _ _ h => g.u.unique (Int.ofNat_inj.mp h)

/-- Spike left by the preceding guess. -/
def memory (i : V) (r : Int) := spot (r-g.atV i)

/-- A guess aligns some spike of this field with zero. -/
def key (r : Int) := if ∃ j, r = -g.atV j then (1:Int) else 0

/-- The overlay which collides with the memory on forbidden pairs. -/
def wall (r : Int) := if ∃ i j, ¬g.edge i j ∧ r=g.atV i-g.atV j then (1:Int) else 0

/-- Label at the reflected offset, zero elsewhere. -/
def note (r : Int) := if h : ∃ j, r = -g.atV j then g.label h.choose else 0

/-- The backing for off-center negative contributions. -/
def backing (r : Int) :=
  if ∃ i j, r≠0 ∧ r=g.atV i-g.atV j ∧ g.label j=1 then (1:Int) else 0

theorem memory_val (i : V) : g.u.val (g.memory i)=grain^(g.u.loc i)*grain^g.u.span := by
  rw [← g.u.center]
  exact g.u.translate spot (by intro r o; unfold spot; split <;> omega) (g.u.short i)

theorem key_support (r : Int) (out : r < -(g.u.span:Int) ∨ g.u.span < r) : g.key r=0 := by
  refine if_neg ?_
  rintro ⟨j,e⟩
  have := g.range j
  omega

theorem wall_support (r : Int) (out : r < -(g.u.span:Int) ∨ g.u.span < r) : g.wall r=0 := by
  refine if_neg ?_
  rintro ⟨i,j,_,e⟩
  have := g.range i
  have := g.range j
  omega

theorem note_support (r : Int) (out : r < -(g.u.span:Int) ∨ g.u.span < r) : g.note r=0 := by
  refine dif_neg ?_
  rintro ⟨j,e⟩
  have := g.range j
  omega

theorem read_note (j : V) : g.note (-g.atV j)=g.label j := by
  have hit : ∃ i, -g.atV j = -g.atV i := ⟨j,rfl⟩
  rw [note,dif_pos hit,g.inj (neg_inj.mp hit.choose_spec).symm]

theorem note_bound (r : Int) : -1 ≤ g.note r ∧ g.note r ≤ 1 := by
  unfold note
  split
  · exact g.small _
  · omega

theorem wall_clear {i j : V} (ok : g.edge i j) : g.wall (g.atV i-g.atV j)=0 := by
  refine if_neg ?_
  rintro ⟨a,b,bad,hit⟩
  obtain ⟨rfl,rfl⟩ := g.u.sidon (g.apart ok) hit
  exact bad ok

theorem off (i : V) {r : Int} (ne : r≠0) : Bit (g.backing r-g.note (r-g.atV i)) := by
  have bound := g.note_bound (r-g.atV i)
  unfold backing
  split
  · next h =>
    obtain ⟨a,b,_,hit,yes⟩ := h
    by_cases seen : ∃ j, r-g.atV i = -g.atV j
    · obtain ⟨j,eq⟩ := seen
      have dif : i≠j := by rintro rfl; omega
      obtain ⟨rfl,rfl⟩ := g.u.sidon dif (show g.atV i-g.atV j=g.atV a-g.atV b by omega)
      rw [eq,g.read_note,yes]
      exact .inl (by decide)
    · rw [note,dif_neg seen]
      exact .inr (by decide)
  · next none =>
    have no : g.note (r-g.atV i) ≠ 1 := by
      unfold note
      split
      · next h => exact fun e => none ⟨i,h.choose,ne,by have := h.choose_spec; omega,e⟩
      · decide
    unfold Bit
    omega

end Graph
end
end Planar.Prism
