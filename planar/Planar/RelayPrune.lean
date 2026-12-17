import Planar.RelayValidation

/-!
# Only the finite set of seated cursors is needed
-/

namespace Planar.Relay
open Primrec LeanWang.Kari.SignedPrimrec
open MatrixMortality ReturnHinge
open Sieve Calendar Shuttle Shuttle.Scale

noncomputable section
open Classical

namespace Search

/-- Coordinates of a row with a bounded control. -/
abbrev Row := Seat × ℕ × ℕ × List Beam

/-- Erase the cursor bound. -/
def unpack (r : Row) : Docket := ⟨r.1.val,r.2.1,r.2.2.1,r.2.2.2⟩

/-- Keep every usable row, including all of its ports. -/
def Clip (l : List Docket) (t : List Row) :=
  ∀ a, a ∈ t.map unpack ↔ a ∈ l ∧ Within a.cursor

theorem clip (l : List Docket) : ∃ t, Clip l t := by
  induction l with
  | nil => exact ⟨[],fun a => by simp⟩
  | cons a l ih =>
    obtain ⟨t,h⟩ := ih
    by_cases held : Within a.cursor
    · let r : Row := (⟨a.cursor,held⟩,a.elapsed,a.inset,a.ports)
      refine ⟨r::t,fun b => ?_⟩
      rw [List.map_cons,show unpack r = a from rfl,List.mem_cons,List.mem_cons,h]
      by_cases same : b = a
      · simp [same,held]
      · simp [same]
    · refine ⟨t,fun b => ?_⟩
      rw [h,List.mem_cons]
      by_cases same : b = a
      · simp [same,held]
      · simp [same]

variable {m : Rig} {g : Scale} {target : ℕ} {a : Docket}
  {l : List Docket} {t : List Row} {d : ℤ} {x : Beam}

namespace Clip

variable (h : Clip l t)
include h

theorem root_mem (openAt : root m ∈ l) : root m ∈ t.map unpack :=
  (h _).mpr ⟨openAt,trivial⟩

theorem leave (held : Within a.cursor) (exit : ContinueAt m g target l a d x) :
    ContinueAt m g target (t.map unpack) a d x := by
  obtain ⟨b,mem,port,move⟩ := exit
  have inside : Within b.cursor := by
    rcases move with ⟨_,serves⟩|⟨_,_,strike,_⟩
    · rw [serves.1]; exact held
    · exact strike.seated
  exact ⟨b,(h _).mpr ⟨mem,inside⟩,port,move⟩

theorem patrol (p : Patrol m g target l) : Patrol m g target (t.map unpack) := by
  refine ⟨h.root_mem p.opening,p.launch,?_⟩
  intro b page y port e cap
  obtain ⟨mem,bound⟩ := (h _).mp page
  exact (p.panels b mem y port e cap).lift (fun _ => h.leave bound) (fun _ h => h)

theorem funding (p : Funding m g target l) : Funding m g target (t.map unpack) := by
  refine ⟨h.root_mem p.opening,p.launch,p.finish,?_,?_,?_⟩
  · intro b page
    obtain ⟨mem,bound⟩ := (h _).mp page
    obtain ⟨q,hit,here,work⟩ := p.wait b mem
    exact ⟨q,(h _).mpr ⟨hit,here.1.symm ▸ bound⟩,here,work⟩
  · intro b page e s strike ne
    obtain ⟨q,hit,here,work⟩ := p.move b ((h _).mp page).1 e s strike ne
    exact ⟨q,(h _).mpr ⟨hit,here.1.symm ▸ strike.seated⟩,here,work⟩
  · exact fun b page => p.endAt b ((h _).mp page).1

end Clip

end Search

end

end Planar.Relay
