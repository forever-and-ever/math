import Planar.RelayEntrances

/-!
# Searching for a finite patrol
-/

namespace Planar.Relay
open Primrec LeanWang.Kari.SignedPrimrec
open MatrixMortality ReturnHinge
open Sieve Calendar Shuttle Shuttle.Scale

noncomputable section
open Classical

namespace Search

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

theorem every_digit {P : α → ℤ → Prop} (h : ∀ d, Attested fun x => P x d) :
    Attested fun x => ∀ d : ℤ, |d| < 100 → P x d := by
  refine (fixed_cases (P := P) (Finset.Ioo (-100) 100) h).iff ?_
  intro x
  simp only [Finset.mem_Ioo,abs_lt]

namespace Model

variable {m : α → Rig} {u : α → ℕ} {l : α → List Row} {a : α → Row}
  (h : Model m) (g : Scale) (v : Primrec u) (rows : Primrec l)
include h v rows

theorem port_tests {y : α → Beam} (r : Primrec a) (p : Primrec y) :
    Attested fun z => ∀ d : ℤ, |d| < 100 →
      Panel (m z) (ContinueAt (m z) g (u z) ((l z).map unpack) (unpack (a z)) d)
        (GateAt (m z) g (u z) (unpack (a z)) d) true (Beam.before (m z) d (y z)) :=
  every_digit fun d =>
    h.panel (h.continue_test g v rows r d) (h.gate_test g v r d) (h.before p d)

theorem patrol :
    Attested fun z => Patrol (m z) g (u z) ((l z).map unpack) := by
  have r := fst (α := α) (β := Row)
  have p := fst (α := α × Row) (β := Beam)
  have old := r.comp p
  have port := (h.comp old).port_tests g (v.comp old) (rows.comp old) (snd.comp p) snd
  have all := (port.onList (ports snd)).onList rows
  refine ((h.root_mem rows).and ((h.entry g).and all)).iff ?_
  intro z
  constructor
  · rintro ⟨opening,launch,tests⟩
    refine ⟨opening,launch,?_⟩
    intro b mem
    obtain ⟨a,here,rfl⟩ := List.mem_map.mp mem
    exact tests a here
  · exact fun t => ⟨t.opening,t.launch,fun _ mem => t.panels _ (List.mem_map_of_mem mem)⟩

end Model

end Search

end

end Planar.Relay
