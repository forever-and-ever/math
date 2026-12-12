import MatrixMortality.Echo.Packet
import MatrixMortality.Echo.Tape
import MatrixMortality.Undecidability.UniversalTwoTag

/-!
# A universal firing table

All choices of finite alphabets and tables are made before the input
is given. Compiling an input just concatenates a fixed word per symbol.
-/

namespace MatrixMortality.Echo
open Undecidability

/-- A fixed table with a primitive-recursive input tape. -/
structure Source where
  /-- Fixed table of binary firings. -/
  table : Beacon
  /-- Initial marked residues for a program. -/
  word : Nat.Partrec.Code → List ℕ
  effective : Primrec (fun i => table.initial (word i))
  valid : ∀ i, ∀ x ∈ word i, x<table.period
  live : ∀ i, word i≠[]
  terminates : ∀ i, Ends table.emit 0 (word i) ↔ CodeHalts i

theorem universal : Nonempty Source := by
  let s := UniversalTwoTag.source
  let f := strokes s.system s.haltLabel
  obtain ⟨α,fin,t,enc,bound,good⟩ := Relay.binary f
  let p := Plate.ofFinite α
  let b := p.board t
  let code := fun a => p.canonical (enc a)
  let w := fun i => (s.input i).flatMap code
  refine ⟨b,w,?_,?_,?_,?_⟩
  · let cells := fun a => (code a).flatMap b.write
    have recWord : Primrec cells := Primrec.dom_finite _
    have signal := Primrec.list_flatMap s.input_primrec (recWord.comp₂ Primrec₂.right)
    have pad := Primrec.list_append.comp signal (Primrec.const (List.replicate (3*b.period) false))
    exact pad.of_eq fun i => by simp [Beacon.initial,w,cells,List.flatMap_assoc]
  · intro i x mem
    obtain ⟨a,_,hit⟩ := List.mem_flatMap.mp mem
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hit
    exact p.addr_lt _ _ (by decide)
  · intro i empty
    obtain ⟨a,q,hq⟩ := List.exists_cons_of_ne_nil (s.input_nonempty i)
    have size : (code a).length=p.width := (p.written _).size
    have nonzero : 0<p.width := by have := p.positive; unfold Plate.width; omega
    unfold w at empty
    rw [hq,List.flatMap_cons] at empty
    have bad := (List.append_eq_nil_iff.mp empty).1
    rw [bad] at size
    simp at size
    omega
  · intro i
    have exactCode : w i=((s.input i).map enc).flatMap p.canonical := by
      simp [w,code,List.flatMap_map]
    rw [exactCode,p.exact_run t bound,good]
    exact twoTag_iff s i

/-- One fixed universal table, independent of the encoded program. -/
noncomputable def source := Classical.choice universal

end MatrixMortality.Echo
