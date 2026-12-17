import Planar.RelayDues

/-!
# Verifying both finite tables by search
-/

namespace Planar.Relay
open Primrec LeanWang.Kari.SignedPrimrec
open MatrixMortality ReturnHinge
open Sieve Calendar Shuttle Shuttle.Scale

noncomputable section
open Classical

namespace Search

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

theorem Model.funding {m : α → Rig} (h : Model m) (g : Scale) {u : α → ℕ}
    (v : Primrec u) {l : α → List Row} (rows : Primrec l) :
    Attested fun z => Funding (m z) g (u z) ((l z).map unpack) := by
  have via := h.comp (fst (β := Row))
  have next := (via.wait g (v.comp fst) (rows.comp fst) snd).onList rows
  have command := (via.move g (v.comp fst) (rows.comp fst) snd).onList rows
  have finalGate := (via.endAt g (v.comp fst) snd).onList rows
  have records := next.and (command.and finalGate)
  refine ((h.root_mem rows).and ((h.launch g).and ((h.finish v).and records))).iff ?_
  intro z
  constructor
  · rintro ⟨opening,launch,finish,w,hits,endAt⟩
    refine ⟨opening,launch,finish,?_,?_,?_⟩
    · intro a mem
      obtain ⟨r,page,rfl⟩ := List.mem_map.mp mem
      exact w r page
    · intro a mem
      obtain ⟨r,page,rfl⟩ := List.mem_map.mp mem
      exact hits r page
    · intro a mem
      obtain ⟨r,page,rfl⟩ := List.mem_map.mp mem
      exact endAt r page
  · exact fun f => ⟨f.opening,f.launch,f.finish,fun _ mem => f.wait _ (List.mem_map_of_mem mem),
      fun _ mem => f.move _ (List.mem_map_of_mem mem),fun _ mem => f.endAt _ (List.mem_map_of_mem mem)⟩

/-- The verifier knows nothing about the internal layout of the
controller. Only exact payments and all-branch checks are needed. -/
def Valid (g : Scale) (u : ℕ) (m : Rig) :=
  ∃ a b : List Row, Patrol m g u (a.map unpack) ∧ Funding m g u (b.map unpack)

theorem Model.valid {m : α → Rig} (h : Model m) (g : Scale) {u : α → ℕ}
    (v : Primrec u) : Attested fun x => Valid g (u x) (m x) := by
  have a := h.comp (fst (β := List Row))
  have b := v.comp (fst (β := List Row))
  have patrol := (a.patrol g b snd).project
  have funding := (a.funding g b snd).project
  refine (patrol.and funding).iff ?_
  intro x
  exact ⟨fun ⟨⟨l,r⟩,⟨t,s⟩⟩ => ⟨l,t,r,s⟩,fun ⟨l,t,r,s⟩ => ⟨⟨l,r⟩,⟨t,s⟩⟩⟩

theorem supply (g : Scale) (n : ℕ) (high : 180*beat ≤ n) :
    ∃ a : Offer, Valid g n (instrument a) := by
  obtain ⟨a,p,q,read,pay⟩ := supplied g n high
  obtain ⟨l,leftBook⟩ := clip p
  obtain ⟨t,rightBook⟩ := clip q
  exact ⟨a,l,t,leftBook.patrol read,rightBook.funding pay⟩

theorem Valid.halting {g : Scale} {i : ℕ} {m : Rig}
    (v : Valid g (g.addr (g.input i)) m) :
    m.dead ↔ Mortality.SourceMachine.U2Halts i := by
  obtain ⟨_,_,p,f⟩ := v
  exact splice p f

end Search

end

end Planar.Relay
