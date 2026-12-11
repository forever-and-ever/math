import Planar.Routine

namespace Planar.Network
open Mortality Mortality.PeriodicCode Mortality.Compiler FixedAllocation FixedForward Mortality.OneCounter Tape Address
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

theorem length_injective {q n m : Nat} (same : SameLine (point q n n) (point q m m)) : n=m := by
  have eq := GlobalConverse.sameLine_affine_iff.mp
    (((canonical q n).symm.trans same).trans (canonical q m))
  exact unaryCode_injective codingPrime codingPrime_isPrime.1 (by simpa [phaseAffine] using eq)

theorem pack_injective {s x t y : Nat} (hs : s≤278) (ht : t≤278) (eq : pack s x=pack t y) :
    s=t ∧ x=y := by
  simp only [pack,bias,stride] at eq
  omega

theorem residue_bounds {e : Edge Nat} {j : Nat} (h : SupportedInstruction e.instruction)
    (hj : j ∈ residues e.instruction) : j < modulus e.instruction := by
  generalize he : e.instruction = op at h hj ⊢
  cases h <;> simp [residues,modulus] at hj ⊢ <;> omega

theorem mode_mem {e : Edge Nat} (h : SupportedInstruction e.instruction) : modulus e.instruction ∈ [1,2,3] := by
  generalize he : e.instruction=op at h ⊢
  cases h <;> decide

theorem pack_positive (q x : Nat) (hq : q≤278) : 0<pack q x := by
  simp only [pack,bias,stride];omega

theorem decode {s t : Configuration Nat} {w : List Atom} (hs : s.state≤278) (ht : t.state≤278)
    (p : Trace w (point root (pack s.state s.counter) (pack s.state s.counter)) (pack t.state t.counter)) :
    Reaches (Step fixedProgram) s t := by
  cases w with
  | nil =>
    obtain ⟨hq,hx⟩ := pack_injective hs ht (length_injective p.live.action)
    have eq : s=t := by cases s; cases t; congr
    exact eq ▸ Reaches.refl _
  | cons a rest =>
    have place := p.where (by decide)
    rw [show zone root=.ready by decide] at place
    cases a <;> simp [Atom.zone] at place
    case entry d =>
      have ok := p.head
      cases ok with | entry hd =>
        let n := pack s.state s.counter
        have pos : 0<n := pack_positive _ _ hs
        have scanEntry : SameLine (play (Atom.entry d).word (point root n n)) (point (scan d) (n-1) n) := by
          conv_lhs => arg 2; arg 2; rw [show n=n-1+1 by omega]
          exact zero _ _ _ _
        obtain ⟨sel⟩ := scan_parse hd (p.peel scanEntry (point_nz _ _ _))
        obtain ⟨srcBound,dstBound,clean⟩ := program_bounds sel.edge
        have supp := fixedEdge_supported sel.edge
        have rz := sel.zeros
        have equation : n=1+(sel.cycles*modulus sel.e.instruction)*stride+exitZeros sel.e.source sel.j := by
          rw [sel.mode, Nat.mul_assoc]
          omega
        obtain ⟨src,res⟩ := (scan_iff hs srcBound (residue_bounds supp sel.residue)).1 ⟨_,equation⟩
        obtain ⟨out,r,ev,_pos,short,atRoot⟩ := consume_routine sel.path
        obtain ⟨next,evaluation,hout⟩ := call_sound (e := sel.e) srcBound dstBound supp (res ▸ sel.residue)
          (by simpa only [← src] using sel.enough) (by simpa only [← src] using ev) clean
        have nextStep : Step fixedProgram s ⟨sel.e.target,next⟩ :=
          ⟨sel.e,sel.edge,src.symm,rfl,evaluation⟩
        have sub : r.length < (Atom.entry d::rest).length :=
          Nat.lt_trans short (Nat.lt_trans sel.shorter (by simp))
        have remaining : Reaches (Step fixedProgram) ⟨sel.e.target,next⟩ t :=
          decode (w := r) dstBound ht (by simpa [hout] using atRoot)
        exact (Reaches.single nextStep).trans remaining
termination_by w.length

end Planar.Network
