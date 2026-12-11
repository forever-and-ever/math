import Planar.Live

namespace Planar.Network
open Mortality Mortality.OneCounter Mortality.Compiler FixedAllocation FixedForward Address Tape
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

/-- Roles assigned to disjoint physical phases. -/
inductive Zone | ready | scanner (d : Nat) | active (a : A) | returned (a : A) | grow | growing | unused
  deriving DecidableEq

/-- Decode a physical phase number into its role. -/
def zone (q : Nat) : Zone :=
  if q=root then .ready else if q=growSource then .grow else if q=growScan then .growing
  else if q ∈ [1001,1002,1003] then .scanner (q-1000)
  else if let some a := ariths.find? (fun a => q=a.output) then .returned a
  else if let some a := ariths.find? (fun a => q=a.input ||
       (privatePhase a.idx 0 ≤ q && q < privatePhase a.idx 0 + a.cost)) then .active a
  else .unused

/-- The source phase advertised by the first physical letter. -/
def Atom.src : Atom → Nat
  | .localOp _ l => l.sourcePhase | .entry _ => root | .turn d => scan d
  | .jump e _ => scan (modulus e.instruction) | .back a => a.output
  | .growStart => growSource | .growLoop | .growEnd => growScan

/-- The role of the phase at which this generator may start. -/
def Atom.zone : Atom → Zone
  | .localOp a _ => .active a | .entry _ => .ready | .turn d => .scanner d
  | .jump e _ => .scanner (modulus e.instruction) | .back a => .returned a
  | .growStart => .grow | .growLoop | .growEnd => .growing

theorem checked {x : Atom} (h : Admitted x) : zone x.src=x.zone ∧ x.src<totalPhaseCount := by
  have checks : atoms.all (fun a => zone a.src==a.zone && decide (a.src<totalPhaseCount)) = true := by decide
  simpa using List.all_eq_true.mp checks x ((admitted_iff x).1 h)

theorem program_bounds {e : Edge Nat} (h : e ∈ fixedProgram.edges) :
    e.source ≤ 278 ∧ e.target ≤ 278 ∧ (e.instruction = .increment → e.source=e.target) := by
  have checks : fixedProgram.edges.all (fun e => decide (e.source ≤ 278 ∧ e.target ≤ 278 ∧
    (e.instruction = .increment → e.source=e.target))) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp checks e h)

theorem input_zone (a : A) : zone a.input = .active a := by cases a <;> decide
theorem output_zone (a : A) : zone a.output = .returned a := by cases a <;> decide
theorem private_zone (a : A) (i : Nat) (hi : i<a.cost) : zone (privatePhase a.idx i) = .active a := by
  have checks : ∀ a ∈ ariths, ∀ i ∈ List.range a.cost, zone (privatePhase a.idx i) = .active a := by decide
  exact checks a (by cases a <;> decide) i (List.mem_range.mpr hi)

theorem scanFacts {d : Nat} (h : d ∈ [1,2,3]) : zone (scan d)=.scanner d ∧ scan d<totalPhaseCount ∧ 0<d := by
  have checks : ∀ i ∈ [1,2,3], zone (scan i)=.scanner i ∧ scan i<totalPhaseCount ∧ 0 < i := by decide
  exact checks d h

theorem nonempty {x : Atom} (h : Admitted x) :
    ∃ l tail, x.word=l::tail ∧ l.sourcePhase=x.src ∧ ReservedDigit l.digit := by
  cases h with
  | localOp a hl =>
    refine ⟨_, [], rfl, rfl, ?_⟩
    exact (AllocationProperties.listedLetter_guard
      (AllocationProperties.edgeLetter_listed (indexed a) (retain_sub (supported a) hl))).2.2
  | turn h =>
    rename_i d
    have pos : 0 < d*stride := Nat.mul_pos (scanFacts h).2.2 (by decide)
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
    simp [Atom.word, Atom.src, hk, List.replicate_succ, letter, ReservedDigit]
  | jump he hj =>
    rename_i e j
    cases z : exitZeros e.source j <;>
      simp [Atom.word, Atom.src, z, List.replicate_succ, letter, ReservedDigit]
  | entry h => exact ⟨_,[],rfl,rfl,by simp [letter,ReservedDigit]⟩
  | back a => exact ⟨_,[],rfl,rfl,by simp [letter,ReservedDigit]⟩
  | growStart | growLoop | growEnd => exact ⟨_,[],rfl,rfl,by simp [letter,ReservedDigit]⟩

theorem head_zone {q z n : Nat} {x : Atom} {w : List Atom} (hq : q<totalPhaseCount)
    (ok : Admitted x) (safe : AllStatesLocal codingPrime (expand (x::w)) (point q z n)) :
    zone q=x.zone := by
  obtain ⟨l,tail,hw,hs,hd⟩ := nonempty ok
  have s : AllStatesLocal codingPrime (l::(tail++expand w)) (point q z n) := by
    simpa only [expand,List.flatMap_cons,hw,List.cons_append] using safe
  have eq := (match_tag hq (hs ▸ (checked ok).2) hd s).1
  exact (congrArg zone (eq.trans hs)).trans (checked ok).1

end Planar.Network
