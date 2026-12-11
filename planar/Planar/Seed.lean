import Mortality.OneCounter.FixedEdges

/-! Starting the clock at one keeps every simulation counter at least four. -/

namespace Planar
open Mortality.OneCounter
open Mortality

/-- Input boundary with one factor of five already on the clock. -/
def initial (input : Nat) := encodeSource (SourceMachine.initialConfiguration input) 1

/-- Cleanup stops at counter four. -/
def halt : Configuration Nat := ⟨278, 4⟩

/-- A reversed program step whose two boundary counters are at least four. -/
def Guarded (before after : Configuration Nat) : Prop :=
  Step fixedProgram before after ∧ 4 ≤ before.counter ∧ 4 ≤ after.counter

private theorem simulation_grows {a b : Configuration Nat} (h : ForwardSimulationStep a b) :
    a.counter ≤ b.counter := by
  unfold ForwardSimulationStep at h
  split at h <;> simp only [Instruction.evaluate, List.contains_cons,
    List.contains_nil, Bool.or_false, Nat.reduceEqDiff] at h <;> grind

private theorem simulation_above {a b : Configuration Nat} (ha : 4 ≤ a.counter)
    (r : Reaches ForwardSimulationStep a b) :
    Reaches (Reaches.converse Guarded) a b ∧ 4 ≤ b.counter := by
  induction r with
  | refl => exact ⟨.refl _, ha⟩
  | tail path edge ih =>
    have hb := Nat.le_trans ih.2 (simulation_grows edge)
    exact ⟨.tail ih.1 ⟨(fixedProgram_step_iff _ _).2 (.inl edge), hb, ih.2⟩, hb⟩

private theorem cleanup (n : Nat) :
    Reaches (Reaches.converse Guarded) ⟨278, 4 + n⟩ halt := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    have step : CleanupStep ⟨278, 4 + (n + 1)⟩ ⟨278, 4 + n⟩ := ⟨rfl, rfl, rfl⟩
    exact (Reaches.single (step := Reaches.converse Guarded)
      ⟨(fixedProgram_step_iff _ _).2 (.inr step), by dsimp; omega, by dsimp; omega⟩).trans ih

theorem seeded_complete {input : Nat} (halts : SourceMachine.QuotientHalts input) :
    Reaches Guarded halt (initial input) := by
  obtain ⟨u, v, run⟩ := halts
  obtain ⟨t, sim⟩ := quotientRun_to_forwardSimulation run 1
  have hp := primeClock_pos input 0 0
  have lower : 4 ≤ (initial input).counter := by
    simp [initial, encodeSource, SourceMachine.initialConfiguration, primeCode, primeClock] at *
    omega
  obtain ⟨above, finish⟩ := simulation_above lower sim
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le finish
  have stop : encodeSource (SourceMachine.haltConfiguration u v) t = ⟨278, 4 + n⟩ :=
    congrArg (fun k => (⟨278, k⟩ : Configuration Nat)) hn
  exact ((above.trans (stop.symm ▸ cleanup n)).reverse : Reaches Guarded halt (initial input))

theorem seeded_sound {input : Nat} (run : Reaches (Step fixedProgram) halt (initial input)) :
    SourceMachine.QuotientHalts input := by
  have backwards := (run.mono fun e => (fixedProgram_step_iff _ _).1 e).reverse
  rcases forwardRun_classification 1 backwards with ⟨s, t, r, hs⟩ | ⟨u, v, r, _⟩
  · have hstate : s.state = 278 := congrArg Configuration.state hs.symm
    have eq : s = SourceMachine.haltConfiguration s.counterZero s.counterOne := by
      cases s; exact congrArg (fun q => SourceMachine.Configuration.mk q _ _) hstate
    exact ⟨s.counterZero, s.counterOne, eq ▸ r⟩
  · exact ⟨u, v, r⟩

end Planar
