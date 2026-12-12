import Planar.Tape

namespace Planar.Network
open Mortality Mortality.Compiler Mortality.PeriodicCode Planar.Tape
open FixedAllocation

/-- Apply a physical word at the coding prime. -/
abbrev play := physicalWordAction codingPrime

theorem length_injective {q n m : Nat} (same : SameLine (point q n n) (point q m m)) : n=m := by
  have eq := GlobalConverse.sameLine_affine_iff.mp
    (((canonical q n).symm.trans same).trans (canonical q m))
  exact unaryCode_injective codingPrime codingPrime_isPrime.1 (by simpa [phaseAffine] using eq)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
open Mortality.OneCounter in
theorem program_bounds {e : Edge Nat} (h : e ∈ fixedProgram.edges) :
    e.source ≤ 278 ∧ e.target ≤ 278 ∧ (e.instruction = .increment → e.source=e.target) := by
  have checks : fixedProgram.edges.all (fun e => decide (e.source ≤ 278 ∧ e.target ≤ 278 ∧
    (e.instruction = .increment → e.source=e.target))) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp checks e h)

/-- Projective run whose intermediate points remain integral at the coding prime. -/
structure Live (w : Block) (s t : Vec2) : Prop where
  inside : AllStatesLocal codingPrime w s
  action : SameLine (play w s) t

theorem Live.prefix {b r : Block} {s t : Vec2} (h : Live (b++r) s t) :
    AllStatesLocal codingPrime b s := by simpa using h.inside.take b.length

theorem Live.rest {b r : Block} {s m t : Vec2} (h : Live (b++r) s t)
    (hm : SameLine (play b s) m) (nz : m.Nonzero) : Live r m t := by
  have actual := h.inside.drop b.length
  simp only [List.drop_left, List.take_left] at actual
  exact ⟨actual.of_sameLine (by decide) nz hm.symm,
    (physicalWordAction_preserves_sameLine codingPrime r hm).symm.trans
      (by simpa [play, physicalWordAction_append] using h.action)⟩

theorem start_tag {l : PhysicalTemplate} {r : Block} {v : Vec2} (hr : ReservedDigit l.digit)
    (safe : AllStatesLocal codingPrime (l::r) v) : InPhaseAt codingPrime l.sourcePhase l.digit v :=
  physicalLetter_input_inPhaseAt codingPrime_isPrime hr safe.1 safe.2.start

theorem match_tag {q z n : Nat} {l : PhysicalTemplate} {r : Block}
    (hq : q < totalPhaseCount) (hs : l.sourcePhase < totalPhaseCount) (hd : ReservedDigit l.digit)
    (safe : AllStatesLocal codingPrime (l::r) (point q z n)) :
    q=l.sourcePhase ∧ digit z=l.digit :=
  (tagged q z n).unique codingPrime_isPrime codingPrime_phase_bound hq hs (start_tag hd safe) (.refl _)

theorem point_nz (q z n : Nat) : (point q z n).Nonzero := (tagged q z n).local.1

private theorem countdown {q : Nat} (hq : q < totalPhaseCount) (f : Nat → Vec2)
    (tag : ∀ z, InPhaseAt codingPrime q (digit z) (f z))
    (l : PhysicalTemplate) (src : l.sourcePhase=q) (dig : l.digit=0)
    (next : ∀ z, SameLine (l.act codingPrime (f (z+1))) (f z)) (z k : Nat) :
    (k ≤ z → SameLine (play (List.replicate k l) (f z)) (f (z-k))) ∧
    (AllStatesLocal codingPrime (List.replicate k l) (f z) → k ≤ z) := by
  induction k generalizing z with
  | zero => exact ⟨fun _ => SameLine.refl _, fun _ => Nat.zero_le _⟩
  | succ k ih =>
    rw [List.replicate_succ]
    cases z with
    | zero =>
      refine ⟨by omega, fun h => ?_⟩
      have impossible := (tag 0).unique codingPrime_isPrime codingPrime_phase_bound hq
        (src ▸ hq) (start_tag (dig ▸ (by simp [ReservedDigit] : ReservedDigit (0:Int))) h) (SameLine.refl _)
      simp [digit, dig] at impossible
    | succ z =>
      constructor
      · intro hk
        rw [show z+1-(k+1)=z-k by omega]
        exact physicalWordAction_cons_sameLine _ _ _ (next z) ((ih z).1 (by omega))
      · intro h
        have tail := h.2.of_sameLine (by decide : 0 < codingPrime) (tag z).local.1 (next z).symm
        exact Nat.succ_le_succ ((ih z).2 tail)

theorem zeros (q z n k : Nat) (hq : q < totalPhaseCount) :
    (k ≤ z → SameLine (play (List.replicate k (letter q q 0 0 0)) (point q z n)) (point q (z-k) n)) ∧
    (AllStatesLocal codingPrime (List.replicate k (letter q q 0 0 0)) (point q z n) → k ≤ z) :=
  countdown hq (point q · n) (fun z => tagged q z n) _ rfl rfl (fun z => zero q q z n) z k

theorem shifts (q n k : Nat) (hq : q < totalPhaseCount) :
    (k ≤ n → SameLine (play (List.replicate k (letter q q 0 1 (-1))) (point q n n))
      (point q (n-k) (n-k))) ∧
    (AllStatesLocal codingPrime (List.replicate k (letter q q 0 1 (-1))) (point q n n) → k ≤ n) :=
  countdown hq (fun z => point q z z) (fun z => tagged q z z) _ rfl rfl (shrink q q) n k

end Planar.Network
