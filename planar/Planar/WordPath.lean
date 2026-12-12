import Planar.SmallMachine

/-! Every canonical arithmetic witness follows the directed phase graph. -/

namespace Planar.Splice
open Mortality Mortality.Compiler FixedAllocation Tape
open Planar.Network (A ariths)
set_option maxRecDepth 25000
set_option maxHeartbeats 2500000

/-- Follow a physical word from a given phase; reject a mismatched source. -/
def travel : Block → Nat → Option Nat
  | [],s => some s
  | l::ls,s => if l.sourcePhase=s then travel ls l.targetPhase else none

theorem travel_append (a b : Block) (s : Nat) :
    travel (a++b) s=(travel a s).bind (travel b) := by
  induction a generalizing s with
  | nil => rfl
  | cons l ls ih => by_cases h : l.sourcePhase=s <;> simp [travel,h,ih]

theorem travel_loop (n : Nat) (l : PhysicalTemplate) (s : Nat) (hs : l.sourcePhase=s) (ht : l.targetPhase=s) :
    travel (List.replicate n l) s=some s := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ,travel,hs,ht] using ih

theorem prefix_path (s q t n : Nat) : travel (PrefixGuessModule.prefixWord s q t n) s=some t := by
  unfold PrefixGuessModule.prefixWord
  split
  · simp [travel,PrefixGuessModule.startExit]
  · have loop := travel_loop (n-2) (PrefixGuessModule.privateLoop q) q rfl rfl
    simp [travel,PrefixGuessModule.startContinue,PrefixGuessModule.prefixTail,
      travel_append,loop,PrefixGuessModule.privateExit]

theorem join {s t u : Nat} {a b : Block} (ha : travel a s=some t) (hb : travel b t=some u) :
    travel (a++b) s=some u := by rw [travel_append,ha];exact hb

theorem one (e : PhysicalTemplate) : travel [e] e.sourcePhase=some e.targetPhase := by simp [travel]

theorem loops (l : PhysicalTemplate) (n : Nat) (h : l.targetPhase=l.sourcePhase) :
    travel (List.replicate n l) l.sourcePhase=some l.sourcePhase := travel_loop _ _ _ rfl h

theorem canonical_path (a : A) (x y : Nat) :
    travel (FixedForward.edgeWord a.idx a.edge x y) a.input=some a.output := by
  cases a with
  | half =>
    have he : A.half.edge.instruction=.divideTwoOdd := by decide
    simp only [FixedForward.edgeWord,
      he,
      A.input,
      A.output,
      OddHalvingModule.oddHalvingWord,
      OddHalvingModule.firstScanWord,
      OddHalvingModule.secondScanWord,
      OddHalvingModule.validatorWord]
    repeat first | (with_reducible apply join) | exact one _ | exact loops _ _ rfl | exact prefix_path _ _ _ _
  | third =>
    have he : A.third.edge.instruction=.divideThreeTwo := by decide
    simp only [FixedForward.edgeWord,
      he,
      A.input,
      A.output,
      TernaryDivisionModule.ternaryDivisionWord,
      TernaryDivisionModule.linkedFrontWord,
      TernaryDivisionModule.linkedValidatorWord,
      TernaryDivisionModule.regenerationWord,
      TernaryFrontModule.plainScanWord,
      TernaryFrontModule.thirdScanWord]
    repeat first | (with_reducible apply join) | exact one _ | exact loops _ _ rfl | exact prefix_path _ _ _ _
  | two =>
    have he : A.two.edge.instruction=.contractTwo := by decide
    simp only [FixedForward.edgeWord,
      he,
      A.input,
      A.output,
      ContractionModules.twoWord,
      ValidatedFivefoldFrontModule.doubleWord,
      FivefoldFrontModule.acceptedWord,
      FivefoldFrontModule.fifthScanWord,
      FivefoldFrontModule.markerTwoWord,
      TernaryFrontModule.plainScanWord,
      TwoProjectionModule.acceptedWord,
      TwoProjectionModule.firstScanWord,
      TwoProjectionModule.guessWord,
      TwoProjectionModule.negativeWord,
      TwoProjectionModule.validatorWord,
      MutatingScan.word,List.map_replicate]
    repeat first | (with_reducible apply join) | exact one _ | exact loops _ _ rfl | exact prefix_path _ _ _ _
  | three =>
    have he : A.three.edge.instruction=.contractThree := by decide
    simp only [FixedForward.edgeWord,
      he,
      A.input,
      A.output,
      ContractionModules.threeWord,
      ValidatedFivefoldFrontModule.singleWord,
      FivefoldFrontModule.acceptedWord,
      FivefoldFrontModule.fifthScanWord,
      FivefoldFrontModule.markerTwoWord,
      TernaryFrontModule.plainScanWord,
      RightSubtractionModule.subtractionWord,
      ThreeProjectionModule.acceptedWord,
      ThreeProjectionModule.sourceWord,
      ThreeProjectionModule.guessWord,
      ThreeProjectionModule.negativeWord,
      ThreeProjectionModule.validatorWord,
      MutatingScan.word,List.map_replicate]
    repeat first | (with_reducible apply join) | exact one _ | exact loops _ _ rfl | exact prefix_path _ _ _ _

end Planar.Splice
