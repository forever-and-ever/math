import Mortality.Compiler.FixedForward
import Mathlib.Tactic.Tauto

/-! Remove the direct exit from every positive-length prefix guess. -/

namespace Planar
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
open Mortality Mortality.OneCounter Mortality.Compiler
open FixedAllocation FixedForward
open PrefixGuessModule

/-- Discard the direct exit between the first letter and the private scan. -/
def omitSecond {α : Type} : List α → List α
  | a :: _ :: rest => a :: rest
  | xs => xs

open CongruenceModule in
/-- Cyclic zero deletions and permitted marker exits; no direct boundary exit. -/
def residueTail (target modulus : Nat) (phase : Nat → Nat) (allowed : List Nat) :=
  (List.range modulus).map (fun i => loopZero modulus i phase) ++
    allowed.map (fun i => exitMarker target i phase)

/-- Letters used by successful executions above the counter floor. -/
def retained (i : Nat) (e : Edge Nat) : List PhysicalTemplate :=
  match e.instruction with
  | .congruenceTest d a => CongruenceModule.entryZero (boundaryPhase e.source) d (privatePhase i) ::
      residueTail (boundaryPhase e.target) d (privatePhase i) a
  | _ => omitSecond (edgeAlphabet i e)

theorem retain_sub {i : Nat} {e : Edge Nat} (h : SupportedInstruction e.instruction) :
    retained i e ⊆ edgeAlphabet i e := by
  generalize he : e.instruction = op at h
  have omission (xs : List PhysicalTemplate) : omitSecond xs ⊆ xs := by
    match xs with
    | [] | [_] => exact fun _ h => h
    | _ :: _ :: _ => intro x hx; rcases List.mem_cons.mp hx with rfl | hm <;> simp [*]
  cases h <;> first
    | simpa only [retained, he] using omission (edgeAlphabet i e)
    | simp [retained, he, edgeAlphabet, CongruenceModule.congruenceAlphabet, residueTail]

private theorem graft {α : Type} {a : α} {m n x y : List α}
    (left : WordOver (a :: m) x) (right : WordOver n y) :
    WordOver ((a :: m) ++ n) (x ++ y) := by
  intro l hl
  rcases List.mem_append.mp hl with h | h
  · have hm := left l h
    simpa [List.mem_cons, List.mem_append, or_assoc] using
      (show l = a ∨ l ∈ m ∨ l ∈ n from (List.mem_cons.mp hm).imp_right Or.inl)
  · exact List.mem_append_right _ (right l h)

private theorem longPrefix {s p h k : Nat} (long : k ≠ 1) :
    WordOver (omitSecond (prefixAlphabet s p h)) (prefixWord s p h k) := by
  intro l hl
  simp [prefixWord, long, prefixTail, List.mem_replicate] at hl
  rcases hl with rfl | ⟨_, rfl⟩ | rfl <;> simp [omitSecond, prefixAlphabet]

open OddHalvingModule TernaryFrontModule TernaryDivisionModule FivefoldFrontModule
open ValidatedFivefoldFrontModule ContractionModules

private theorem half (s t g a b v n : Nat) (hn : 0 < n) :
    WordOver (omitSecond (oddHalvingAlphabet s t g a b v)) (oddHalvingWord s t g a b v n) := by
  rw [oddHalvingWord, List.append_assoc, List.append_assoc]
  refine graft (longPrefix (by omega)) ?_
  intro l hl
  simp [firstScanWord, secondScanWord, OddHalvingModule.validatorWord, List.mem_replicate] at hl
  simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto

private theorem third (s t g a b c v h n : Nat) :
    WordOver (omitSecond (ternaryDivisionAlphabet s t g a b c v h))
      (ternaryDivisionWord s t g a b c v h n) := by
  simp only [ternaryDivisionWord, linkedFrontWord, List.append_assoc]
  refine graft (longPrefix (by omega)) ?_
  intro l hl
  simp [plainScanWord, thirdScanWord, linkedValidatorWord, regenerationWord, List.mem_replicate] at hl
  simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto

private theorem fifth (s t g a b c d e v n : Nat) :
    WordOver (omitSecond (FivefoldFrontModule.alphabet s t g a b c d e v))
      (FivefoldFrontModule.acceptedWord s t g a b c d e v n) := by
  simp only [FivefoldFrontModule.acceptedWord, List.append_assoc]
  refine graft (longPrefix (by omega)) ?_
  intro l hl
  simp [plainScanWord, fifthScanWord, markerTwoWord, List.mem_replicate] at hl
  simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto

open CongruenceModule in
private theorem residue {t d k n : Nat} {p : Nat → Nat} {a : List Nat}
    (hd : 0 < d) (ok : (k + n) % d ∈ a) :
    WordOver (residueTail t d p a) (scanTail t d k n p) := by
  induction n generalizing k with
  | zero =>
    intro l hl
    obtain rfl : l = exitMarker t (k % d) p := by simpa [scanTail] using hl
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_, by simpa using ok, rfl⟩)
  | succ n ih =>
    refine wordOver_cons (List.mem_append_left _ (List.mem_map.mpr
      ⟨_, List.mem_range.mpr (Nat.mod_lt _ hd), rfl⟩)) ?_
    exact ih (k := k + 1) (by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ok)

open CongruenceModule in
private theorem test {s t d n : Nat} {p : Nat → Nat} {a : List Nat}
    (hd : 0 < d) (hn : n ≠ 0) (ok : n % d ∈ a) :
    WordOver (entryZero s d p :: residueTail t d p a) (congruenceWord s t d n p) := by
  rw [congruenceWord, if_neg hn]
  refine wordOver_cons (by simp) (fun l h => List.mem_cons_of_mem _ ?_)
  exact residue hd (by simpa [show 1 + (n - 1) = n by omega] using ok) l h

theorem retain_complete (i : Nat) (e : Edge Nat) (x y : Nat)
    (supported : SupportedInstruction e.instruction) (ev : e.instruction.evaluate x = some y)
    (hx : 4 ≤ x) (hy : 4 ≤ y) :
    WordOver (retained i e) (edgeWord i e x y) := by
  generalize he : e.instruction = op at supported ev
  cases supported with
  | increment =>
    intro l hl
    simp [edgeWord, he, IncrementModule.incrementWord, show x ≠ 0 by omega,
      IncrementModule.incrementTail, List.mem_replicate] at hl
    simp [retained, edgeAlphabet, he, IncrementModule.incrementAlphabet, omitSecond]
    grind
  | testTwo =>
    simp [Instruction.evaluate] at ev
    simpa [retained, edgeWord, he] using test (by decide : 0 < 2) (by omega : x ≠ 0)
      (show x % 2 ∈ [0] by simpa using ev.1)
  | testThree =>
    simp [Instruction.evaluate] at ev
    simpa [retained, edgeWord, he] using test (by decide : 0 < 3) (by omega : x ≠ 0)
      (show x % 3 ∈ [0, 1] by simpa using ev.1)
  | divideTwo => simpa [retained, edgeWord, edgeAlphabet, he] using half _ _ _ _ _ _ y (by omega)
  | divideThree => simpa [retained, edgeWord, edgeAlphabet, he] using third _ _ _ _ _ _ _ _ y
  | contractTwo =>
    simp only [retained, edgeWord, he, edgeAlphabet, twoWord, twoAlphabet, doubleAlphabet, doubleWord]
    rw [List.append_assoc (FivefoldFrontModule.acceptedWord _ _ _ _ _ _ _ _ _ _) (plainScanWord _ _ _) (fifthScanWord _ _ _)]
    refine graft (graft (fifth _ _ _ _ _ _ _ _ _ _) ?_) (TwoProjectionModule.acceptedWord_wordOver _ _ _ _ _ _ _)
    intro l hl
    simp [plainScanWord, fifthScanWord, List.mem_replicate] at hl
    simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto
  | contractThree =>
    simp only [retained, edgeWord, he, edgeAlphabet, threeWord, threeAlphabet, singleAlphabet, singleWord]
    exact graft (graft (fifth _ _ _ _ _ _ _ _ _ _) (RightSubtractionModule.subtractionWord_wordOver _ _ _))
      (ThreeProjectionModule.acceptedWord_wordOver _ _ _ _ _ _ _ _ _)

end Planar
