import Planar.Book

/-! A residue scan is a path around a directed cycle. Store its entire turn as
one matrix, with one exit block per admissible final residue. -/

namespace Planar
open Mortality Mortality.Compiler Mortality.OneCounter
open FixedAllocation FixedForward CongruenceModule

private def turns (d : Nat) (p : Nat → Nat) (k : Nat) : Nat → Block
  | 0 => []
  | n + 1 => loopZero d (k % d) p :: turns d p (k+1) n

private theorem scan_split (t d k a b : Nat) (p : Nat → Nat) :
    scanTail t d k (a+b) p = turns d p k a ++ scanTail t d (k+a) b p := by
  induction a generalizing k with
  | zero => simp [turns]
  | succ a ih =>
    rw [Nat.succ_add, scanTail, turns, ih, List.cons_append]
    rw [show k+1+a=k+(a+1) by omega]

private theorem scan_period (t d k n : Nat) (p : Nat → Nat) :
    scanTail t d (k+d) n p = scanTail t d k n p := by
  induction n generalizing k with
  | zero => simp [scanTail]
  | succ n ih => simp only [scanTail, Nat.add_mod_right]; rw [show k+d+1=k+1+d by omega, ih]

private def exitResidues (d : Nat) (a : List Nat) :=
  (List.range d).filter fun r => (1+r) % d ∈ a

private def scanBook (s t d : Nat) (a : List Nat) (p : Nat → Nat) : List Block :=
  [entryZero s d p] :: turns d p 1 d ::
    (exitResidues d a).map fun r => scanTail t d 1 r p

private theorem turns_safe (s t d k n : Nat) (p : Nat → Nat) (a : List Nat) (hd : 0 < d) :
    WordOver (congruenceAlphabet s t d p a) (turns d p k n) := by
  induction n generalizing k with
  | zero => exact wordOver_nil _
  | succ n ih =>
    exact wordOver_cons (loopZero_mem p a (Nat.mod_lt _ hd)) (ih (k+1))

private theorem scan_safe (s t d : Nat) (a : List Nat) (p : Nat → Nat) (hd : 0 < d)
    (k : Block) (hk : k ∈ scanBook s t d a p) : WordOver (congruenceAlphabet s t d p a) k := by
  rcases List.mem_cons.mp hk with rfl | hs
  · intro x hx
    obtain rfl : x = entryZero s d p := by simpa using hx
    exact List.mem_cons_self
  rcases List.mem_cons.mp hs with rfl | he
  · exact turns_safe _ _ _ _ _ _ _ hd
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact scanTail_wordOver _ hd (of_decide_eq_true (List.mem_filter.mp hr).2)

private theorem pack_tail (t d q r : Nat) (p : Nat → Nat) :
    (List.replicate q (turns d p 1 d) ++ [scanTail t d 1 r p]).flatten =
      scanTail t d 1 (q*d+r) p := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, show q*d+d+r=d+(q*d+r) by omega, scan_split, scan_period,
      List.replicate_succ, List.cons_append, List.flatten_cons, ih]

private theorem scan_spells (s t d n : Nat) (a : List Nat) (p : Nat → Nat)
    (hd : 0 < d) (hn : 0 < n) (ok : n % d ∈ a) :
    Spells (scanBook s t d a p) (congruenceWord s t d n p) := by
  let q := (n-1)/d
  let r := (n-1)%d
  have decomp : q*d+r = n-1 := Nat.div_add_mod' _ _
  have residue : (1+r)%d = n%d := by
    change (1 + (n-1)%d)%d = n%d
    rw [Nat.add_mod_mod, show 1+(n-1)=n by omega]
  have hr : r ∈ exitResidues d a := List.mem_filter.mpr
    ⟨List.mem_range.mpr (Nat.mod_lt _ hd), decide_eq_true (residue ▸ ok)⟩
  refine ⟨[entryZero s d p] :: (List.replicate q (turns d p 1 d) ++ [scanTail t d 1 r p]), ?_, ?_⟩
  · intro k hk
    simp [List.mem_replicate] at hk
    rcases hk with rfl | ⟨_, rfl⟩ | rfl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r, hr, rfl⟩))
  · simp only [List.flatten_cons, List.singleton_append, pack_tail, decomp, congruenceWord, if_neg (Nat.ne_of_gt hn)]

/-- Replace each residue scan by an entry, a full turn, and one block per allowed exit. -/
def cycles : Book where
  entries i e := match e.instruction with
    | .congruenceTest d a => scanBook (boundaryPhase e.source) (boundaryPhase e.target) d a (privatePhase i)
    | _ => pruned.entries i e
  safe {i e} h b hb := by
    generalize he : e.instruction = op at h
    cases h <;> first
      | exact pruned.safe (he ▸ (by constructor)) b (by simpa only [he] using hb)
      | simpa only [edgeAlphabet, he] using scan_safe _ _ _ _ _ (by decide) b (by simpa only [he] using hb)
  complete i e x y h ev hx hy := by
    generalize he : e.instruction = op at h ev
    cases h <;> first
      | simpa only [he] using pruned.complete i e x y (he ▸ (by constructor)) (he ▸ ev) hx hy
      | simp [Instruction.evaluate] at ev
        simpa only [he, edgeWord] using scan_spells (boundaryPhase e.source) (boundaryPhase e.target) _ x _
          (privatePhase i) (by decide) (by omega) (by simpa using ev.1)

end Planar
