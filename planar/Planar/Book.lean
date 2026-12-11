import Planar.Seed
import Planar.Prune
import Mortality.Main

/-! A macro is an actual word of the audited compiler. Arbitrary products of
macros therefore inherit its converse, not just its intended executions. -/

namespace Planar
open Mortality Mortality.Compiler Mortality.OneCounter
open FixedAllocation FixedForward

/-- A word of physical templates, in application order. -/
abbrev Block := List PhysicalTemplate

/-- An instruction word factors literally over the given dictionary. -/
def Spells (book : List Block) (word : Block) : Prop :=
  ∃ blocks, WordOver book blocks ∧ blocks.flatten = word

/-- Regard each retained template as a one-letter block. -/
def singletons (xs : Block) : List Block := xs.map fun x => [x]

theorem spells_singletons {xs w : Block} (h : WordOver xs w) : Spells (singletons xs) w := by
  refine ⟨singletons w, ?_, by induction w with | nil => rfl | cons x w ih => exact congrArg (x :: ·) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))⟩
  exact List.map_subset _ h

/-- The integer product implementing a block. -/
def blockMatrix (b : Block) := intMatrixWordProduct (b.map (PhysicalTemplate.matrix codingPrime))

/-- The rational projective action of one template at the coding prime. -/
def interpret (t : PhysicalTemplate) := (t.matrix codingPrime).cast

theorem block_cast (b : Block) :
    (blockMatrix b).cast = matrixWordProduct (b.map interpret) := by
  rw [blockMatrix, cast_intMatrixWordProduct, List.map_map]
  rfl

theorem block_nonsingular (w : Block) : (blockMatrix w).Nonsingular := by
  have inv : (matrixWordProduct (w.map interpret)).Nonsingular := by
    refine matrixWordProduct_nonsingular (alphabet := w.map interpret) ?_ (fun _ h => h)
    intro m hm
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hm
    exact t.matrix_nonsingular (by decide : 0 < codingPrime)
  intro hz
  apply inv
  rw [← block_cast, ← IntMatrix2.cast_det]
  exact_mod_cast hz

private theorem expand_product (blocks : List Block) :
    matrixWordProduct (blocks.map fun b => (blockMatrix b).cast) =
      matrixWordProduct (blocks.flatten.map interpret) := by
  induction blocks with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, List.flatten_cons, List.map_append, matrixWordProduct_cons,
      matrixWordProduct_append]
    rw [ih, block_cast]


/-- A per-edge dictionary that emits only old letters and spells every guarded instruction. -/
structure Book where
  /-- The macro words assigned to an indexed program edge. -/
  entries : Nat → Edge Nat → List Block
  safe {i : Nat} {e : Edge Nat} : SupportedInstruction e.instruction →
    ∀ b ∈ entries i e, WordOver (edgeAlphabet i e) b
  complete (i : Nat) (e : Edge Nat) (x y : Nat) : SupportedInstruction e.instruction →
    e.instruction.evaluate x = some y → 4 ≤ x → 4 ≤ y → Spells (entries i e) (edgeWord i e x y)

/-- The singleton dictionary for the positive-counter construction. -/
def pruned : Book where
  entries i e := singletons (retained i e)
  safe h b hb := by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
    intro u hu
    obtain rfl : u = t := by simpa using hu
    exact retain_sub h ht
  complete i e x y h ev hx hy := spells_singletons (retain_complete i e x y h ev hx hy)

/-- Concatenate the dictionaries of the fixed program in allocation order. -/
def Book.blocks (b : Book) := fixedProgram.edges.zipIdx.flatMap fun p => b.entries p.2 p.1

/-- The fixed nonsingular generators, before any duplicate removal. -/
def Book.matrices (b : Book) := b.blocks.map blockMatrix

private theorem Book.safe_block {b : Book} {block : Block} (h : block ∈ b.blocks) :
    WordOver listedTemplates block := by
  obtain ⟨⟨e,i⟩, hi, hb⟩ := List.mem_flatMap.mp h
  have he : e ∈ fixedProgram.edges := by
    have hm := List.mem_map_of_mem (f := Prod.fst) hi
    simpa using hm
  intro t ht
  exact List.mem_flatMap.mpr ⟨(e,i), hi, b.safe (fixedEdge_supported he) _ hb t ht⟩

private theorem cast_mem {t : PhysicalTemplate} (ht : t ∈ listedTemplates) :
    interpret t ∈ listedMatrices.map IntMatrix2.cast :=
  List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨t, ht, rfl⟩, rfl⟩

theorem Book.nonsingular (b : Book) : ∀ m ∈ b.matrices, m.Nonsingular := by
  rintro m hm hz
  obtain ⟨blk, hb, rfl⟩ := List.mem_map.mp hm
  have good (t) (ht : t ∈ blk) := listedMatrices_nonsingular _
    (List.mem_map.mpr ⟨t, b.safe_block hb t ht, rfl⟩)
  have invertible : (matrixWordProduct (blk.map interpret)).Nonsingular := by
    refine matrixWordProduct_nonsingular (alphabet := blk.map interpret) ?_ (fun _ h => h)
    intro m hm
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
    exact IntMatrix2.cast_nonsingular (good t ht)
  apply invertible
  rw [← block_cast, ← IntMatrix2.cast_det]
  exact_mod_cast hz

private theorem expand_word (b : Book) {w : List Matrix2}
    (h : WordOver (b.matrices.map IntMatrix2.cast) w) :
    ∃ bs, WordOver b.blocks bs ∧ w = bs.map fun k => (blockMatrix k).cast := by
  induction w with
  | nil => exact ⟨[], wordOver_nil _, rfl⟩
  | cons x xs ih =>
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp (h x (by simp))
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
    obtain ⟨ks, hs, rfl⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    exact ⟨k :: ks, wordOver_cons hk hs, rfl⟩

private theorem Book.lift_run (b : Book) {s t : Vec2}
    (h : ProjectivelyReachable (b.matrices.map IntMatrix2.cast) s t) :
    ProjectivelyReachable (listedMatrices.map IntMatrix2.cast) s t := by
  obtain ⟨w, hw, path⟩ := h
  obtain ⟨bs, hb, rfl⟩ := expand_word b hw
  refine ⟨_, ?_, expand_product bs ▸ path⟩
  intro m hm
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hm
  obtain ⟨k, hk, hl⟩ := List.mem_flatten.mp hl
  exact cast_mem (b.safe_block (hb k hk) l hl)

private theorem Book.compile_step (b : Book) {s t : Configuration Nat} (step : Guarded s t) :
    ∃ bs, WordOver b.blocks bs ∧ SameLine (physicalWordAction codingPrime bs.flatten
      (encodedConfiguration s)) (encodedConfiguration t) := by
  obtain ⟨⟨e, he, hs, ht, ev⟩, lo, hi⟩ := step
  obtain ⟨i, idx⟩ := exists_indexed_edge he
  have ok := fixedEdge_supported he
  obtain ⟨bs, over, expansion⟩ := b.complete i e _ _ ok ev lo hi
  refine ⟨bs, fun k hk => List.mem_flatMap.mpr ⟨(e,i), idx, over k hk⟩, ?_⟩
  rw [expansion]
  simpa only [encodedConfiguration, hs, ht] using edgeWord_correct i e _ _ ok ev

private theorem Book.compile_run (b : Book) {s t : Configuration Nat} (r : Reaches Guarded s t) :
    ∃ bs, WordOver b.blocks bs ∧ SameLine (physicalWordAction codingPrime bs.flatten
      (encodedConfiguration s)) (encodedConfiguration t) := by
  induction r with
  | refl => exact ⟨[], wordOver_nil _, SameLine.refl _⟩
  | tail path step ih =>
    obtain ⟨xs, hx, px⟩ := ih
    obtain ⟨ys, hy, py⟩ := b.compile_step step
    exact ⟨xs ++ ys, wordOver_append hx hy, by simpa using
        (physicalWordAction_append_sameLine codingPrime xs.flatten ys.flatten px py)⟩

/-- Rank-one matrix with fixed image at the halt boundary and kernel at the input boundary. -/
def separator (n : Nat) := integerRankOneMatrix
  (Main.integerEncodedConfiguration halt) (Main.integerEncodedConfiguration (initial n))

theorem Book.mortal_iff (b : Book) (n : Nat) :
    IntegerMortal (separator n :: b.matrices) ↔ SourceMachine.U2Halts n := by
  rw [separator, one_integer_rankOne_mortality_iff _ _ _ b.nonsingular
    (Main.integerEncodedConfiguration_nonzero _) (Main.integerEncodedConfiguration_nonzero _),
    ← SourceMachine.quotientHalts_iff_u2Halts]
  change ProjectivelyReachable _ _ _ ↔ _
  rw [← Main.projectivelyReachable_congr (Main.encodedConfiguration_sameLine_integer halt)
    (Main.encodedConfiguration_sameLine_integer (initial n))]
  constructor
  · intro reachable
    exact seeded_sound (GlobalConverse.projectivelyReachable_implies_fixedRun
      (show halt.state ∈ SourceMachine.quotientStates by decide)
      (show (initial n).state ∈ SourceMachine.quotientStates by change 1 ∈ _; decide)
      (b.lift_run reachable))
  · intro halts
    obtain ⟨bs, hb, path⟩ := b.compile_run (seeded_complete halts)
    refine ⟨bs.map (fun k => (blockMatrix k).cast), ?_, ?_⟩
    ·
      exact fun m hm => by
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
        exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨k, hb k hk, rfl⟩, rfl⟩
    · rw [expand_product]
      exact (physicalWordAction_eq_product codingPrime bs.flatten _ ▸ path)

end Planar
