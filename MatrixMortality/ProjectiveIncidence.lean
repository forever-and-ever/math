import MatrixMortality.ProjectiveLine
import MatrixMortality.ReverseEdge

namespace MatrixMortality.ProjectiveIncidence

open scoped Matrix

noncomputable section

/-- The two-dimensional incidence carrier. -/
abbrev Interface := ReverseEdge.Interface

/-- Rational projective source ray. -/
abbrev Point := ProjectiveLine.Point ℚ

/-- Projectivization of a nonzero incidence column. -/
def sourcePoint (vector : Interface → ℚ) : Point :=
  ProjectiveLine.ofPair (vector 0) (vector 1)

/-- Canonical nonzero column spanning the kernel of a nonzero incidence row. -/
def kernelColumn (row : Interface → ℚ) : Interface → ℚ :=
  ![-row 1, row 0]

private def cross (left right : Interface → ℚ) : ℚ :=
  left 0 * right 1 - left 1 * right 0

private theorem kernelColumn_ne_zero {row : Interface → ℚ} (row_ne : row ≠ 0) :
    kernelColumn row ≠ 0 := by
  intro kernel_zero
  apply row_ne
  funext i
  fin_cases i
  · have := congrFun kernel_zero 1
    simpa [kernelColumn] using this
  · have := congrFun kernel_zero 0
    simpa [kernelColumn] using neg_eq_zero.mp this

private theorem sourcePoint_eq_iff_cross_eq_zero
    {left right : Interface → ℚ} (left_ne : left ≠ 0) (right_ne : right ≠ 0) :
    sourcePoint left = sourcePoint right ↔ cross left right = 0 := by
  by_cases left_bottom : left 1 = 0
  · have left_top : left 0 ≠ 0 := by
      intro left_top
      apply left_ne
      funext i
      fin_cases i <;> assumption
    by_cases right_bottom : right 1 = 0
    · simp [sourcePoint, ProjectiveLine.ofPair, cross, left_bottom, right_bottom]
    · simp [sourcePoint, ProjectiveLine.ofPair, cross, left_bottom, right_bottom,
        left_top]
  · by_cases right_bottom : right 1 = 0
    · have right_top : right 0 ≠ 0 := by
        intro right_top
        apply right_ne
        funext i
        fin_cases i <;> assumption
      simp [sourcePoint, ProjectiveLine.ofPair, cross, left_bottom, right_bottom,
        right_top]
    · simp only [sourcePoint, ProjectiveLine.ofPair, left_bottom, right_bottom,
        ↓reduceIte, Option.some.injEq]
      constructor
      · intro quotient_eq
        dsimp [cross]
        field_simp at quotient_eq
        linarith
      · intro cross_zero
        dsimp [cross] at cross_zero
        field_simp
        linarith

private theorem cross_mulVec (matrix : Square Interface ℚ) (left right : Interface → ℚ) :
    cross (matrix *ᵥ left) (matrix *ᵥ right) = matrix.det * cross left right := by
  simp [cross, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
    Matrix.det_fin_two]
  ring

private theorem dotProduct_eq_cross_kernelColumn (row vector : Interface → ℚ) :
    row ⬝ᵥ vector = cross vector (kernelColumn row) := by
  simp [cross, kernelColumn, dotProduct, Fin.sum_univ_succ]
  ring

private theorem image_ne_zero
    {matrix : Square Interface ℚ} (matrix_unit : IsUnit matrix)
    {vector : Interface → ℚ} (vector_ne : vector ≠ 0) :
    matrix *ᵥ vector ≠ 0 := by
  intro image_zero
  apply vector_ne
  apply Matrix.mulVec_injective_iff_isUnit.mpr matrix_unit
  simpa using image_zero

private theorem cut_eq_zero_iff_sourcePoint_eq_image
    {matrix : Square Interface ℚ} (matrix_unit : IsUnit matrix)
    {row vector target : Interface → ℚ}
    (row_ne : row ≠ 0) (vector_ne : vector ≠ 0)
    (action : matrix *ᵥ vector = target) :
    row ⬝ᵥ vector = 0 ↔
      sourcePoint target = sourcePoint (matrix *ᵥ kernelColumn row) := by
  have target_ne : target ≠ 0 := by
    rw [← action]
    exact image_ne_zero matrix_unit vector_ne
  have kernel_ne := kernelColumn_ne_zero row_ne
  have image_kernel_ne := image_ne_zero matrix_unit kernel_ne
  rw [sourcePoint_eq_iff_cross_eq_zero target_ne image_kernel_ne]
  rw [← action, cross_mulVec, dotProduct_eq_cross_kernelColumn]
  constructor
  · intro cut_zero
    rw [cut_zero, mul_zero]
  · intro product_zero
    exact (mul_eq_zero.mp product_zero).resolve_left
      ((Matrix.isUnit_iff_isUnit_det matrix).mp matrix_unit).ne_zero

/-- The two source rays at which one ordered incidence instance violates an exceptional-scalar
condition. `false` is the `alpha` ray and `true` is the `beta` ray. -/
def badSource (G H : Square Interface ℚ) (row : Interface → ℚ) : Bool → Point
  | false => sourcePoint (H *ᵥ kernelColumn row)
  | true => sourcePoint ((H * G⁻¹ * H) *ᵥ kernelColumn row)

/-- Exceptional source set for the ordered incidence pair `(G,H)`. -/
def badSources (G H : Square Interface ℚ) (row : Interface → ℚ) : Finset Point :=
  {badSource G H row false, badSource G H row true}

private theorem sourcePoint_mulVec
    (matrix : Square Interface ℚ) {vector : Interface → ℚ}
    (vector_ne : vector ≠ 0) :
    sourcePoint (matrix *ᵥ vector) =
      ProjectiveLine.act matrix (sourcePoint vector) := by
  have vector_eta : ![vector 0, vector 1] = vector := by
    ext i
    fin_cases i <;> rfl
  have pair_ne : ![vector 0, vector 1] ≠ 0 := by
    rwa [vector_eta]
  simpa only [sourcePoint, vector_eta] using
    (ProjectiveLine.act_ofPair matrix pair_ne).symm

/-- Sources exceptional for both orientations of an unordered incidence pair. -/
def commonBadSources
    (G H : Square Interface ℚ) (row : Interface → ℚ) : Finset Point :=
  badSources G H row ∩ badSources H G row

/-- At most two source rays are exceptional in both orientations. -/
theorem commonBadSources_card_le_two
    (G H : Square Interface ℚ) (row : Interface → ℚ) :
    (commonBadSources G H row).card ≤ 2 := by
  apply (Finset.card_le_card Finset.inter_subset_left).trans
  simpa [badSources] using
    (Finset.card_le_two (a := badSource G H row false)
      (b := badSource G H row true))

/-- The first reverse-compiler scalar vanishes exactly on its first exceptional source ray. -/
theorem alpha_eq_zero_iff_sourcePoint_eq_badSource
    (G H : Square Interface ℚ) (row column : Interface → ℚ)
    (H_unit : IsUnit H) (row_ne : row ≠ 0) (column_ne : column ≠ 0) :
    ReverseEdge.alpha H row column = 0 ↔
      sourcePoint column = badSource G H row false := by
  rw [ReverseEdge.alpha]
  apply cut_eq_zero_iff_sourcePoint_eq_image H_unit row_ne
  · exact image_ne_zero (nonsingInv_isUnit H H_unit) column_ne
  · exact ReverseEdge.mulVec_pulledColumn H column H_unit

private theorem bridgeInverse_mulVec_firstVector
    (G H : Square Interface ℚ) (column : Interface → ℚ)
    (G_unit : IsUnit G) (H_unit : IsUnit H) :
    (H * G⁻¹ * H) *ᵥ ReverseEdge.firstVector G H column = column := by
  calc
    (H * G⁻¹ * H) *ᵥ ReverseEdge.firstVector G H column =
        (H * G⁻¹) *ᵥ (H *ᵥ ReverseEdge.firstVector G H column) :=
      (Matrix.mulVec_mulVec _ (H * G⁻¹) H).symm
    _ = H *ᵥ (G⁻¹ *ᵥ (H *ᵥ ReverseEdge.firstVector G H column)) :=
      (Matrix.mulVec_mulVec _ H G⁻¹).symm
    _ = H *ᵥ (G⁻¹ *ᵥ (G *ᵥ ReverseEdge.pulledColumn H column)) := by
      rw [ReverseEdge.mulVec_firstVector G H column H_unit]
    _ = H *ᵥ ((G⁻¹ * G) *ᵥ ReverseEdge.pulledColumn H column) := by
      exact congrArg (fun vector => H *ᵥ vector)
        (Matrix.mulVec_mulVec _ G⁻¹ G)
    _ = H *ᵥ ReverseEdge.pulledColumn H column := by
      rw [Matrix.nonsing_inv_mul G (G.isUnit_iff_isUnit_det.mp G_unit),
        Matrix.one_mulVec]
    _ = column := ReverseEdge.mulVec_pulledColumn H column H_unit

/-- The second reverse-compiler scalar vanishes exactly on its second exceptional source ray. -/
theorem beta_eq_zero_iff_sourcePoint_eq_badSource
    (G H : Square Interface ℚ) (row column : Interface → ℚ)
    (G_unit : IsUnit G) (H_unit : IsUnit H)
    (row_ne : row ≠ 0) (column_ne : column ≠ 0) :
    ReverseEdge.beta G H row column = 0 ↔
      sourcePoint column = badSource G H row true := by
  rw [ReverseEdge.beta]
  have bridge_unit : IsUnit (H * G⁻¹ * H) :=
    (H_unit.mul (nonsingInv_isUnit G G_unit)).mul H_unit
  apply cut_eq_zero_iff_sourcePoint_eq_image bridge_unit row_ne
  · rw [ReverseEdge.firstVector]
    exact image_ne_zero (nonsingInv_isUnit H H_unit) <|
      image_ne_zero G_unit <|
        image_ne_zero (nonsingInv_isUnit H H_unit) column_ne
  · exact bridgeInverse_mulVec_firstVector G H column G_unit H_unit

/-- An ordered incidence instance is generic exactly off its two exceptional source rays. -/
theorem generic_iff_sourcePoint_not_mem_badSources
    (G H : Square Interface ℚ) (row column : Interface → ℚ)
    (G_unit : IsUnit G) (H_unit : IsUnit H)
    (row_ne : row ≠ 0) (column_ne : column ≠ 0) :
    ReverseEdge.alpha H row column ≠ 0 ∧
        ReverseEdge.beta G H row column ≠ 0 ↔
      sourcePoint column ∉ badSources G H row := by
  rw [badSources, Finset.mem_insert, Finset.mem_singleton]
  have alpha_zero := alpha_eq_zero_iff_sourcePoint_eq_badSource G H row column
    H_unit row_ne column_ne
  have beta_zero := beta_eq_zero_iff_sourcePoint_eq_badSource G H row column
    G_unit H_unit row_ne column_ne
  constructor
  · rintro ⟨alpha_ne, beta_ne⟩ (alpha_bad | beta_bad)
    · exact alpha_ne (alpha_zero.mpr alpha_bad)
    · exact beta_ne (beta_zero.mpr beta_bad)
  · intro neither
    constructor
    · intro alpha_is_zero
      exact neither (Or.inl (alpha_zero.mp alpha_is_zero))
    · intro beta_is_zero
      exact neither (Or.inr (beta_zero.mp beta_is_zero))

/-- Outside the common exceptional set, one of the two generator orientations is generic. -/
theorem generic_or_swapped_of_not_mem_commonBadSources
    (G H : Square Interface ℚ) (row column : Interface → ℚ)
    (G_unit : IsUnit G) (H_unit : IsUnit H)
    (row_ne : row ≠ 0) (column_ne : column ≠ 0)
    (source_good : sourcePoint column ∉ commonBadSources G H row) :
    (ReverseEdge.alpha H row column ≠ 0 ∧
        ReverseEdge.beta G H row column ≠ 0) ∨
      (ReverseEdge.alpha G row column ≠ 0 ∧
        ReverseEdge.beta H G row column ≠ 0) := by
  rw [commonBadSources, Finset.mem_inter] at source_good
  by_cases first_bad : sourcePoint column ∈ badSources G H row
  · right
    apply (generic_iff_sourcePoint_not_mem_badSources H G row column
      H_unit G_unit row_ne column_ne).mpr
    exact fun second_bad => source_good ⟨first_bad, second_bad⟩
  · left
    exact (generic_iff_sourcePoint_not_mem_badSources G H row column
      G_unit H_unit row_ne column_ne).mpr first_bad

private theorem relative_act_first
    (G H : Square Interface ℚ) (row : Interface → ℚ)
    (H_unit : IsUnit H) (row_ne : row ≠ 0) :
    ProjectiveLine.act (G * H⁻¹) (badSource G H row false) =
      badSource H G row false := by
  rw [badSource, badSource,
    sourcePoint_mulVec H (kernelColumn_ne_zero row_ne),
    sourcePoint_mulVec G (kernelColumn_ne_zero row_ne),
    ← ProjectiveLine.act_mul (G * H⁻¹) H H_unit,
    Matrix.mul_assoc, nonsingInv_mul_of_isUnit H H_unit, Matrix.mul_one]

private theorem relative_act_second
    (G H : Square Interface ℚ) (row : Interface → ℚ)
    (G_unit : IsUnit G) (H_unit : IsUnit H) (row_ne : row ≠ 0) :
    ProjectiveLine.act (G * H⁻¹) (badSource G H row true) =
      badSource G H row false := by
  have bridge_unit : IsUnit (H * G⁻¹ * H) :=
    (H_unit.mul (nonsingInv_isUnit G G_unit)).mul H_unit
  rw [badSource, badSource,
    sourcePoint_mulVec (H * G⁻¹ * H) (kernelColumn_ne_zero row_ne),
    sourcePoint_mulVec H (kernelColumn_ne_zero row_ne),
    ← ProjectiveLine.act_mul (G * H⁻¹) (H * G⁻¹ * H) bridge_unit]
  congr 1
  calc
    (G * H⁻¹) * (H * G⁻¹ * H) =
        G * (H⁻¹ * (H * (G⁻¹ * H))) := by
      simp only [Matrix.mul_assoc]
    _ = G * ((H⁻¹ * H) * (G⁻¹ * H)) := by
      rw [Matrix.mul_assoc H⁻¹ H (G⁻¹ * H)]
    _ = G * (G⁻¹ * H) := by
      rw [nonsingInv_mul_of_isUnit H H_unit, Matrix.one_mul]
    _ = (G * G⁻¹) * H := (Matrix.mul_assoc G G⁻¹ H).symm
    _ = H := by rw [mul_nonsingInv_of_isUnit G G_unit, Matrix.one_mul]

private theorem common_eq_badSources_of_card_eq_two
    (G H : Square Interface ℚ) (row : Interface → ℚ)
    (two : (commonBadSources G H row).card = 2) :
    commonBadSources G H row = badSources G H row ∧
      commonBadSources G H row = badSources H G row := by
  have left_card : (badSources G H row).card ≤ 2 := by
    simpa [badSources] using
      (Finset.card_le_two (a := badSource G H row false)
        (b := badSource G H row true))
  have right_card : (badSources H G row).card ≤ 2 := by
    simpa [badSources] using
      (Finset.card_le_two (a := badSource H G row false)
        (b := badSource H G row true))
  constructor
  · apply Finset.eq_of_subset_of_card_le Finset.inter_subset_left
    calc
      (badSources G H row).card ≤ 2 := left_card
      _ = (commonBadSources G H row).card := two.symm
  · apply Finset.eq_of_subset_of_card_le Finset.inter_subset_right
    calc
      (badSources H G row).card ≤ 2 := right_card
      _ = (commonBadSources G H row).card := two.symm

private theorem relative_maps_common
    (G H : Square Interface ℚ) (row : Interface → ℚ)
    (G_unit : IsUnit G) (H_unit : IsUnit H) (row_ne : row ≠ 0)
    (two : (commonBadSources G H row).card = 2) :
    ∀ point ∈ commonBadSources G H row,
      ProjectiveLine.act (G * H⁻¹) point ∈ commonBadSources G H row := by
  intro point point_mem
  have common_eq_left := (common_eq_badSources_of_card_eq_two G H row two).1
  have common_eq_right := (common_eq_badSources_of_card_eq_two G H row two).2
  rw [common_eq_left, badSources, Finset.mem_insert, Finset.mem_singleton] at point_mem
  rcases point_mem with rfl | rfl
  · rw [relative_act_first G H row H_unit row_ne, common_eq_right]
    simp [badSources]
  · rw [relative_act_second G H row G_unit H_unit row_ne, common_eq_left]
    simp [badSources]

private theorem relative_mem_common_iff
    (G H : Square Interface ℚ) (row : Interface → ℚ)
    (G_unit : IsUnit G) (H_unit : IsUnit H) (row_ne : row ≠ 0)
    (two : (commonBadSources G H row).card = 2) (point : Point) :
    ProjectiveLine.act (G * H⁻¹) point ∈ commonBadSources G H row ↔
      point ∈ commonBadSources G H row := by
  let relative := G * H⁻¹
  let common := commonBadSources G H row
  have relative_unit : IsUnit relative :=
    G_unit.mul (nonsingInv_isUnit H H_unit)
  have relative_injective : Function.Injective (ProjectiveLine.act relative) :=
    ProjectiveLine.act_injective relative relative_unit
  have maps_common : ∀ point ∈ common,
      ProjectiveLine.act relative point ∈ common := by
    exact relative_maps_common G H row G_unit H_unit row_ne two
  have image_subset : common.image (ProjectiveLine.act relative) ⊆ common := by
    rw [Finset.image_subset_iff]
    exact maps_common
  have image_card :
      (common.image (ProjectiveLine.act relative)).card = common.card :=
    Finset.card_image_of_injective common relative_injective
  have image_eq : common.image (ProjectiveLine.act relative) = common := by
    apply Finset.eq_of_subset_of_card_le image_subset
    rw [image_card]
  constructor
  · intro image_mem
    have image_mem' :
        ProjectiveLine.act relative point ∈
          common.image (ProjectiveLine.act relative) := by
      rwa [image_eq]
    obtain ⟨preimage, preimage_mem, same_image⟩ :=
      Finset.mem_image.mp image_mem'
    have preimage_eq : preimage = point := relative_injective same_image
    rwa [preimage_eq] at preimage_mem
  · exact maps_common point

/-- If both orientations have two common exceptional sources, the two letter transitions are
simultaneously internal or external. This is the mechanism reducing three first exits to two. -/
theorem commonBadSources_two_transition_iff
    (G H : Square Interface ℚ) (row vector : Interface → ℚ)
    (G_unit : IsUnit G) (H_unit : IsUnit H)
    (row_ne : row ≠ 0) (vector_ne : vector ≠ 0)
    (two : (commonBadSources G H row).card = 2) :
    sourcePoint (G *ᵥ vector) ∈ commonBadSources G H row ↔
      sourcePoint (H *ᵥ vector) ∈ commonBadSources G H row := by
  have transition_eq :
      sourcePoint (G *ᵥ vector) =
        ProjectiveLine.act (G * H⁻¹) (sourcePoint (H *ᵥ vector)) := by
    rw [sourcePoint_mulVec G vector_ne, sourcePoint_mulVec H vector_ne,
      ← ProjectiveLine.act_mul (G * H⁻¹) H H_unit,
      Matrix.mul_assoc, nonsingInv_mul_of_isUnit H H_unit, Matrix.mul_one]
  rw [transition_eq]
  exact relative_mem_common_iff G H row G_unit H_unit row_ne two _

private theorem smulMatrix_isUnit
    {matrix : Square Interface ℚ} (matrix_unit : IsUnit matrix)
    {scalar : ℚ} (scalar_ne : scalar ≠ 0) :
    IsUnit (scalar • matrix) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, isUnit_iff_ne_zero]
  exact mul_ne_zero (pow_ne_zero _ scalar_ne)
    ((Matrix.isUnit_iff_isUnit_det matrix).mp matrix_unit).ne_zero

/-- Independent nonzero scaling of the two generators makes both exceptional scalars one while
preserving the complete incidence zero language, including the empty word. -/
theorem exists_unitNormalized
    (G H : Square Interface ℚ) (row column : Interface → ℚ)
    (G_unit : IsUnit G) (H_unit : IsUnit H)
    (alpha_ne : ReverseEdge.alpha H row column ≠ 0)
    (beta_ne : ReverseEdge.beta G H row column ≠ 0) :
    ∃ G' H', IsUnit G' ∧ IsUnit H' ∧
      ReverseEdge.alpha H' row column = 1 ∧
      ReverseEdge.beta G' H' row column = 1 ∧
      ∀ word, ReverseEdge.incidence G' H' row column word = 0 ↔
        ReverseEdge.incidence G H row column word = 0 := by
  let alpha := ReverseEdge.alpha H row column
  let beta := ReverseEdge.beta G H row column
  let gScale := alpha ^ 2 / beta
  let G' := gScale • G
  let H' := alpha • H
  have alpha_ne' : alpha ≠ 0 := alpha_ne
  have beta_ne' : beta ≠ 0 := beta_ne
  have gScale_ne : gScale ≠ 0 := div_ne_zero (pow_ne_zero _ alpha_ne') beta_ne'
  have G'_unit : IsUnit G' := smulMatrix_isUnit G_unit gScale_ne
  have H'_unit : IsUnit H' := smulMatrix_isUnit H_unit alpha_ne'
  let pulled := ReverseEdge.pulledColumn H column
  let first := ReverseEdge.firstVector G H column
  have pulled_action : H' *ᵥ (alpha⁻¹ • pulled) = column := by
    rw [show H' = alpha • H by rfl, Matrix.smul_mulVec,
      Matrix.mulVec_smul, smul_smul]
    rw [mul_inv_cancel₀ alpha_ne', one_smul]
    exact ReverseEdge.mulVec_pulledColumn H column H_unit
  have pulled_eq :
      ReverseEdge.pulledColumn H' column = alpha⁻¹ • pulled := by
    exact nonsingInv_mulVec_eq_of_mulVec_eq H'_unit pulled_action
  have normalized_alpha : ReverseEdge.alpha H' row column = 1 := by
    rw [ReverseEdge.alpha, pulled_eq, dotProduct_smul]
    change alpha⁻¹ * alpha = 1
    exact inv_mul_cancel₀ alpha_ne'
  have first_action : H' *ᵥ (beta⁻¹ • first) = G' *ᵥ (alpha⁻¹ • pulled) := by
    rw [show H' = alpha • H by rfl, show G' = gScale • G by rfl,
      Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.mulVec_smul, Matrix.mulVec_smul, smul_smul, smul_smul]
    rw [show H *ᵥ first = G *ᵥ pulled by
      exact ReverseEdge.mulVec_firstVector G H column H_unit]
    congr 1
    dsimp [gScale]
    field_simp
  have first_eq :
      ReverseEdge.firstVector G' H' column = beta⁻¹ • first := by
    rw [ReverseEdge.firstVector, pulled_eq]
    exact nonsingInv_mulVec_eq_of_mulVec_eq H'_unit first_action
  have normalized_beta : ReverseEdge.beta G' H' row column = 1 := by
    rw [ReverseEdge.beta, first_eq, dotProduct_smul]
    change beta⁻¹ * beta = 1
    exact inv_mul_cancel₀ beta_ne'
  refine ⟨G', H', G'_unit, H'_unit, normalized_alpha, normalized_beta, ?_⟩
  intro word
  let scales : Bool → ℚ
    | false => gScale
    | true => alpha
  have generator_eq :
      ReverseEdge.incidenceGenerator G' H' =
        fun label => scales label • ReverseEdge.incidenceGenerator G H label := by
    funext label
    cases label <;> rfl
  rw [ReverseEdge.incidence, ReverseEdge.incidence, generator_eq,
    wordProduct_smulMatrix, Matrix.smul_mulVec, dotProduct_smul]
  have scales_ne : ∀ label, scales label ≠ 0 := by
    intro label
    cases label
    · exact gScale_ne
    · exact alpha_ne'
  have product_ne : (word.map scales).prod ≠ 0 := by
    apply List.prod_ne_zero
    intro zero_mem
    obtain ⟨label, _, scale_zero⟩ := List.mem_map.mp zero_mem
    exact scales_ne label scale_zero
  constructor
  · intro scaled_zero
    exact (mul_eq_zero.mp scaled_zero).resolve_left product_ne
  · intro original_zero
    exact mul_eq_zero.mpr (Or.inr original_zero)

end

/-!
## Two mortality queries for arbitrary projective incidence

The two-plane construction needs two nonzero scalars. Try both orders of
the controls. If neither works, a shortest successful walk can visit at
most two exceptional lines. A move between distinct exceptional lines
forces *both* next lines to be exceptional. Thus only one line can have
exits, and the two queries can be selected without seeing either answer.
-/

open ReverseEdge

noncomputable section

variable (G H : Square (Fin 2) ℚ) (r c : Fin 2 → ℚ)

/-- The two tests before adapting bases in the two planes. -/
def Ready : Prop := alpha H r c ≠ 0 ∧ beta G H r c ≠ 0

/-- Neither order of the two letters works at this column. -/
def Blocked : Prop := ¬Ready G H r c ∧ ¬Ready H G r c

/-- A neighbor on a second exceptional line. -/
def Second (d : Fin 2 → ℚ) : Prop :=
  Blocked G H r d ∧ c 0 * d 1 ≠ c 1 * d 0

/-- The rational pair before clearing its two denominators. -/
def pair := TwoPlaneEdges.generator (adaptedEdge G H r c)

/-- Test the empty suffix, otherwise use the first available orientation. -/
def Probe : Prop :=
  r ⬝ᵥ c = 0 ∨
    (Ready G H r c ∧ IsMortal (pair G H r c)) ∨
    (¬Ready G H r c ∧ Ready H G r c ∧ IsMortal (pair H G r c))

/-- The children of a column, in the order in which the matrices act. -/
def Fork : Prop := Probe G H r (G *ᵥ c) ∨ Probe G H r (H *ᵥ c)

/-- Only the first new exceptional line needs to be explored. -/
private def Reach : Prop :=
  Probe G H r c ∨ Blocked G H r c ∧
    (Fork G H r c ∨
      Second G H r c (G *ᵥ c) ∧ Fork G H r (G *ᵥ c) ∨
      ¬Second G H r c (G *ᵥ c) ∧ Second G H r c (H *ᵥ c) ∧ Fork G H r (H *ᵥ c))

private def Hit := ∃ w, incidence G H r c w = 0

theorem incidence_swap : (∃ w, incidence H G r c w = 0) ↔ ∃ w, incidence G H r c w = 0 := by
  have turn (A B : Square (Fin 2) ℚ) (w : List Bool) :
      incidence A B r c w = incidence B A r c (w.map not) := by
    have eq : incidenceGenerator A B = incidenceGenerator B A ∘ not := by
      funext b
      cases b <;> rfl
    rw [incidence, incidence, eq, wordProduct_comp]
  exact ⟨fun ⟨w,h⟩ => ⟨_,(turn H G w).symm.trans h⟩,
    fun ⟨w,h⟩ => ⟨_,(turn G H w).symm.trans h⟩⟩

variable {G H r c} {d : Fin 2 → ℚ}

private theorem extend (b : Bool)
    (h : Hit G H r (incidenceGenerator G H b *ᵥ c)) : Hit G H r c := by
  obtain ⟨w,hit⟩ := h
  refine ⟨w ++ [b],?_⟩
  simpa only [incidence,wordProduct_append,wordProduct_cons,wordProduct_nil,
    mul_one,Matrix.mulVec_mulVec] using hit

private theorem probe_iff (ug : IsUnit G) (uh : IsUnit H) :
    Probe G H r c ↔ Hit G H r c ∧ (r ⬝ᵥ c = 0 ∨ ¬Blocked G H r c) := by
  have left (h : Ready G H r c) : IsMortal (pair G H r c) ↔ Hit G H r c :=
    isMortal_adaptedGenerator_iff G H r c ug uh h.1 h.2
  have right (h : Ready H G r c) : IsMortal (pair H G r c) ↔ Hit G H r c :=
    (isMortal_adaptedGenerator_iff H G r c uh ug h.1 h.2).trans (incidence_swap G H r c)
  constructor
  · rintro (now|⟨good,yes⟩|⟨_,good,yes⟩)
    · exact ⟨⟨[],by simpa [incidence] using now⟩,.inl now⟩
    · exact ⟨(left good).mp yes,.inr fun h => h.1 good⟩
    · exact ⟨(right good).mp yes,.inr fun h => h.2 good⟩
  · rintro ⟨yes,now|out⟩
    · exact .inl now
    by_cases good : Ready G H r c
    · exact .inr (.inl ⟨good,(left good).mpr yes⟩)
    have other := not_not.mp fun bad => out ⟨good,bad⟩
    exact .inr (.inr ⟨good,other,(right other).mpr yes⟩)

private theorem fork_hit (ug : IsUnit G) (uh : IsUnit H) (h : Fork G H r c) : Hit G H r c := by
  rcases h with first|last
  · exact extend false ((probe_iff ug uh).mp first).1
  · exact extend true ((probe_iff ug uh).mp last).1

private theorem blocked_iff (ug : IsUnit G) (uh : IsUnit H) (nr : r ≠ 0) (nc : c ≠ 0) :
    Blocked G H r c ↔ sourcePoint c ∈ commonBadSources G H r := by
  simp only [Blocked,Ready,generic_iff_sourcePoint_not_mem_badSources _ _ _ _ ug uh nr nc,
    generic_iff_sourcePoint_not_mem_badSources _ _ _ _ uh ug nr nc,
    commonBadSources,Finset.mem_inter,not_not]

private theorem same (nc : c ≠ 0) (nd : d ≠ 0) :
    sourcePoint c = sourcePoint d ↔ c 0 * d 1 = c 1 * d 0 := by
  exact (sourcePoint_eq_iff_cross_eq_zero nc nd).trans sub_eq_zero

private theorem transfer (nc : c ≠ 0) (nd : d ≠ 0) (eq : sourcePoint c = sourcePoint d)
    {w : List Bool} (hit : incidence G H r c w = 0) : incidence G H r d w = 0 := by
  have ray (v : Fin 2 → ℚ) (nv : v ≠ 0) :
      incidence G H r v w = 0 ↔ incidence G H r (ProjectiveLine.ray (sourcePoint v)) w = 0 := by
    have repr : ![v 0,v 1] = v := by ext i; fin_cases i <;> rfl
    have nz := ProjectiveLine.pairWeight_ne_zero (show ![v 0,v 1] ≠ 0 by rwa [repr])
    have scale := repr.symm.trans (ProjectiveLine.pair_eq_weight_smul_ray (v 0) (v 1))
    conv_lhs => rw [scale]
    rw [incidence,Matrix.mulVec_smul,dotProduct_smul,smul_eq_mul,
      mul_eq_zero,or_iff_right nz]
    rfl
  exact (ray d nd).mpr (eq ▸ (ray c nc).mp hit :
    incidence G H r (ProjectiveLine.ray (sourcePoint d)) w = 0)

private theorem third {e : Fin 2 → ℚ}
    (ug : IsUnit G) (uh : IsUnit H) (nr : r ≠ 0) (nc : c ≠ 0) (nd : d ≠ 0) (ne : e ≠ 0)
    (a : Blocked G H r c) (b : Blocked G H r d) (f : Blocked G H r e)
    (diff : sourcePoint c ≠ sourcePoint d) :
    sourcePoint e = sourcePoint c ∨ sourcePoint e = sourcePoint d := by
  have inside (v : Fin 2 → ℚ) (nv : v ≠ 0) (bad : Blocked G H r v) :
      sourcePoint v = badSource G H r false ∨ sourcePoint v = badSource G H r true := by
    have h := (Finset.mem_inter.mp ((blocked_iff ug uh nr nv).mp bad)).1
    simpa only [badSources,Finset.mem_insert,Finset.mem_singleton] using h
  have hc := inside c nc a
  have hd := inside d nd b
  have he := inside e ne f
  grind

/-- A second line rules out either child of the first as a generic query. -/
private theorem no_first_exit (ug : IsUnit G) (uh : IsUnit H) (nr : r ≠ 0) (nc : c ≠ 0)
    (bad : Blocked G H r c) {b : Bool}
    (next : Second G H r c (incidenceGenerator G H b *ᵥ c)) :
    Blocked G H r (G *ᵥ c) ∧ Blocked G H r (H *ᵥ c) := by
  have unit : IsUnit (incidenceGenerator G H b) := by cases b; exact ug; exact uh
  have nd := unit_mulVec_ne_zero unit nc
  have two : (commonBadSources G H r).card = 2 := by
    have lower : ¬(commonBadSources G H r).card ≤ 1 := by
      intro low
      have eq := Finset.card_le_one.mp low _ ((blocked_iff ug uh nr nc).mp bad)
        _ ((blocked_iff ug uh nr nd).mp next.1)
      exact next.2 ((same nc nd).mp eq)
    have upper := commonBadSources_card_le_two G H r
    omega
  have iff := (blocked_iff ug uh nr (unit_mulVec_ne_zero ug nc)).trans
    ((commonBadSources_two_transition_iff G H r c ug uh nr nc two).trans
      (blocked_iff ug uh nr (unit_mulVec_ne_zero uh nc)).symm)
  cases b with
  | false => exact ⟨next.1,iff.mp next.1⟩
  | true => exact ⟨iff.mpr next.1,next.1⟩

private theorem reaches_exit (ug : IsUnit G) (uh : IsUnit H) (h : Hit G H r c) : Reach G H r c := by
  classical
  by_cases now : r ⬝ᵥ c = 0
  · exact .inl (.inl now)
  have nr : r ≠ 0 := by intro e; exact now (by rw [e,zero_dotProduct])
  have nc : c ≠ 0 := by intro e; exact now (by rw [e,dotProduct_zero])
  by_cases bad : Blocked G H r c
  case neg => exact .inl ((probe_iff ug uh).mpr ⟨h,.inr bad⟩)
  refine .inr ⟨bad,?_⟩
  have exists_length : ∃ n, ∃ w : List Bool, w.length = n ∧ incidence G H r c w = 0 :=
    h.imp' (fun w => w.length) (fun w hw => ⟨w,rfl,hw⟩)
  obtain ⟨w,len,hit⟩ := Nat.find_spec exists_length
  have shortest {v : List Bool} (hv : incidence G H r c v = 0) : w.length ≤ v.length :=
    len.trans_le (Nat.find_min' exists_length ⟨v,rfl,hv⟩)
  have un (x : Bool) : IsUnit (incidenceGenerator G H x) := by cases x; exact ug; exact uh
  have fork {v : Fin 2 → ℚ} {x : Bool} (p : Probe G H r (incidenceGenerator G H x *ᵥ v)) :
      Fork G H r v := by cases x; exact .inl p; exact .inr p
  have peel (l : List Bool) (x : Bool) (v : Fin 2 → ℚ) :
      incidence G H r v (l ++ [x]) = incidence G H r (incidenceGenerator G H x *ᵥ v) l := by
    simp only [incidence,wordProduct_append,wordProduct_cons,wordProduct_nil,
      mul_one,Matrix.mulVec_mulVec]
  cases w using List.reverseRecOn with
  | nil => exact (now (by simpa [incidence] using hit)).elim
  | append_singleton l x =>
    let d := incidenceGenerator G H x *ᵥ c
    have nd : d ≠ 0 := unit_mulVec_ne_zero (un x) nc
    have tail : incidence G H r d l = 0 := (peel l x c) ▸ hit
    by_cases found : Probe G H r d
    · exact .inl (fork (x := x) found)
    have pending := mt (fun hit => (probe_iff ug uh).mpr ⟨⟨l,tail⟩,hit⟩) found
    have bd : Blocked G H r d := not_not.mp fun free => pending (.inr free)
    have diff : sourcePoint c ≠ sourcePoint d := by
      intro eq
      have short := shortest (transfer nd nc eq.symm tail)
      simp at short
    cases l using List.reverseRecOn with
    | nil => exact (pending (.inl (by simpa [incidence] using tail))).elim
    | append_singleton l y =>
      have exit {v : Fin 2 → ℚ} (nv : v ≠ 0) (eq : sourcePoint d = sourcePoint v) :
          Fork G H r v := by
        let e := incidenceGenerator G H y *ᵥ v
        have ne : e ≠ 0 := unit_mulVec_ne_zero (un y) nv
        have last : incidence G H r e l = 0 :=
          (peel l y v) ▸ transfer nd nv eq tail
        have free : ¬Blocked G H r e := by
          intro block
          rcases third ug uh nr nc nd ne bad bd block diff with sameStart|sameNext
          · have short := shortest (transfer ne nc sameStart last)
            simp at short
          · have short := shortest (v := l ++ [x])
              (by rw [peel]; exact transfer ne nd sameNext last)
            simp at short
        exact fork (x := y) ((probe_iff ug uh).mpr ⟨⟨l,last⟩,.inr free⟩)
      by_cases first : Second G H r c (G *ᵥ c)
      · have ng := unit_mulVec_ne_zero ug nc
        have eq := (third ug uh nr nc nd ng bad bd first.1 diff).resolve_left
          (fun e => first.2 ((same nc ng).mp e.symm))
        exact .inr (.inl ⟨first,exit ng eq.symm⟩)
      · have second : Second G H r c d := ⟨bd,fun eq => diff ((same nc nd).mpr eq)⟩
        cases x with
        | false => exact (first second).elim
        | true => exact .inr (.inr ⟨first,second,exit nd rfl⟩)

/-- Both the empty word and all nongeneric starts are included. -/
private theorem reach_iff (ug : IsUnit G) (uh : IsUnit H) :
    Reach G H r c ↔ ∃ w, incidence G H r c w = 0 := by
  refine ⟨?_,reaches_exit ug uh⟩
  rintro (done|⟨_,now|⟨_,left⟩|⟨_,_,right⟩⟩)
  · exact ((probe_iff ug uh).mp done).1
  · exact fork_hit ug uh now
  · exact extend false (fork_hit ug uh left)
  · exact extend true (fork_hit ug uh right)

/-- Decide the first two levels directly, then choose a single pair of children. -/
def Exit (G H : Square (Fin 2) ℚ) (r c : Fin 2 → ℚ) : Prop :=
  r ⬝ᵥ c = 0 ∨ r ⬝ᵥ G *ᵥ c = 0 ∨ r ⬝ᵥ H *ᵥ c = 0 ∨
    (Blocked G H r c ∧
      ((Second G H r c (G *ᵥ c) ∧ Fork G H r (G *ᵥ c)) ∨
        (¬Second G H r c (G *ᵥ c) ∧
          ((Second G H r c (H *ᵥ c) ∧ Fork G H r (H *ᵥ c)) ∨
           (¬Second G H r c (H *ᵥ c) ∧ Fork G H r c))))) ∨
    (¬Blocked G H r c ∧ Probe G H r c)

/-- Two probes suffice; the tested words use no inverse letters. -/
theorem exit_iff {A B : Square (Fin 2) ℚ} {row col : Fin 2 → ℚ}
    (ug : IsUnit A) (uh : IsUnit B) :
    Exit A B row col ↔ ∃ w, incidence A B row col w = 0 := by
  unfold Exit
  have child (b : Bool) (z : row ⬝ᵥ incidenceGenerator A B b *ᵥ col = 0) :
      ∃ w, incidence A B row col w = 0 := ⟨[b],by simpa [incidence] using z⟩
  by_cases now : row ⬝ᵥ col = 0
  · exact iff_of_true (.inl now) ⟨[],by simpa [incidence] using now⟩
  by_cases g : row ⬝ᵥ A *ᵥ col = 0
  · exact iff_of_true (.inr (.inl g)) (child false g)
  by_cases h : row ⬝ᵥ B *ᵥ col = 0
  · exact iff_of_true (.inr (.inr (.inl h))) (child true h)
  have nr : row ≠ 0 := fun e => now (by rw [e,zero_dotProduct])
  have nc : col ≠ 0 := fun e => now (by rw [e,dotProduct_zero])
  rw [← reach_iff ug uh,Reach,or_iff_right now,or_iff_right g,or_iff_right h]
  by_cases bad : Blocked A B row col
  case neg => simp only [bad,false_and,not_false_eq_true,true_and,false_or,or_false]
  have deny {v : Fin 2 → ℚ} (blocked : Blocked A B row v) (miss : row ⬝ᵥ v ≠ 0) :
      ¬Probe A B row v := by
    rintro (hit|⟨ok,_⟩|⟨_,ok,_⟩)
    · exact miss hit
    · exact blocked.1 ok
    · exact blocked.2 ok
  have closed {b : Bool} (move : Second A B row col (incidenceGenerator A B b *ᵥ col)) :
      ¬Fork A B row col := by
    obtain ⟨left,right⟩ := no_first_exit ug uh nr nc bad move
    exact not_or.mpr ⟨deny left g,deny right h⟩
  rw [or_iff_right (deny bad now),or_iff_left (not_and.mpr fun no => (no bad).elim),
    and_iff_right bad,and_iff_right bad]
  by_cases first : Second A B row col (A *ᵥ col)
  · simp only [first,closed (b := false) first,not_true_eq_false,true_and,false_and,
      or_false,false_or]
  by_cases last : Second A B row col (B *ᵥ col)
  · simp only [first,last,closed (b := true) last,not_false_eq_true,not_true_eq_false,
      true_and,false_and,false_or,or_false]
  · simp only [first,last,not_false_eq_true,true_and,false_and,false_or,or_false]

end
end MatrixMortality.ProjectiveIncidence
