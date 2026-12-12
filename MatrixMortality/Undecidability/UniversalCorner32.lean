import MatrixMortality.Corner.Integral
import MatrixMortality.Corner.Lift
import MatrixMortality.Undecidability.UniversalTwoTag

/-!
# Zero in the upper-right corner for a pair of order three

The input is just two integer matrices. Both are upper triangular with
nonzero diagonal. The product must be nonempty, and only its (0,2) entry
is tested.
-/

namespace MatrixMortality.Undecidability

/-- A word of positive length with zero in the specified corner. -/
def ZeroCorner (a : MortalityProblem 3 2) : Prop :=
  ∃ w, w≠[] ∧ wordProduct a.matrix w 0 2=0

/-- An upper triangular pair with no zero on either diagonal. -/
def TriangularPair (a : MortalityProblem 3 2) : Prop :=
  ∀ l i j, j ≤ i → (a l i j=0 ↔ j < i)

namespace SignedQueue
open Echo EffectiveMatrix

variable {α : Type} [Primcodable α]

private theorem entry {f : Bool → Square (Fin 3) (EffectiveFraction α)}
    {x : α} {p : Beacon} (spec : value f x=p.corner) (w : List (Fin 2)) :
    wordProduct (integral f x ∘ finTwoEquiv) w 0 2=0 ↔
      wordProduct p.corner (w.map finTwoEquiv) 0 2=0 := by
  let d (l : Bool) := ((clearing f l).denominator.value x : ℚ)
  have nz : 0∉(w.map finTwoEquiv).map d := by
    intro h
    obtain ⟨l,_,eq⟩ := List.mem_map.mp h
    exact (by unfold d; exact_mod_cast (clearing f l).denominator_ne_zero x : d l≠0) eq
  have clear : castMatrix ∘ integral f x=fun l => d l • p.corner l := by
    funext l
    rw [Function.comp_apply,cast_integral,spec]
  rw [wordProduct_comp]
  have cast := congrArg (fun A : Square (Fin 3) ℚ => A 0 2)
    (castMatrix_wordProduct (integral f x) (w.map finTwoEquiv))
  rw [clear,wordProduct_smulMatrix] at cast
  rw [← Int.cast_eq_zero (α := ℚ)]
  change castMatrix (wordProduct (integral f x) (w.map finTwoEquiv)) 0 2=0 ↔ _
  rw [cast,Matrix.smul_apply,smul_eq_mul,mul_eq_zero]
  exact or_iff_right (List.prod_ne_zero nz)

private theorem shape {f : Bool → Square (Fin 3) (EffectiveFraction α)}
    {x : α} {p : Beacon} (spec : value f x=p.corner) :
    TriangularPair (integral f x ∘ finTwoEquiv) := by
  intro l i j le
  let k := finTwoEquiv l
  have nz : ((clearing f k).denominator.value x : ℚ)≠0 := by
    exact_mod_cast (clearing f k).denominator_ne_zero x
  rw [← Int.cast_eq_zero (α := ℚ)]
  change castMatrix (integral f x k) i j=0 ↔ _
  rw [cast_integral,spec,Matrix.smul_apply,smul_eq_mul,mul_eq_zero,or_iff_right nz]
  have pos : p.scale.r≠0 := ne_of_gt (lt_trans zero_lt_one p.scale.big)
  cases k <;> fin_cases i <;> fin_cases j <;>
    first | exact (by decide : ¬(_ ≤ _)).elim le | simp [Beacon.corner,Beacon.pairForm,pos]

theorem triangular_reduction :
    ∃ r : PrimrecReduction CodeHalts ZeroCorner, ∀ i, TriangularPair (r.emit i) := by
  let s := UniversalTwoTag.source
  obtain ⟨β,fin,t,enc,bound,good⟩ := Relay.binary (strokes s.system s.haltLabel)
  let p := Plate.ofFinite β
  let code := fun a => p.heads (enc a)
  let seed := fun i => (s.input i).flatMap code
  have recSeed : Primrec seed :=
    Primrec.list_flatMap s.input_primrec ((Primrec.dom_finite code).comp₂ Primrec₂.right)
  obtain ⟨f,checked⟩ := (p.wired t).chart
  let emit : List ℕ → MortalityProblem 3 2 := fun w => integral f w ∘ finTwoEquiv
  have build : Primrec emit := MortalityProblem.primrec emit
    (fun l i j => integral_entry_primrec _ (finTwoEquiv l) i j)
  refine ⟨⟨emit ∘ seed,build.comp recSeed,?_⟩,fun i => shape (checked (seed i))⟩
  intro i
  have plane : ZeroCorner (emit (seed i)) ↔
      ∃ w, w≠[] ∧ wordProduct (p.plant t (seed i)).corner w 0 2=0 := by
    constructor
    · rintro ⟨w,live,hit⟩
      exact ⟨_,by simpa, (entry (checked (seed i)) w).mp hit⟩
    · rintro ⟨w,live,hit⟩
      exact ⟨w.map finTwoEquiv.symm,by simpa, (entry (checked (seed i)) _).mpr (by simpa)⟩
  have same : seed i=((s.input i).map enc).flatMap p.heads := by
    simp [seed,code,List.flatMap_map]
  have live : (s.input i).map enc≠[] := by simp [s.input_nonempty i]
  change ZeroCorner (emit (seed i)) ↔ _
  rw [plane,same,p.pair_iff t bound _ live,good]
  exact twoTag_iff s i

/-- The ordinary integer upper-right-corner reduction. -/
noncomputable def corner32Reduction : PrimrecReduction CodeHalts ZeroCorner :=
  triangular_reduction.choose

theorem corner32_triangular (i : Nat.Partrec.Code) :
    TriangularPair (corner32Reduction.emit i) :=
  triangular_reduction.choose_spec i

theorem corner32_not_computable : ¬ComputablePred ZeroCorner :=
  corner32Reduction.target_not_computable codeHalts_not_computable

end SignedQueue
end MatrixMortality.Undecidability
