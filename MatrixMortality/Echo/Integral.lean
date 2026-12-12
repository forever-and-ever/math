import MatrixMortality.Echo.Matrices
import MatrixMortality.EffectiveDigits
import MatrixMortality.RationalClearing

/-!
# Integer parameters for the signed queue

Only the initial column changes. The two controls and the observing row
are cleared once and for all; the column is cleared independently.
-/

namespace MatrixMortality.Echo.Beacon

open EffectiveFraction (constQ value_constQ)
open RationalBlock
open Undecidability
open scoped Matrix

variable (p : Beacon)

/-- Effective fractions in the only variable boundary. -/
abbrev Parameter := EffectiveFraction (List Bool)

/-- The block radix has a fixed positive denominator. -/
private theorem base (s : Scale) (n : ℕ) : ∃ a d : ℕ, 0<d ∧ s.r^n=a/(d:ℚ) := by
  have pos := s.pos
  have num : 0<s.p := by unfold Scale.p; omega
  refine ⟨s.p.toNat^n,s.q.toNat^n,pow_pos (by omega : 0<s.q.toNat) _,?_⟩
  have convertNat (x : ℤ) (ok : 0<x) : (x.toNat:ℚ)=(x:ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg ok.le
  rw [Scale.r,div_pow,Nat.cast_pow,Nat.cast_pow,convertNat _ num,convertNat _ pos]

theorem effective : ∃ f : Fin 3 → Parameter, ∀ w i, (f i).value w=p.start w i := by
  obtain ⟨a,d,pos,eq⟩ := base p.scale p.b
  let place : Parameter := power a id Primrec.id / power d id Primrec.id
  let cost : Parameter := constQ (p.weight p.scale.r) * spelling a d Bool.toNat id Primrec.id
  refine ⟨![-constQ (p.readout p.scale 0) - cost - constQ (p.bias p.scale.r)*place,1,place],?_⟩
  intro w i
  fin_cases i <;> simp [start,cost,place,value_constQ,marks,pow_mul,eq,div_pow,power,
    spelling_value,pos]

private noncomputable def fractions := p.effective.choose

/-- Fixed integral controls. -/
def fixed (i : Fin 2) := clearRationalFamily p.controls (finTwoEquiv i)

/-- Fixed integral test. -/
noncomputable def check (i : Fin 3) :=
  ((clearFin (fun j => (constQ (p.row j) : EffectiveFraction Unit))).entry i).value ()

/-- Initial integral column. -/
noncomputable def column (w : List Bool) (i : Fin 3) :=
  ((clearFin p.fractions).entry i).value w

/-- A scalar-zero instance with only its column varying. -/
noncomputable def instanceOf (w : List Bool) : ScalarZeroProblem 3 2 :=
  ⟨p.fixed,p.check,p.column w⟩

theorem effective_scalar : Primrec p.instanceOf := by
  exact ScalarZeroProblem.primrec_mk (fun _ => p.fixed) (fun _ => p.check) p.column
    (fun _ _ _ => Primrec.const _) (fun _ => Primrec.const _)
    (fun i => ((clearFin p.fractions).entry i).value_primrec)

private theorem column_cast (w : List Bool) :
    ∃ d : ℚ, d≠0 ∧ castVector (p.column w)=d • p.start w := by
  let c := clearFin p.fractions
  refine ⟨c.denominator.value w, by exact_mod_cast c.denominator_ne_zero w, ?_⟩
  funext i
  change ((c.entry i).value w : ℚ)=c.denominator.value w*p.start w i
  rw [c.cast_entry]
  exact congrArg ((c.denominator.value w:ℚ) * ·) (p.effective.choose_spec w i)

private theorem row_cast :
    ∃ d : ℚ, d≠0 ∧ castVector p.check=d • p.row := by
  let c := clearFin (fun j => (constQ (p.row j) : EffectiveFraction Unit))
  refine ⟨c.denominator.value (), by exact_mod_cast c.denominator_ne_zero (), ?_⟩
  funext i
  change ((c.entry i).value () : ℚ)=c.denominator.value ()*p.row i
  rw [c.cast_entry,value_constQ]

private theorem scalar_cast (w : List Bool) (l : List (Fin 2)) :
    ((p.instanceOf w).coefficient l : ℚ) =
      bridgeScalar (castVector (p.column w)) (castVector p.check)
        (wordProduct (castMatrix ∘ p.fixed) l) := by
  rw [bridgeScalar,← castMatrix_wordProduct]
  change ((p.check ⬝ᵥ wordProduct p.fixed l *ᵥ p.column w : ℤ) : ℚ) = _
  simp [castVector,castMatrix,Matrix.mulVec,dotProduct]

theorem scalar_word (w : List Bool) (l : List (Fin 2)) :
    (p.instanceOf w).coefficient l=0 ↔
      bridgeScalar (p.start w) p.row (wordProduct p.controls (l.map finTwoEquiv))=0 := by
  obtain ⟨d,hd,col⟩ := p.column_cast w
  obtain ⟨a,ha,row⟩ := p.row_cast
  let den (i : Bool) : ℚ := (p.controls i).den
  have nonzero : 0 ∉ (l.map finTwoEquiv).map den := by
    intro h
    obtain ⟨i,_,z⟩ := List.mem_map.mp h
    exact (by unfold den; exact_mod_cast (p.controls i).den_ne_zero : den i≠0) z
  have word : wordProduct (castMatrix ∘ p.fixed) l =
      wordProduct (fun i => den i • p.controls i) (l.map finTwoEquiv) := by
    rw [← wordProduct_comp]
    exact congrArg (wordProduct · l)
      (congrArg (· ∘ finTwoEquiv) (castMatrix_clearRationalFamily p.controls))
  rw [← Int.cast_eq_zero (α := ℚ),scalar_cast,col,row,word,wordProduct_smulMatrix]
  simp only [bridgeScalar,Matrix.smul_mulVec,Matrix.mulVec_smul,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,mul_eq_zero]
  simp only [hd,ha,List.prod_ne_zero nonzero,false_or]

/-- Three integer generators, the first a rank-one outer product. -/
noncomputable def triple (w : List Bool) : MortalityProblem 3 3 :=
  separatedGenerator (Matrix.vecMulVec (p.column w) p.check) p.fixed ∘ finSuccEquiv 2

theorem effective_triple : Primrec p.triple := by
  refine MortalityProblem.primrec _ (fun l i j => ?_)
  change Primrec (fun w =>
    separatedGenerator (Matrix.vecMulVec (p.column w) p.check) p.fixed (finSuccEquiv 2 l) i j)
  cases finSuccEquiv 2 l with
  | some z => exact Primrec.const _
  | none =>
    let row := (clearFin (fun k => (constQ (p.row k) : Parameter))).entry j
    have same (w : List Bool) : row.value w=p.check j := by
      fin_cases j <;> rfl
    have prim := (((clearFin p.fractions).entry i).mul row).value_primrec
    exact prim.of_eq (fun w => by rw [EffectiveInteger.value_mul,same]; rfl)

theorem triple_iff (w : List Bool) :
    MortalityProblem.Mortal (p.triple w) ↔ (p.instanceOf w).HasZeroStar := by
  let gen := separatedGenerator (Matrix.vecMulVec (p.column w) p.check) p.fixed
  change IsMortal (gen ∘ finSuccEquiv 2) ↔ _
  rw [isMortal_comp_equiv,← isMortal_cast_iff]
  have cast : castMatrix ∘ gen =
      separatedGenerator (Matrix.vecMulVec (castVector (p.column w)) (castVector p.check))
        (castMatrix ∘ p.fixed) := by
    funext z
    cases z with
    | none => exact vecMulVec_map _ _ _
    | some _ => rfl
  rw [cast,mortal_adjoin_outer_iff]
  exact exists_congr fun l => by rw [← p.scalar_cast,Int.cast_eq_zero]

end MatrixMortality.Echo.Beacon
