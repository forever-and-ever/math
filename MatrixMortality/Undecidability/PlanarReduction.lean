import MatrixMortality.InterfaceCompression
import MatrixMortality.TerminalTile
import MatrixMortality.Undecidability.PlanarDecision

/-!
# The two remaining mortality cells

Select one singular matrix in a planar triple and factor it at a nonzero
pivot. If either remaining matrix is singular, there are at most four
one-matrix orbits to check. Otherwise the two projective exit queries
suffice. Selecting a chart precedes both queries, not their answers.
-/

namespace MatrixMortality.Undecidability.PlanarLift
open ReverseEdge
open scoped Matrix

variable {α β : Type} [Primcodable α]

theorem finite_search [Finite β] {P : β → α → Prop} (test : ∀ b, PrimrecPred (P b)) :
    PrimrecPred fun x => ∃ b, P b x := by
  classical
  let : Fintype β := Fintype.ofFinite β
  have scan (s : Finset β) : PrimrecPred fun x => ∃ b ∈ s, P b x := by
    induction s using Finset.induction with
    | empty =>
      exact (Primrec.eq.comp (Primrec.const (0:ℕ)) (Primrec.const 1)).of_eq fun _ => by simp
    | insert b s _ ih =>
      exact ((test b).or ih).of_eq fun _ => by simp
  exact (scan Finset.univ).of_eq fun _ => by simp

private theorem cover [Finite β] {P : α → Prop} {S Q : β → α → Prop}
    (test : ∀ b, PrimrecPred (S b)) (query : ∀ b, Queries Bool (Q b))
    (sound : ∀ b x, S b x → (P x ↔ Q b x)) (total : ∀ x, P x → ∃ b, S b x) :
    Queries Bool P := by
  classical
  let : Fintype β := Fintype.ofFinite β
  have scan (s : Finset β) : Queries Bool fun x => P x ∧ ∃ b ∈ s, S b x := by
    induction s using Finset.induction with
    | empty =>
      exact Queries.decided ((Primrec.eq.comp (Primrec.const (0:ℕ)) (Primrec.const 1)).of_eq
        fun _ => by simp)
    | insert b s _ ih =>
      refine (Queries.choose (test b) (query b) ih).congr fun x => ?_
      by_cases ok : S b x
      · simp [ok,sound b x ok]
      · simp [ok]
  exact (scan Finset.univ).congr fun x =>
    ⟨And.left,fun h => ⟨h,by simpa using total x h⟩⟩

private abbrev Pivot := Fin 2 × Fin 2

private def col (A : Square (Fin 2) ℚ) (p : Pivot) (k : Fin 2) :=
  A k p.2 * (A p.1 p.2)⁻¹

private def Fits (A : Square (Fin 2) ℚ) (p : Pivot) :=
  A = Matrix.vecMulVec (col A p) (A p.1)

private theorem pivot {A : Square (Fin 2) ℚ} (sing : ¬IsUnit A) : ∃ p, Fits A p := by
  by_cases z : A = 0
  · exact ⟨(0,0),by ext; simp [z,col,Matrix.vecMulVec_apply]⟩
  obtain ⟨i,j,nz⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra! empty
    exact z (by ext; exact empty _ _)
  have det : A 0 0 * A 1 1 = A 0 1 * A 1 0 := by
    simpa only [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,not_ne_iff,
      Matrix.det_fin_two,sub_eq_zero] using sing
  refine ⟨(i,j),?_⟩
  unfold Fits
  ext k l
  simp only [Matrix.vecMulVec_apply,col]
  field_simp
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> grind

variable {G H : α → Square (Fin 2) ℚ} {r c : α → Fin 2 → ℚ}

private theorem column (mg : Plane G) (p : Pivot) : Vector fun x => col (G x) p :=
  fun i => (mg i p.2).mul (mg p.1 p.2).inv

private theorem fits (mg : Plane G) (p : Pivot) : PrimrecPred fun x => Fits (G x) p := by
  have off (q : Pivot) := ((mg q.1 q.2).sub
    (((column mg p) q.1).mul (mg p.1 q.2))).zero.not
  refine (finite_search off).not.of_eq fun x => ?_
  simp only [not_exists,not_ne_iff,sub_eq_zero,Fits]
  exact ⟨fun h => Matrix.ext (fun i j => h (i,j)),
    fun h q => congrFun (congrFun h q.1) q.2⟩

private theorem units (mg : Plane G) : PrimrecPred fun x => IsUnit (G x) :=
  mg.det.zero.not.of_eq fun _ => by rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]

private theorem constant {M : Square (Fin 2) ℚ} {s v : Fin 2 → ℚ} :
    (∃ w : List Unit, s ⬝ᵥ wordProduct (fun _ => M) w *ᵥ v = 0) ↔
      ∃ n : ℕ, s ⬝ᵥ M^n *ᵥ v = 0 := by
  simp only [wordProduct_const]
  exact ⟨fun ⟨w,h⟩ => ⟨w.length,h⟩,
    fun ⟨n,h⟩ => ⟨List.replicate n (),by simpa using h⟩⟩

private def ends (a b : Fin 2 → ℚ) (i : Bool) := if i then b else a

private def reorder : Unit ⊕ Bool ≃ Option Bool where
  toFun
    | .inl _ => some true
    | .inr false => none
    | .inr true => some false
  invFun
    | none => .inr false
    | some false => .inr true
    | some true => .inl ()
  left_inv
    | .inl () | .inr false | .inr true => rfl
  right_inv
    | none | some false | some true => rfl

private theorem cuts (A B : Square (Fin 2) ℚ) (s v : Fin 2 → ℚ) (p : Pivot) (fit : Fits A p) :
    (∃ w, incidence A B s v w = 0) ↔
      ∃ i j : Bool, ∃ n : ℕ, ends s (A p.1) i ⬝ᵥ B^n *ᵥ ends v (col A p) j = 0 := by
  let X := separatedGenerator (Matrix.vecMulVec v s) (incidenceGenerator A B)
  let Y := fun _ : Unit => B
  have reindex : X ∘ reorder =
      InterfaceCompression.rankOneGenerator Y (ends v (col A p)) (ends s (A p.1)) := by
    funext label
    match label with
    | .inl () | .inr false => rfl
    | .inr true => exact fit
  have iff : IsMortal X ↔ ∃ w, incidence A B s v w = 0 :=
    mortal_adjoin_outer_iff _ _ _
  rw [← iff,← isMortal_comp_equiv X reorder,reindex,
    InterfaceCompression.isMortal_rankOne_iff]
  constructor
  · rintro (⟨w,_,h⟩|⟨i,w,j,h⟩)
    · exact ⟨false,false,constant.mp ⟨w,by rw [show wordProduct (fun _ => B) w = 0 from h,
        Matrix.zero_mulVec,dotProduct_zero]⟩⟩
    · exact ⟨i,j,constant.mp ⟨w,h⟩⟩
  · rintro ⟨i,j,h⟩
    obtain ⟨w,hit⟩ := constant.mpr h
    exact .inr ⟨i,w,j,hit⟩

private theorem switch {u v : α → Fin 2 → ℚ} (hu : Vector u) (hv : Vector v) (i : Bool) :
    Vector fun x => ends (u x) (v x) i := by
  cases i
  · exact hu
  · exact hv

private theorem fractured (mg : Plane G) (mh : Plane H) (vr : Vector r) (vc : Vector c) :
    PrimrecPred fun x => ¬IsUnit (G x) ∧
      ∃ w, incidence (G x) (H x) (r x) (c x) w = 0 := by
  have bridges (p : Pivot) (i j : Bool) :=
    power_test mh (switch (v := fun x => G x p.1) vr (mg p.1) i)
      (switch vc (column mg p) j)
  have search (p : Pivot) := (fits mg p).and (finite_search fun i => finite_search (bridges p i))
  refine ((units mg).not.and (finite_search search)).of_eq fun x => and_congr_right fun h => ?_
  constructor
  · rintro ⟨p,fit,hit⟩
    exact (cuts _ _ _ _ p fit).mpr hit
  · intro hit
    obtain ⟨p,fit⟩ := pivot h
    exact ⟨p,fit,(cuts _ _ _ _ p fit).mp hit⟩

/-- Two nonadaptive integer mortality queries for any two rational controls.
Both the zero vector and a hit at the empty word are allowed. -/
theorem incidence_queries (mg : Plane G) (mh : Plane H) (vr : Vector r) (vc : Vector c) :
    Queries Bool fun x => ∃ w, incidence (G x) (H x) (r x) (c x) w = 0 := by
  have q := exit_queries mg mh vr vc
  have flip (x : α) := ProjectiveIncidence.incidence_swap (G x) (H x) (r x) (c x)
  have a := fractured mg mh vr vc
  have b := fractured mh mg vr vc
  refine (Queries.choose ((units mg).and (units mh)) q
    (Queries.decided (a.or b))).congr fun x => ?_
  by_cases ug : IsUnit (G x)
  · by_cases uh : IsUnit (H x)
    · simp only [ug,uh,true_and,not_true_eq_false,false_and,or_false,
        ProjectiveIncidence.exit_iff ug uh]
    · simp only [ug,uh,true_and,not_true_eq_false,false_and,not_false_eq_true,false_or]
      exact flip x
  · simp only [ug,false_and,not_false_eq_true,true_and,false_or]
    exact or_iff_left_of_imp (fun h => (flip x).mp h.2)

variable {k : ℕ}

private theorem chart {A : Fin k → Square (Fin 2) ℚ} (h : IsMortal A) :
    ∃ b : Fin k × Pivot, Fits (A b.1) b.2 := by
  by_contra missing
  exact not_isMortal_of_forall_isUnit A (fun i => by
    by_contra sing
    obtain ⟨p,fit⟩ := pivot sing
    exact missing ⟨(i,p),fit⟩) h

private theorem remove (A : Fin (k+1) → Square (Fin 2) ℚ) (i : Fin (k+1)) (p : Pivot)
    (e : β ≃ Fin k) (fit : Fits (A i) p) :
    IsMortal A ↔ ∃ w, A i p.1 ⬝ᵥ
      wordProduct (fun a => A (i.succAbove (e a))) w *ᵥ col (A i) p = 0 := by
  let perm := (Equiv.optionCongr e).trans (finSuccEquiv' i).symm
  have eq : A ∘ perm = separatedGenerator (Matrix.vecMulVec (col (A i) p) (A i p.1))
      (fun a => A (i.succAbove (e a))) := by
    funext a
    cases a with
    | none => exact fit
    | some a => rfl
  rw [← isMortal_comp_equiv A perm,eq]
  exact mortal_adjoin_outer_iff _ _ _

private def input (x : MortalityProblem 2 k) := castMatrix ∘ x.matrix

private theorem read (i : Fin k) : Plane fun x : MortalityProblem 2 k => input x i :=
  fun j l => Entry.int (MortalityProblem.entry_primrec i j l)

private theorem one_cut (A : Fin 2 → Square (Fin 2) ℚ) (b : Fin 2 × Pivot)
    (fit : Fits (A b.1) b.2) :
    IsMortal A ↔ ∃ n : ℕ, A b.1 b.2.1 ⬝ᵥ
      (A (b.1.succAbove 0))^n *ᵥ col (A b.1) b.2 = 0 := by
  have eq : (fun a => A (b.1.succAbove (finOneEquiv.symm a))) =
      (fun _ : Unit => A (b.1.succAbove 0)) := by
    funext a
    rw [Subsingleton.elim (finOneEquiv.symm a) 0]
  rw [remove A b.1 b.2 finOneEquiv.symm fit,eq]
  exact constant

/-- Mortality for two integer planar matrices is primitive recursive. -/
theorem pair_primrec : PrimrecPred (MortalityProblem.Mortal (d := 2) (k := 2)) := by
  have test (b : Fin 2 × Pivot) := (fits (read b.1) b.2).and
    (power_test (read (b.1.succAbove 0))
      (r := fun x => input x b.1 b.2.1) (read b.1 b.2.1) (column (read b.1) b.2))
  refine (finite_search test).of_eq fun x => ?_
  refine Iff.trans ?_ (isMortal_cast_iff x.matrix)
  constructor
  · rintro ⟨b,fit,hit⟩
    exact (one_cut (input x) b fit).mpr hit
  · intro hit
    obtain ⟨b,fit⟩ := chart hit
    exact ⟨b,fit,(one_cut (input x) b fit).mp hit⟩

/-- Two nonadaptive rank-(2,2) queries from integer planar triples to spatial pairs. -/
theorem triple_queries : Queries Bool (MortalityProblem.Mortal (d := 2) (k := 3)) := by
  have test (b : Fin 3 × Pivot) := fits (read b.1) b.2
  have query (b : Fin 3 × Pivot) :=
    incidence_queries (read (b.1.succAbove 0)) (read (b.1.succAbove 1))
      (r := fun x => input x b.1 b.2.1) (read b.1 b.2.1) (column (read b.1) b.2)
  refine cover test query ?_ fun x h => chart ((isMortal_cast_iff x.matrix).mpr h)
  intro b x fit
  have eq : (fun a => input x (b.1.succAbove (finTwoEquiv.symm a))) =
      incidenceGenerator (input x (b.1.succAbove 0)) (input x (b.1.succAbove 1)) := by
    funext a
    cases a <;> rfl
  exact (isMortal_cast_iff x.matrix).symm.trans
    ((remove (input x) _ _ finTwoEquiv.symm fit).trans (by rw [eq]; rfl))

/-- Undecidability at (2,3) forces undecidability at (3,2). -/
theorem spatial_of_planar
    (h : ¬ComputablePred (MortalityProblem.Mortal (d := 2) (k := 3))) :
    ¬ComputablePred (MortalityProblem.Mortal (d := 3) (k := 2)) :=
  fun dec => h (triple_queries.computable dec)

end MatrixMortality.Undecidability.PlanarLift
