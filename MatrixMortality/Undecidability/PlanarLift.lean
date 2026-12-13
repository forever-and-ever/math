import MatrixMortality.EffectiveMatrix
import MatrixMortality.ProjectiveIncidence
import MatrixMortality.Undecidability.Problems

/-!
# Two integer queries for a projective orbit

The oracle predicate is ordinary mortality, not a promise problem. All
tests, changes of basis, and denominator clearings are primitive recursive
in the original input. The second query never depends on the first answer.
-/

namespace MatrixMortality.Undecidability.PlanarLift
open ProjectiveIncidence ReverseEdge
open scoped Matrix

variable {α : Type} [Primcodable α]

/-- An entry represented by an unreduced fraction on the input space. -/
def Entry (f : α → ℚ) : Prop := ∃ a : EffectiveFraction α, a.value = f

namespace Entry

variable {f g : α → ℚ}

theorem const (v : ℚ) : Entry (fun _ : α => v) :=
  ⟨.constQ v,funext (EffectiveFraction.value_constQ v)⟩

theorem add (hf : Entry f) (hg : Entry g) : Entry fun x => f x + g x := by
  obtain ⟨a,rfl⟩ := hf
  obtain ⟨b,rfl⟩ := hg
  exact ⟨a+b,funext (EffectiveFraction.value_add_notation a b)⟩

theorem mul (hf : Entry f) (hg : Entry g) : Entry fun x => f x * g x := by
  obtain ⟨a,rfl⟩ := hf
  obtain ⟨b,rfl⟩ := hg
  exact ⟨a*b,funext (EffectiveFraction.value_mul_notation a b)⟩

theorem neg (hf : Entry f) : Entry fun x => -f x := by
  obtain ⟨a,rfl⟩ := hf
  exact ⟨-a,funext (EffectiveFraction.value_neg_notation a)⟩

theorem sub (hf : Entry f) (hg : Entry g) : Entry fun x => f x - g x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem inv (hf : Entry f) : Entry fun x => (f x)⁻¹ := by
  obtain ⟨a,rfl⟩ := hf
  exact ⟨1/a,by ext; simp⟩

theorem zero (hf : Entry f) : PrimrecPred fun x => f x = 0 := by
  obtain ⟨a,rfl⟩ := hf
  refine a.numerator.isZero_primrec.of_eq fun x => ?_
  simp [EffectiveFraction.value,div_eq_zero_iff,a.denominator_ne_zero]

theorem halves :
    Primrec (fun n : ℤ => n.toNat) ∧ Primrec (fun n : ℤ => (-n).toNat) := by
  have code : Primrec Equiv.intEquivNat := Primrec.of_equiv
  have sign := Primrec.nat_bodd.comp code
  have mag := Primrec.nat_div2.comp code
  refine ⟨(sign.cond (Primrec.const 0) mag).of_eq ?_,
    (sign.cond (Primrec.succ.comp mag) (Primrec.const 0)).of_eq ?_⟩
  · intro n
    cases n with
    | ofNat k =>
      change (bif (Nat.bit false k).bodd then 0 else (Nat.bit false k).div2) = k
      simp
    | negSucc k =>
      change (bif (Nat.bit true k).bodd then 0 else (Nat.bit true k).div2) = 0
      simp
  · intro n
    cases n with
    | ofNat k =>
      change (bif (Nat.bit false k).bodd then (Nat.bit false k).div2.succ else 0) = _
      simp
    | negSucc k =>
      change (bif (Nat.bit true k).bodd then (Nat.bit true k).div2.succ else 0) = _
      simp

theorem int {z : α → ℤ} (hz : Primrec z) : Entry fun x => (z x : ℚ) := by
  refine ⟨EffectiveFraction.ofNatFunction _ (halves.1.comp hz) -
    EffectiveFraction.ofNatFunction _ (halves.2.comp hz),funext fun x => ?_⟩
  simp only [EffectiveFraction.value_sub_notation,EffectiveFraction.value_ofNatFunction]
  exact_mod_cast Int.toNat_sub_toNat_neg (z x)

end Entry

/-- Effective entries in one varying vector. -/
def Vector (v : α → Fin 2 → ℚ) := ∀ i, Entry fun x => v x i

/-- Effective entries in one varying planar matrix. -/
def Plane (M : α → Square (Fin 2) ℚ) := ∀ i j, Entry fun x => M x i j

variable {G H : α → Square (Fin 2) ℚ} {r c : α → Fin 2 → ℚ}

theorem Vector.dot (vr : Vector r) (vc : Vector c) : Entry fun x => r x ⬝ᵥ c x := by
  simp only [dotProduct,Fin.sum_univ_two]
  exact ((vr 0).mul (vc 0)).add ((vr 1).mul (vc 1))

theorem Plane.act (mg : Plane G) (vc : Vector c) : Vector fun x => G x *ᵥ c x :=
  fun i => Vector.dot (r := fun x => G x i) (mg i) vc

theorem Plane.mul (mg : Plane G) (mh : Plane H) : Plane fun x => G x * H x :=
  fun i j => Vector.dot (r := fun x => G x i) (c := fun x k => H x k j)
    (mg i) (fun k => mh k j)

theorem Plane.det (mg : Plane G) : Entry fun x => (G x).det := by
  simp only [Matrix.det_fin_two]
  exact ((mg 0 0).mul (mg 1 1)).sub ((mg 0 1).mul (mg 1 0))

theorem Plane.inv (mg : Plane G) : Plane fun x => (G x)⁻¹ := by
  intro i j
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,
    smul_eq_mul,Matrix.adjugate_fin_two]
  refine mg.det.inv.mul ?_
  fin_cases i <;> fin_cases j
  · exact mg 1 1
  · exact (mg 0 1).neg
  · exact (mg 1 0).neg
  · exact mg 0 0

private theorem Vector.frame (vc : Vector c) : Plane fun x => ReverseEdge.frame (c x) := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact vc 0
  · exact (vc 1).neg
  · exact vc 1
  · exact vc 0

private theorem first (mg : Plane G) (mh : Plane H) (vc : Vector c) :
    Vector fun x => firstVector (G x) (H x) (c x) :=
  mh.inv.act (mg.act (mh.inv.act vc))

private theorem adapted (mg : Plane G) (mh : Plane H) (vr : Vector r) (vc : Vector c)
    (t s : Bool) : Plane fun x => adaptedEdge (G x) (H x) (r x) (c x) t s := by
  have change (b : Bool) :
      Plane fun x => frame (sourceVector (G x) (H x) (c x) b) := by
    cases b with
    | false => exact (first mg mh vc).frame
    | true => exact (mh.inv.act vc).frame
  have raw : Plane fun x => rawEdge (G x) (H x) (r x) (c x) t s := by
    cases t <;> cases s
    · intro i j
      exact (vr.dot (first mg mh vc)).inv.mul (((mh.inv.act vc) i).mul (vr j))
    · exact fun i j => Entry.const _
    · exact mh
    · exact mg
  exact ((change t).inv.mul raw).mul (change s)

private theorem emit (mg : Plane G) (mh : Plane H) (vr : Vector r) (vc : Vector c)
    (b : Bool) (i j : Fin 3) :
    Entry fun x => pair (G x) (H x) (r x) (c x) b i j := by
  let M x := adaptedEdge (G x) (H x) (r x) (c x)
  have col (k : Fin 2) : Entry fun x => TwoPlaneEdges.output (M x) b k j := by
    fin_cases k <;> fin_cases j
    · exact adapted mg mh vr vc b false 0 0
    · exact adapted mg mh vr vc b false 0 1
    · exact adapted mg mh vr vc b true 0 1
    · exact adapted mg mh vr vc b false 1 0
    · exact adapted mg mh vr vc b false 1 1
    · exact adapted mg mh vr vc b true 1 1
  exact Vector.dot (r := fun _ => TwoPlaneEdges.input b i)
    (c := fun x k => TwoPlaneEdges.output (M x) b k j) (fun _ => Entry.const _) col

/-- Both letters have rational rank exactly two. -/
def TwoPlanes (p : MortalityProblem 3 2) := ∀ i, (castMatrix (p.matrix i)).rank = 2

private theorem compile (mg : Plane G) (mh : Plane H) (vr : Vector r) (vc : Vector c) :
    ∃ f : α → MortalityProblem 3 2, Primrec f ∧
      ∀ x, Ready (G x) (H x) (r x) (c x) → TwoPlanes (f x) ∧
        ((f x).Mortal ↔ IsMortal (pair (G x) (H x) (r x) (c x))) := by
  choose a ha using emit mg mh vr vc
  let f (x : α) : MortalityProblem 3 2 := EffectiveMatrix.integral a x ∘ finTwoEquiv
  refine ⟨f,MortalityProblem.primrec _ fun l i j =>
    EffectiveMatrix.integral_entry_primrec a (finTwoEquiv l) i j,?_⟩
  intro x good
  have eq : EffectiveMatrix.value a x = pair (G x) (H x) (r x) (c x) := by
    funext l
    ext i j
    exact congrFun (ha l i j) x
  have unit : IsUnit (H x) := by
    by_contra bad
    have inv := Matrix.nonsing_inv_apply_not_isUnit (H x)
      (mt (H x).isUnit_iff_isUnit_det.mpr bad)
    exact good.1 (by simp [alpha,pulledColumn,inv])
  constructor
  · intro i
    change (castMatrix (EffectiveMatrix.integral a x (finTwoEquiv i))).rank = 2
    have nz : ((EffectiveMatrix.clearing a (finTwoEquiv i)).denominator.value x : ℚ) ≠ 0 := by
      exact_mod_cast (EffectiveMatrix.clearing a (finTwoEquiv i)).denominator_ne_zero x
    calc
      _ = _ := congrArg Matrix.rank (EffectiveMatrix.cast_integral a x (finTwoEquiv i))
      _ = _ := Matrix.rank_smul_of_mem_nonZeroDivisors _
        (mem_nonZeroDivisors_iff_ne_zero.mpr nz)
      _ = 2 := by rw [eq]; exact adaptedGenerator_rank _ _ _ _ unit good.1 good.2 _
  · exact (isMortal_comp_equiv _ finTwoEquiv).trans
      ((EffectiveMatrix.integral_mortal_iff a x).trans (by rw [eq]))

private theorem fixed (A : Square (Fin 2) ℚ) (s v : Fin 2 → ℚ)
    (u : IsUnit A) (good : Ready A A s v) :
    ∃ p, TwoPlanes p ∧ (p.Mortal ↔ ∃ w, incidence A A s v w = 0) := by
  have m : Plane fun _ : Unit => A := fun _ _ => Entry.const _
  obtain ⟨f,_,ok⟩ := compile m m (r := fun _ => s) (c := fun _ => v)
    (fun _ => Entry.const _) (fun _ => Entry.const _)
  exact ⟨f (),(ok () good).1,(ok () good).2.trans
    (isMortal_adaptedGenerator_iff _ _ _ _ u u good.1 good.2)⟩

private theorem accept : ∃ p, TwoPlanes p ∧ p.Mortal := by
  let A : Square (Fin 2) ℚ := !![0,1;1,0]
  have square : A * A = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A,Matrix.mul_apply,Fin.sum_univ_two]
  have u : IsUnit A := ⟨⟨A,A,square,square⟩,rfl⟩
  have good : Ready A A ![1,0] ![0,1] := by
    rw [Ready,alpha,beta,firstVector,pulledColumn,Matrix.inv_eq_left_inv square]
    norm_num [A,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  obtain ⟨p,rank,eq⟩ := fixed _ _ _ u good
  exact ⟨p,rank,eq.mpr ⟨[],by simp [incidence,dotProduct,Fin.sum_univ_two]⟩⟩

private theorem reject : ∃ p, TwoPlanes p ∧ ¬p.Mortal := by
  let I : Square (Fin 2) ℚ := 1
  have good : Ready I I ![1,0] ![1,0] := by
    simp [Ready,alpha,beta,firstVector,pulledColumn,I,dotProduct,Fin.sum_univ_two]
  obtain ⟨p,rank,eq⟩ := fixed _ _ _ isUnit_one good
  refine ⟨p,rank,mt eq.mp ?_⟩
  rintro ⟨w,h⟩
  have one : incidenceGenerator I I = fun _ => I := by funext b; cases b <;> rfl
  exact (show incidence I I ![1,0] ![1,0] w ≠ 0 by
    simp [incidence,one,wordProduct_const,I,dotProduct,Fin.sum_univ_two]) h

/-- A finite disjunction with all its oracle inputs fixed in advance. -/
def Queries (ι : Type) (P : α → Prop) : Prop :=
  ∃ f : ι → α → MortalityProblem 3 2, (∀ i, Primrec (f i)) ∧
    (∀ i x, TwoPlanes (f i x)) ∧ ∀ x, P x ↔ ∃ i, (f i x).Mortal

namespace Queries
variable {ι : Type} {P Q R : α → Prop}

theorem congr (h : Queries ι P) (eq : ∀ x, P x ↔ Q x) : Queries ι Q := by
  obtain ⟨f,hf,rank,cert⟩ := h
  exact ⟨f,hf,rank,fun x => (eq x).symm.trans (cert x)⟩

theorem choose (test : PrimrecPred P) (yes : Queries ι Q) (no : Queries ι R) :
    Queries ι fun x => (P x ∧ Q x) ∨ (¬P x ∧ R x) := by
  classical
  obtain ⟨f,hf,rf,h⟩ := yes
  obtain ⟨g,hg,rg,k⟩ := no
  refine ⟨fun i x => if P x then f i x else g i x,
    fun i => Primrec.ite test (hf i) (hg i),?_,fun x => ?_⟩
  · intro i x
    dsimp only
    split
    · exact rf i x
    · exact rg i x
  by_cases pos : P x
  · simp only [pos,if_true,true_and,not_true_eq_false,false_and,or_false,h]
  · simp only [pos,if_false,false_and,not_false_eq_true,true_and,false_or,k]

theorem decided [Nonempty ι] (test : PrimrecPred P) : Queries ι P := by
  classical
  obtain ⟨yes,ry,hit⟩ := accept
  obtain ⟨no,rn,miss⟩ := reject
  refine ⟨fun _ x => if P x then yes else no,
    fun _ => Primrec.ite test (Primrec.const _) (Primrec.const _),?_,fun x => ?_⟩
  · intro _ x
    dsimp only
    split
    · exact ry
    · exact rn
  by_cases accept : P x <;> simp [accept,hit,miss]

theorem early [Nonempty ι] (test : PrimrecPred P) (next : Queries ι Q) :
    Queries ι fun x => P x ∨ Q x :=
  (choose test (decided test) next).congr fun _ => by tauto

theorem fork (yes : Queries Unit P) (no : Queries Unit Q) :
    Queries Bool fun x => P x ∨ Q x := by
  obtain ⟨f,hf,rf,h⟩ := yes
  obtain ⟨g,hg,rg,k⟩ := no
  refine ⟨fun i => if i then g () else f (),?_,?_,fun x => ?_⟩
  · intro i
    cases i
    · exact hf ()
    · exact hg ()
  · intro i
    cases i
    · exact rf ()
    · exact rg ()
  · have unit (p : Unit → Prop) : (∃ u, p u) ↔ p () :=
      ⟨fun ⟨_,h⟩ => h,fun h => ⟨(),h⟩⟩
    simp only [Bool.exists_bool,h,k,unit,if_true,Bool.false_eq_true,if_false]

theorem twice (h : Queries Unit P) : Queries Bool P := (h.fork h).congr fun _ => by simp

theorem computable (h : Queries Bool P)
    (dec : ComputablePred (MortalityProblem.Mortal (d := 3) (k := 2))) : ComputablePred P := by
  classical
  obtain ⟨f,hf,rank,cert⟩ := h
  have call (i) : ComputablePred fun x => (f i x).Mortal :=
    ComputablePred.computable_of_manyOneReducible ⟨f i,(hf i).to_comp,fun _ => Iff.rfl⟩ dec
  refine computablePred_iff_computable_decide.mpr ?_
  refine (Primrec.or.to_comp.comp (call false).decide (call true).decide).of_eq ?_
  intro x
  simp [cert,Bool.exists_bool]

end Queries

private theorem ready (mg : Plane G) (mh : Plane H) (vr : Vector r) (vc : Vector c) :
    PrimrecPred fun x => Ready (G x) (H x) (r x) (c x) :=
  (vr.dot (mh.inv.act vc)).zero.not.and (vr.dot (first mg mh vc)).zero.not

private theorem blocked (mg : Plane G) (mh : Plane H) (vr : Vector r) (vc : Vector c) :
    PrimrecPred fun x => Blocked (G x) (H x) (r x) (c x) :=
  (ready mg mh vr vc).not.and (ready mh mg vr vc).not

private theorem second {d : α → Fin 2 → ℚ}
    (mg : Plane G) (mh : Plane H) (vr : Vector r) (vc : Vector c) (vd : Vector d) :
    PrimrecPred fun x => Second (G x) (H x) (r x) (c x) (d x) :=
  (blocked mg mh vr vd).and
    ((((vc 0).mul (vd 1)).sub ((vc 1).mul (vd 0))).zero.not.of_eq fun _ => by
      rw [sub_eq_zero])

private theorem probe (mg : Plane G) (mh : Plane H) (vr : Vector r) (vc : Vector c) :
    Queries Unit fun x => Probe (G x) (H x) (r x) (c x) := by
  classical
  obtain ⟨f,hf,rf⟩ := compile mg mh vr vc
  obtain ⟨g,hg,rg⟩ := compile mh mg vr vc
  obtain ⟨no,rn,miss⟩ := reject
  let S (x : α) := Ready (G x) (H x) (r x) (c x)
  let T (x : α) := Ready (H x) (G x) (r x) (c x)
  let call (x : α) := if S x then f x else if T x then g x else no
  have eff : Primrec call :=
    Primrec.ite (ready mg mh vr vc) hf (Primrec.ite (ready mh mg vr vc) hg (Primrec.const _))
  have rank (x : α) : TwoPlanes (call x) := by
    unfold call
    split
    · exact (rf x ‹_›).1
    split
    · exact (rg x ‹_›).1
    · exact rn
  have ask : Queries Unit fun x => (call x).Mortal :=
    ⟨fun _ => call,fun _ => eff,fun _ => rank,fun _ => by simp⟩
  refine (Queries.early (vr.dot vc).zero ask).congr fun x => ?_
  by_cases left : Ready (G x) (H x) (r x) (c x)
  · simp [Probe,call,S,left,(rf x left).2]
  by_cases right : Ready (H x) (G x) (r x) (c x)
  · simp [Probe,call,S,T,left,right,(rg x right).2]
  · simp [Probe,call,S,T,left,right,miss]

private theorem fork (mg : Plane G) (mh : Plane H) (vr : Vector r) (vc : Vector c) :
    Queries Bool fun x => Fork (G x) (H x) (r x) (c x) :=
  (probe mg mh vr (mg.act vc)).fork (probe mg mh vr (mh.act vc))

theorem exit_queries (mg : Plane G) (mh : Plane H) (vr : Vector r) (vc : Vector c) :
    Queries Bool fun x => Exit (G x) (H x) (r x) (c x) := by
  have g := mg.act vc
  have h := mh.act vc
  have right := Queries.choose (second mg mh vr vc h) (fork mg mh vr h) (fork mg mh vr vc)
  have deep := Queries.choose (second mg mh vr vc g) (fork mg mh vr g) right
  have answer := Queries.choose (blocked mg mh vr vc) deep (probe mg mh vr vc).twice
  exact Queries.early (vr.dot vc).zero (Queries.early (vr.dot g).zero
    (Queries.early (vr.dot h).zero answer))

end MatrixMortality.Undecidability.PlanarLift
