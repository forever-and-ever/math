import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Basic

/-!
# Forgetting intermediate clock readings

After diagonalization, an allowed edge can be used at any input, adding
its scale in an abelian group. We keep both the scale and the word cost
as functions of a single weight. Restricting the intermediate vertices
gives a finite elimination proof of semilinearity, with no bound on the
number of edges. The small-witness argument discards periods invisible
at the two endpoints.
-/

namespace MatrixMortality.BlindClocks

open Set Pointwise AddSubmonoid

variable {V M : Type} [AddCommMonoid M] {E : V → V → Set M}
  {s : Set V} {i j k : V} {a b : M}

/-- A walk with internal vertices in s. Its weight is the sum of edge weights. -/
inductive Walk (E : V → V → Set M) (s : Set V) : V → V → M → Prop where
  | stay (i : V) : Walk E s i i 0
  | edge {i j : V} {a : M} (h : a ∈ E i j) : Walk E s i j a
  | snoc {i j k : V} {a b : M} (p : Walk E s i j a) (h : j ∈ s) (e : b ∈ E j k) :
      Walk E s i k (a+b)

private theorem Walk.lift (p : Walk E s i j a) (k : V) : Walk E (insert k s) i j a := by
  induction p with
  | stay => exact .stay _
  | edge h => exact .edge h
  | snoc _ h e ih => exact .snoc ih (.inr h) e

private theorem Walk.join (p : Walk E s i j a) (h : j ∈ s) (q : Walk E s j k b) :
    Walk E s i k (a+b) := by
  induction q with
  | stay => simpa using p
  | edge e => exact .snoc p h e
  | snoc _ g e ih =>
    rw [← add_assoc]
    exact .snoc ih g e

private theorem pivot (E : V → V → Set M) (s : Set V) (k i j : V) :
    {x | Walk E (insert k s) i j x} =
      {x | Walk E s i j x} ∪
        ({x | Walk E s i k x} + (closure {x | Walk E s k k x} : Set M) +
          {x | Walk E s k j x}) := by
  let L := closure {x | Walk E s k k x}
  have loop (x) (hx : x ∈ L) : Walk E (insert k s) k k x :=
    closure_induction (motive := fun y _ => Walk E (insert k s) k k y)
      (fun _ hy => Walk.lift hy k) (.stay _)
      (fun _ _ _ _ p q => p.join (mem_insert _ _) q) hx
  ext x
  constructor
  · intro hx
    change Walk E (insert k s) i j x at hx
    induction hx with
    | stay => exact .inl (.stay _)
    | edge e => exact .inl (.edge e)
    | @snoc j u a b _ visit e ih =>
      rcases ih with direct | via
      · rcases visit with rfl | h
        · exact .inr (mem_add.mpr ⟨a, mem_add.mpr ⟨a, direct, 0, L.zero_mem, add_zero _⟩,
            b, Walk.edge e, rfl⟩)
        · exact .inl (.snoc direct h e)
      · obtain ⟨_, hprefix, z, hz, rfl⟩ := mem_add.mp via
        obtain ⟨y, hy, l, hl, rfl⟩ := mem_add.mp hprefix
        rcases visit with rfl | h
        · have hlz := L.add_mem hl (subset_closure hz)
          exact .inr (mem_add.mpr ⟨_, mem_add.mpr ⟨y, hy, l+z, hlz, rfl⟩, b,
            Walk.edge e, by rw [add_assoc y l z]⟩)
        · exact .inr (mem_add.mpr ⟨_, mem_add.mpr ⟨y, hy, l, hl, rfl⟩, z+b,
            Walk.snoc hz h e, (add_assoc _ _ _).symm⟩)
  · rintro (direct | via)
    · exact Walk.lift direct k
    · obtain ⟨_, hprefix, z, hz, rfl⟩ := mem_add.mp via
      obtain ⟨y, hy, l, hl, rfl⟩ := mem_add.mp hprefix
      exact ((Walk.lift hy k).join (mem_insert _ _) (loop l hl)).join
        (mem_insert _ _) (Walk.lift hz k)

/-- All path weights between a pair of vertices, keeping arbitrary intermediate
vertices from a finite set. -/
theorem path_weights (h : ∀ u v, IsSemilinearSet (E u v)) (finite : s.Finite) (i j : V) :
    IsSemilinearSet {x | Walk E s i j x} := by
  induction s, finite using Set.Finite.induction_on generalizing i j with
  | empty =>
    by_cases hit : i = j
    · subst j
      have same : {x | Walk E ∅ i i x} = {0} ∪ E i i := by
        ext x
        constructor
        · intro p
          cases (show Walk E ∅ i i x from p) with
          | stay => exact .inl rfl
          | edge e => exact .inr e
          | snoc _ g => exact g.elim
        · rintro (rfl | e)
          · exact Walk.stay _
          · exact Walk.edge e
      rw [same]
      exact (IsSemilinearSet.singleton _).union (h i i)
    · have diff : {x | Walk E ∅ i j x} = E i j := by
        ext x
        constructor
        · intro p
          cases (show Walk E ∅ i j x from p) with
          | stay => exact (hit rfl).elim
          | edge e => exact e
          | snoc _ g => exact g.elim
        · exact Walk.edge
      rw [diff]
      exact h i j
  | @insert k s _ _ ih =>
    rw [pivot]
    exact (ih i j).union (((ih i k).add (ih k k).closure).add (ih k j))

private def Small (p : M →+ ℕ × ℕ) (c : M →+ ℕ) (S : Set M) (B : ℕ) : Prop :=
  ∀ x ∈ S, ∃ y ∈ S, p y = p x ∧ c y ≤ B * ((p x).1 + (p x).2 + 1)

private theorem linear_small (p : M →+ ℕ × ℕ) (c : M →+ ℕ) {S : Set M}
    (h : IsLinearSet S) : ∃ B, Small p c S B := by
  obtain ⟨a, t, ht, rfl⟩ := h
  obtain ⟨B, hB⟩ := (ht.image c).bddAbove
  have trim (x : M) (hx : x ∈ closure t) :
      ∃ y ∈ closure t, p y = p x ∧ c y ≤ B * ((p x).1 + (p x).2) := by
    induction hx using closure_induction with
    | mem x hx =>
      by_cases hzero : p x = 0
      · exact ⟨0, zero_mem _, (map_zero p).trans hzero.symm, by rw [map_zero]; exact Nat.zero_le _⟩
      · have pos : 1 ≤ (p x).1 + (p x).2 := by
          by_contra! bad
          exact hzero (Prod.ext (show (p x).1 = 0 by omega) (show (p x).2 = 0 by omega))
        exact ⟨x, subset_closure hx, rfl, (hB (mem_image_of_mem c hx)).trans
          (Nat.le_mul_of_pos_right B pos)⟩
    | zero => exact ⟨0, zero_mem _, rfl, by rw [map_zero]; exact Nat.zero_le _⟩
    | add x y _ _ ihx ihy =>
      obtain ⟨r, hr, er, cr⟩ := ihx
      obtain ⟨u, hu, eu, cu⟩ := ihy
      refine ⟨r+u, add_mem hr hu, by rw [map_add, er, eu, map_add], ?_⟩
      rw [map_add, map_add, Prod.fst_add, Prod.snd_add, add_add_add_comm, Nat.mul_add]
      exact Nat.add_le_add cr cu
  refine ⟨B + c a, ?_⟩
  intro v hv
  obtain ⟨x, hx, rfl⟩ := mem_vadd_set.mp hv
  obtain ⟨y, hy, ep, bound⟩ := trim _ hx
  refine ⟨a+y, mem_vadd_set.mpr ⟨y, hy, rfl⟩, ?_, ?_⟩
  · change p (a+y) = p (a+x)
    rw [map_add, map_add, ep]
  · change c (a+y) ≤ (B+c a) * ((p (a+x)).1 + (p (a+x)).2 + 1)
    rw [map_add, map_add, Prod.fst_add, Prod.snd_add, Nat.mul_add, Nat.mul_one]
    have more := Nat.mul_le_mul (show B ≤ B+c a by omega)
      (show (p x).1+(p x).2 ≤ (p a).1+(p x).1+((p a).2+(p x).2) by omega)
    omega

/-- An additive cost can be kept linear in the two coordinates retained by
projection, even if some nonzero periods vanish under the projection. -/
theorem small_fibres (p : M →+ ℕ × ℕ) (c : M →+ ℕ) {S : Set M} (h : IsSemilinearSet S) :
    ∃ B, ∀ x ∈ S, ∃ y ∈ S, p y = p x ∧ c y ≤ B * ((p x).1 + (p x).2 + 1) := by
  obtain ⟨T, ht, lin, rfl⟩ := h
  induction T, ht using Set.Finite.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert s t _ _ ih =>
    obtain ⟨A, left⟩ := linear_small p c (lin s (mem_insert _ _))
    obtain ⟨B, right⟩ := ih fun u hu => lin u (.inr hu)
    rw [sUnion_insert]
    refine ⟨max A B, ?_⟩
    rintro x (hx | hx)
    · obtain ⟨y, hy, same, bound⟩ := left x hx
      exact ⟨y, .inl hy, same, bound.trans (Nat.mul_le_mul_right _ (le_max_left _ _))⟩
    · obtain ⟨y, hy, same, bound⟩ := right x hx
      exact ⟨y, .inr hy, same, bound.trans (Nat.mul_le_mul_right _ (le_max_right _ _))⟩

variable {G A L : Type} [AddCommMonoid G]

/-- The scale group is written additively. In a multiplicative chart the
two endpoints are fixed multiples of powers of their respective bases. -/
def Hits (E : V → V → Set M) (scale : M →+ G) (i j : V) (r u t v : G) : Set (ℕ × ℕ) :=
  {p | ∃ a, Walk E univ i j a ∧ r + p.1 • u + scale a = t + p.2 • v}

private def Witnesses (E : V → V → Set M) (scale : M →+ G) (i j : V) (r u t v : G) :
    Set ((ℕ × ℕ) × M) :=
  {p | Walk E univ i j p.2 ∧ r + p.1.1 • u + scale p.2 = t + p.1.2 • v}

private theorem witnesses [Finite V] [AddMonoid.FG M] (h : ∀ x y, IsSemilinearSet (E x y))
    (scale : M →+ G) (i j : V) (r u t v : G) :
    IsSemilinearSet (Witnesses E scale i j r u t v) := by
  let left : (ℕ × ℕ) × M →+ G :=
    { toFun := fun p => p.1.1 • u + scale p.2
      map_zero' := by simp
      map_add' := fun x y => by
        simp only [Prod.fst_add, Prod.snd_add, add_nsmul, map_add, add_add_add_comm] }
  let right : (ℕ × ℕ) × M →+ G :=
    { toFun := fun p => p.1.2 • v
      map_zero' := by simp
      map_add' := fun x y => by simp only [Prod.fst_add, Prod.snd_add, add_nsmul] }
  have matchScale := isSemilinearSet_setOfPred_eq r t left right
  have reach := (path_weights h finite_univ i j).preimage (AddMonoidHom.snd (ℕ × ℕ) M)
  simp only [Witnesses, add_assoc]
  exact reach.inter matchScale

/-- Diagonal actions with arbitrary intermediate values have a semilinear
endpoint relation even if the two scales are independent. -/
theorem semilinear [Finite V] [AddMonoid.FG M] (h : ∀ x y, IsSemilinearSet (E x y))
    (scale : M →+ G) (i j : V) (r u t v : G) :
    IsSemilinearSet (Hits E scale i j r u t v) := by
  have proj := (witnesses h scale i j r u t v).image (AddMonoidHom.fst (ℕ × ℕ) M)
  simpa [Hits, Witnesses, Set.image, Set.ext_iff] using proj

/-- A realization uses the same word at every argument in the source chart. -/
def Realizes (act : A → L → A) (chart : V → G → A) (scale : M →+ G)
    (cost : M →+ ℕ) (i j : V) (a : M) : Prop :=
  ∃ w : List L, w.length = cost a ∧
    ∀ x, w.foldl act (chart i x) = chart j (x + scale a)

private theorem Walk.word (p : Walk E s i j a)
    {act : A → L → A} {chart : V → G → A} {scale : M →+ G} {cost : M →+ ℕ}
    (edge : ∀ x y d, d ∈ E x y → Realizes act chart scale cost x y d) :
    Realizes act chart scale cost i j a := by
  induction p with
  | stay => exact ⟨[], by simp, fun _ => by simp⟩
  | edge e => exact edge _ _ _ e
  | snoc _ _ e ih =>
    obtain ⟨w, hw, pw⟩ := ih
    obtain ⟨z, hz, pz⟩ := edge _ _ _ e
    refine ⟨w ++ z, by rw [List.length_append, hw, hz, map_add], fun x => ?_⟩
    rw [List.foldl_append, pw, pz, map_add, add_assoc]

/-- Every endpoint hit can be realized by a word of linear length. -/
theorem short_word [Finite V] [AddMonoid.FG M] (h : ∀ x y, IsSemilinearSet (E x y))
    {act : A → L → A} {chart : V → G → A} {scale : M →+ G} {cost : M →+ ℕ}
    (edge : ∀ x y d, d ∈ E x y → Realizes act chart scale cost x y d) (i j : V) (r u t v : G) :
    ∃ B, ∀ n m, (n,m) ∈ Hits E scale i j r u t v →
      ∃ w : List L, w.length ≤ B * (n+m+1) ∧
        w.foldl act (chart i (r + n • u)) = chart j (t + m • v) := by
  obtain ⟨B, bound⟩ := small_fibres (AddMonoidHom.fst (ℕ × ℕ) M)
    (cost.comp (AddMonoidHom.snd (ℕ × ℕ) M)) (witnesses h scale i j r u t v)
  refine ⟨B, ?_⟩
  rintro n m ⟨a, path, hit⟩
  obtain ⟨⟨p, b⟩, ⟨walk, eq⟩, endpoints, cheap⟩ := bound ((n,m),a) ⟨path, hit⟩
  change p = (n,m) at endpoints
  subst p
  obtain ⟨w, hw, action⟩ := Walk.word walk edge
  exact ⟨w, hw.le.trans cheap, (action _).trans (congrArg (chart j) eq)⟩

end MatrixMortality.BlindClocks
