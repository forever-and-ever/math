import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# One denominator depth for all heights

The tower at depth n allows grids of mesh p⁻ⁿ on both shear axes.
Its union can connect a pair without any uniformity in the pair.
Local height descent on two compact direction spaces makes one
depth suffice. In the forward direction only the part reached after
an initial correction needs to support descent.
-/

namespace MatrixMortality.PrimeDepth

/-- Reachability on nested alphabets, including the empty word. -/
structure Tower (X : Type*) where
  /-- All forward hits at the given depth. -/
  hit : ℕ → X → X → Prop
  stay : ∀ n x, hit n x x
  join : ∀ {n x y z}, hit n x y → hit n y z → hit n x z
  lift : ∀ {i j x y}, i ≤ j → hit i x y → hit j x y

variable {X Y Z : Type*}

/-- Read a tower from the target. -/
def Tower.back (T : Tower X) : Tower X where
  hit n x y := T.hit n y x
  stay := T.stay
  join a b := T.join b a
  lift := T.lift

/-- A hit with depth allowed to depend on both endpoints. -/
def Tower.link (T : Tower X) (x y : X) : Prop := ∃ n, T.hit n x y

private theorem chain {T : Tower X} {x y z : X} (a : T.link x y) (b : T.link y z) :
    T.link x z := by
  obtain ⟨i, u⟩ := a
  obtain ⟨j, v⟩ := b
  exact ⟨max i j, T.join (T.lift (le_max_left i j) u) (T.lift (le_max_right i j) v)⟩

variable [TopologicalSpace Y] [TopologicalSpace Z]

/-- At each direction a bounded depth suffices locally, with bounded
exceptional height. Only the component reached by the entry step
has to be preserved by the descent. -/
structure Descent (T : Tower X) (height : X → ℕ) (Y : Type*) [TopologicalSpace Y] where
  /-- Input set for the height induction. -/
  region : Set X
  /-- Observation used to select a local list of words. -/
  view : X → Y
  enter : ∃ n, ∀ x, ∃ y ∈ region, T.hit n x y
  cover : ∀ y : Y, ∃ n, y ∈ interior {z | ∀ x ∈ region, view x = z → n < height x →
    ∃ u ∈ region, T.hit n x u ∧ height u < height x}

variable {T : Tower X} {height : X → ℕ} [CompactSpace Y] [CompactSpace Z]

private theorem drain (D : Descent T height Y) :
    ∃ n, ∀ x, ∃ y, T.hit n x y ∧ height y ≤ n := by
  let patches (n : ℕ) := {z | ∀ x ∈ D.region, D.view x = z → n < height x →
    ∃ u ∈ D.region, T.hit n x u ∧ height u < height x}
  have mono : Monotone patches := by
    intro i j le z hz x hx here high
    obtain ⟨u, hu, move, drop⟩ := hz x hx here (lt_of_le_of_lt le high)
    exact ⟨u, hu, T.lift le move, drop⟩
  have cover : Set.univ ⊆ ⋃ n, interior (patches n) :=
    fun z _ => Set.mem_iUnion.mpr (D.cover z)
  obtain ⟨k, hk⟩ := isCompact_univ.elim_directed_cover _ (fun _ => isOpen_interior) cover
    (fun i j => ⟨max i j, interior_mono (mono (le_max_left i j)),
      interior_mono (mono (le_max_right i j))⟩)
  have shrink (n : ℕ) (x : X) (hx : x ∈ D.region) (eq : height x = n) :
      ∃ y, T.hit k x y ∧ height y ≤ k := by
    induction n using Nat.strong_induction_on generalizing x with
    | h n ih =>
      rcases le_or_gt (height x) k with low | high
      · exact ⟨x, T.stay k x, low⟩
      · have patch : D.view x ∈ patches k := interior_subset (hk (Set.mem_univ _))
        obtain ⟨u, hu, move, drop⟩ := patch x hx rfl high
        obtain ⟨y, tail, low⟩ := ih (height u) (drop.trans_eq eq) u hu rfl
        exact ⟨y, T.join move tail, low⟩
  obtain ⟨i, enter⟩ := D.enter
  refine ⟨max i k, fun x => ?_⟩
  obtain ⟨u, hu, step⟩ := enter x
  obtain ⟨y, path, low⟩ := shrink _ u hu rfl
  exact ⟨y, T.join (T.lift (le_max_left i k) step) (T.lift (le_max_right i k) path),
    low.trans (le_max_right i k)⟩

/-- If hits in the union are reversible on points, local descent
in both directions gives one depth for all hits in the union. -/
theorem uniform (finite : ∀ n, {x | height x ≤ n}.Finite)
    (rev : ∀ {x y}, T.link x y → T.link y x)
    (src : Descent T height Y) (dst : Descent T.back height Z) :
    ∃ n, ∀ x y, T.link x y → T.hit n x y := by
  obtain ⟨i, left⟩ := drain src
  obtain ⟨j, right⟩ := drain dst
  have point (pair : X × X) : ∃ n, T.link pair.1 pair.2 → T.hit n pair.1 pair.2 := by
    by_cases connected : T.link pair.1 pair.2
    · obtain ⟨n, hn⟩ := connected
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h => (connected h).elim⟩
  choose depth join using point
  obtain ⟨k, bound⟩ := (((finite i).prod (finite j)).image depth).bddAbove
  refine ⟨max k (max i j), fun x y hit => ?_⟩
  obtain ⟨u, before, hu⟩ := left x
  obtain ⟨v, after, hv⟩ := right y
  have between : T.link u v :=
    chain (rev ⟨i, before⟩) (chain hit (rev ⟨j, after⟩))
  have limit : depth (u,v) ≤ k := bound ⟨(u,v), ⟨hu, hv⟩, rfl⟩
  have mid := T.lift (limit.trans (le_max_left k (max i j))) (join (u,v) between)
  have front := T.lift ((le_max_left i j).trans (le_max_right k _)) before
  have last := T.lift ((le_max_right i j).trans (le_max_right k _)) (show T.hit j v y from after)
  exact T.join front (T.join mid last)

section Coordinates

variable {K : Type*}

/-- Horizontal shear, with signed coefficient. -/
def upper [Semiring K] (u : K) (v : K × K) := (v.1 + u*v.2, v.2)

/-- Vertical shear, with signed coefficient. -/
def lower [Semiring K] (u : K) (v : K × K) := (v.1, v.2 + u*v.1)

/-- Common rescaling of a column. -/
def scale [Semiring K] (u : K) (v : K × K) := (u*v.1, u*v.2)

variable [Field K]

/-- Undo three shifts. With P = H J² and J l = 1 + m C v the
scaled coordinates have polynomial coefficients in the integer
parameters. The last shift removes the remaining denominator. -/
theorem undo (a b m C k v l : K) {H J : K} (h : H ≠ 0) (j : J ≠ 0)
    (lift : J*l = 1+m*C*v) :
    let E := (H*J+m*C*k)*a-C*(H*J^2)*b
    let B := l*(H*J^2)*b-(H*m*v+l*m*k)*a
    scale (H*J) (lower (-(m*v/J)) (upper (-(C*J)) (lower (-(m*k/(H*J^2))) (a,b)))) =
      (E,B) ∧ C*B+l*E = H*a := by
  constructor
  · unfold lower upper scale
    refine Prod.ext ?_ ?_
    · dsimp
      field_simp
      ring
    · dsimp
      field_simp
      linear_combination (m*k*a-H*J^2*b) * lift
  · linear_combination H*a * lift

/-- The same forward word acts on a real column and a column at the
finite place. After the middle shift the factor J is common to the
two coefficients of the bottom row. -/
theorem advance (a b u t d F J : K) (step : F*J*t = J*d-1) :
    upper u (lower (F*J) (upper t (a,b))) =
      (a+t*b+u*J*(F*a+d*b), J*(F*a+d*b)) := by
  unfold lower upper
  refine Prod.ext ?_ ?_
  · dsimp
    linear_combination u*b * step
  · dsimp
    linear_combination b * step

/-- The rational-slope loop and its inverse have opposite changes
after normalization. The same bias controls every weighted sum of
the two coordinates. -/
theorem bias (x y : K) {P J : K} (p : P ≠ 0) (j : J ≠ 0) :
    let U := (P-J)/P
    let L := (P-1)/J
    let D := P*L
    let A := P^2-1-D
    scale P (upper (1-J) (lower (-L) (upper (-U) (x,y)))) =
        (x+A*(x-y), y-D*(x-y)) ∧
      scale P (upper U (lower L (upper (J-1) (x,y)))) =
        (P^2*x-A*(x-y), P^2*y+D*(x-y)) := by
  unfold upper lower scale
  constructor
  · refine Prod.ext ?_ ?_
    · dsimp
      field_simp
      ring
    · dsimp
      field_simp
      ring
  · refine Prod.ext ?_ ?_
    · dsimp
      field_simp
      ring
    · dsimp
      field_simp
      ring

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- A short residue above the real slope suffices. Finish by one
integer lower subtraction, retaining strict positivity. -/
theorem cut [FloorSemiring K] {m C H l a E B ε : K}
    (ha : 0 < a) (mc : 0 < m) (cc : 0 < C) (hl : 0 < l)
    (small : (m+1)*ε < 1) (large : l*ε < H)
    (pos : 0 < E) (tiny : E < ε*a) (tail : C*B+l*E = H*a) :
    ∃ n : ℕ, 0 < B-n*m*E ∧ E+(B-n*m*E) < a := by
  have bound : l*E < H*a := by
    calc
      l*E < l*(ε*a) := mul_lt_mul_of_pos_left tiny hl
      _ = l*ε*a := (mul_assoc _ _ _).symm
      _ < H*a := mul_lt_mul_of_pos_right large ha
  have bpos : 0 < B := pos_of_mul_pos_right (by linarith only [tail, bound] : 0 < C*B) cc.le
  have step := mul_pos mc pos
  let r := B/(m*E)
  have live : 0 < ⌈r⌉₊ := Nat.ceil_pos.mpr (div_pos bpos step)
  let n := ⌈r⌉₊ - 1
  have lo : (n : K) < r := Nat.lt_ceil.mp (Nat.sub_lt live Nat.one_pos)
  have hi : r ≤ (n : K)+1 := by
    have eq : n+1 = ⌈r⌉₊ := Nat.sub_add_cancel live
    simpa only [← Nat.cast_one (R := K), ← Nat.cast_add, eq] using Nat.le_ceil r
  have left := (lt_div_iff₀ step).mp lo
  have right := (div_le_iff₀ step).mp hi
  have size : (m+1)*E < a := by
    calc
      (m+1)*E < (m+1)*(ε*a) := mul_lt_mul_of_pos_left tiny (add_pos mc one_pos)
      _ = (m+1)*ε*a := (mul_assoc _ _ _).symm
      _ < 1*a := mul_lt_mul_of_pos_right small ha
      _ = a := one_mul a
  exact ⟨n, by linarith only [left], by linarith only [right, size]⟩

end Coordinates

end MatrixMortality.PrimeDepth
