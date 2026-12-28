import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Perm
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Constructions.SumProd

/-!
# Two ends of a local hit

A forward reset prescribes the last cell, a backward reset the first.
The middle word is free. After adjoining finite permutation labels, even
a limit of walks can still reach every open target met by varying one
connected coordinate of the starting point.
-/

namespace MatrixMortality.TwoEnds

open Set Filter
open scoped Topology

/-- The two cells are read in opposite directions. The alphabet acts
by continuous surjections on the remaining coordinates. -/
theorem splice {W C D A : Type*} [TopologicalSpace C] [TopologicalSpace D]
    [TopologicalSpace A] (join : W → W → W) (front : W → C → C) (back : W → D → D)
    (act : W → A → A)
    (forward : ∀ u v x, front (join u v) x = front v (front u x))
    (reverse : ∀ u v y, back (join u v) y = back u (back v y))
    (order : ∀ u v a, act (join u v) a = act v (act u a))
    (last : ∀ x, ∃ v, ∀ t, front v t = x) (first : ∀ y, ∃ u, ∀ t, back u t = y)
    (cont : ∀ v, Continuous (act v)) (onto : ∀ v, Function.Surjective (act v))
    (free : ∀ a, DenseRange (fun w => act w a)) (x : C) (y : D) (a : A) :
    Dense {p : C × D × A | ∃ w, front w x = p.1 ∧ back w p.2.1 = y ∧ act w a = p.2.2} := by
  refine dense_iff_inter_open.mpr fun U ho ne => ?_
  obtain ⟨⟨c, d, b⟩, hb⟩ := ne
  obtain ⟨u, hu⟩ := first y
  obtain ⟨v, hv⟩ := last c
  obtain ⟨t, ht⟩ := onto v b
  have cut : Continuous (fun z => (c, d, act v z)) :=
    continuous_const.prodMk (continuous_const.prodMk (cont v))
  obtain ⟨w, hw⟩ := (free (act u a)).exists_mem_open (ho.preimage cut)
    ⟨t, show (c, d, act v t) ∈ U from ht.symm ▸ hb⟩
  refine ⟨(c, d, act v (act w (act u a))), hw, join u (join w v), ?_, ?_, ?_⟩
  · exact (forward u _ _).trans ((forward w v _).trans (hv _))
  · exact (reverse u _ _).trans (hu _)
  · exact (order u _ _).trans (order w v _)

variable {B F : Type*} [TopologicalSpace B] [TopologicalSpace F]
  [DiscreteTopology F] [Fintype F]

/-- A walk from x to y can be made with every initial label, carrying
the labels bijectively. Different walks may give different bijections. -/
def lift (R : B × F → B × F → Prop) (x y : B) (σ : Equiv.Perm F) : Prop :=
  ∀ i, R (x, i) (y, σ i)

/-- The relation records complete paths, including the empty one. -/
structure Cover (R : B × F → B × F → Prop) : Prop where
  stay : ∀ x, R x x
  append : ∀ {x y z}, R x y → R y z → R x z
  permute : ∀ {x y}, R x y → ∃ σ, lift R x.1 y.1 σ ∧ σ x.2 = y.2
  dense : ∀ x, Dense {y | ∃ σ, lift R x y σ}
  robust : ∀ U : Set (B × F), IsOpen U → IsOpen {x | ∃ y ∈ U, R x y}

namespace Cover

variable {R : B × F → B × F → Prop}

/-- Any closed set preserved along paths is open as well, and
membership is unchanged in either direction. -/
theorem layers (h : Cover R) {S : Set (B × F)} (closed : IsClosed S)
    (keep : ∀ x y, R x y → x ∈ S → y ∈ S) :
    IsClopen S ∧ ∀ x y, R x y → (x ∈ S ↔ y ∈ S) := by
  classical
  let tags (b : B) := Finset.univ.filter fun i : F => (b, i) ∈ S
  have mem (b : B) (i : F) : i ∈ tags b ↔ (b, i) ∈ S := by simp [tags]
  have upper (b : B) : ∀ᶠ z in 𝓝 b, tags z ⊆ tags b := by
    have point (i : F) : ∀ᶠ z in 𝓝 b, i ∈ tags z → i ∈ tags b := by
      by_cases hi : (b, i) ∈ S
      · exact Eventually.of_forall fun _ _ => (mem b i).mpr hi
      have ct : Continuous (fun z : B => (z, i)) := continuous_id.prodMk continuous_const
      have miss : ∀ᶠ z in 𝓝 b, (z, i) ∉ S :=
        (closed.isOpen_compl.preimage ct).mem_nhds hi
      exact miss.mono fun z hz hz' => (hz ((mem z i).mp hz')).elim
    exact (eventually_all.mpr point).mono fun _ hz _ => hz _
  have maps {x y σ} (step : lift R x y σ) : (tags x).map σ.toEmbedding ⊆ tags y := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    exact (mem y _).mpr (keep _ _ (step j) ((mem x j).mp hj))
  have bound (x y : B) : (tags x).card ≤ (tags y).card := by
    obtain ⟨z, ⟨σ, step⟩, sub⟩ :=
      ((mem_closure_iff_frequently.mp (h.dense x y)).and_eventually (upper y)).exists
    simpa only [Finset.card_map] using Finset.card_le_card ((maps step).trans sub)
  have opened : IsOpen S := by
    refine isOpen_prod_iff.mpr fun b i hi => ?_
    let V := {z | tags z = tags b}
    have near : V ∈ 𝓝 b :=
      (upper b).mono fun z hz => Finset.eq_of_subset_of_card_le hz (bound b z)
    refine ⟨interior V, {i}, isOpen_interior, isOpen_discrete _,
      mem_interior_iff_mem_nhds.mpr near, rfl, ?_⟩
    rintro ⟨z, j⟩ ⟨hz, rfl : j = i⟩
    have eq : tags z = tags b := show z ∈ V from interior_subset hz
    exact (mem z _).mp (eq.symm ▸ (mem b _).mpr hi)
  refine ⟨⟨closed, opened⟩, fun x y path => ⟨keep _ _ path, fun hy => ?_⟩⟩
  obtain ⟨σ, step, eq⟩ := h.permute path
  have full : (tags x.1).map σ.toEmbedding = tags y.1 :=
    Finset.eq_of_subset_of_card_le (maps step) (by simpa using bound y.1 x.1)
  have hy' : σ x.2 ∈ (tags x.1).map σ.toEmbedding := by
    rw [full, eq]
    exact (mem _ _).mpr hy
  exact (mem _ _).mp (by simpa only [Finset.mem_map_equiv, Equiv.symm_apply_apply] using hy')

/-- From any limit of paths out of x, land in an open window around
a point obtained from x by varying a connected coordinate of the base.
Neither reversibility of the alphabet nor convergence of the path maps
is required. -/
theorem reset (h : Cover R) {x z : B × F} (limit : z ∈ closure {y | R x y})
    {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    {g : T → B} (cont : Continuous g) {t : T} (start : g t = x.1)
    {U : Set (B × F)} (ho : IsOpen U) {u : T} (goal : (g u, x.2) ∈ U) :
    ∃ y ∈ U, R z y := by
  let S := {w | ∃ y ∈ U, R w y}
  obtain ⟨hc, invariant⟩ := h.layers (isClosed_compl_iff.mpr (h.robust U ho))
    fun _ _ path miss ⟨y, hy, last⟩ => miss ⟨y, hy, h.append path last⟩
  have clopen : IsClopen S := by simpa only [compl_compl] using hc.compl
  have ct : Continuous (fun v => (g v, x.2)) := cont.prodMk continuous_const
  have on : (fun v => (g v, x.2)) ⁻¹' S = univ :=
    (clopen.preimage ct).eq_univ ⟨u, _, goal, h.stay _⟩
  have hx : x ∈ S := by
    have init : (g t, x.2) ∈ S := show t ∈ (fun v => (g v, x.2)) ⁻¹' S from
      on.symm ▸ mem_univ t
    exact (show (g t, x.2) = x by rw [start]) ▸ init
  refine closure_minimal (fun y hy => ?_) clopen.1 limit
  exact notMem_compl_iff.mp fun lost => (invariant _ _ hy).mpr lost hx

end Cover

section Counting

open Finset

/-- Insert any of the middle witnesses. Each failed outer pair forces a
failure at one of the two new gaps, with the unused endpoint free. -/
theorem tax {A B C : Type*} (a : Finset A) (b : Finset B) (c : Finset C)
    {holes : Finset (A × C)} {left : Finset (A × B)} {right : Finset (B × C)}
    (bounds : holes ⊆ a ×ˢ c)
    (cut : ∀ p ∈ holes, ∀ y ∈ b, (p.1, y) ∈ left ∨ (y, p.2) ∈ right) :
    holes.card * b.card ≤ left.card * c.card + right.card * a.card := by
  classical
  let l : (A × B) × C → (A × C) × B := fun p => ((p.1.1, p.2), p.1.2)
  let r : (B × C) × A → (A × C) × B := fun p => ((p.2, p.1.2), p.1.1)
  have cover : holes ×ˢ b ⊆ (left ×ˢ c).image l ∪ (right ×ˢ a).image r := by
    intro t ht
    obtain ⟨hp, hy⟩ := mem_product.mp ht
    obtain ⟨hx, hz⟩ := mem_product.mp (bounds hp)
    rcases cut _ hp _ hy with miss | miss
    · exact mem_union_left _ (mem_image.mpr ⟨((t.1.1, t.2), t.1.2),
        mem_product.mpr ⟨miss, hz⟩, rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨((t.2, t.1.2), t.1.1),
        mem_product.mpr ⟨miss, hx⟩, rfl⟩)
  have bound := (Finset.card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))
  simpa only [card_product] using bound

/-- Amplify a single miss x → y. The two outer sets index successors
and predecessors respectively. Every middle point must expose one of the
two failures, no matter which two outer points are chosen. -/
theorem spread {P : Type*} (hit : P → P → Prop)
    (compose : ∀ {x y z}, hit x y → hit y z → hit x z)
    {x y : P} (miss : ¬hit x y) (a b c : Finset P)
    (after : ∀ p ∈ a, hit x p) (before : ∀ q ∈ c, hit q y)
    (same : a.card = c.card) (pos : 0 < a.card)
    (bad : Finset (P × P)) (first : ∀ p ∈ a, ∀ z ∈ b, ¬hit p z → (p, z) ∈ bad)
    (last : ∀ z ∈ b, ∀ q ∈ c, ¬hit z q → (z, q) ∈ bad) :
    a.card * b.card ≤ 2 * bad.card := by
  have gap : ∀ t ∈ a ×ˢ c, ∀ z ∈ b, (t.1, z) ∈ bad ∨ (z, t.2) ∈ bad := by
    intro t ht z hz
    obtain ⟨hp, hq⟩ := mem_product.mp ht
    by_cases h : hit t.1 z
    · exact Or.inr (last z hz _ hq fun k =>
        miss (compose (after _ hp) (compose h (compose k (before _ hq)))))
    · exact Or.inl (first _ hp z hz h)
  have bound := tax a b c (Finset.Subset.refl _) gap
  rw [card_product, ← same, Nat.mul_right_comm, ← Nat.add_mul, ← Nat.two_mul] at bound
  exact Nat.le_of_mul_le_mul_right bound pos

end Counting

end MatrixMortality.TwoEnds
