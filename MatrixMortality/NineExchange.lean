import MatrixMortality.Squareless
import Mathlib.Data.Fin.VecNotation

/-!
# A square-free exchange of nine intervals

The domain and image partitions are given by integer coordinates in
the basis (α, 1) of the golden rotation lattice. Each step collects a
fixed even number of rotation steps with a fixed even winding.
-/

namespace MatrixMortality.NineExchange

open Squareless Set

noncomputable section

/-- Rotation lattice coordinates, in the order (α, 1). -/
abbrev Site := ℤ × ℤ

/-- Domain cuts in increasing order. -/
def gate : Fin 10 → Site :=
  ![(0, 0), (-3, 2), (-11, 7), (-6, 4), (-1, 1), (-4, 3), (-2, 2), (-10, 7), (-5, 4), (0, 1)]

/-- Image cuts in increasing order. -/
def dock : Fin 10 → Site :=
  ![(0, 0), (5, -3), (10, -6), (2, -1), (4, -2), (1, 0), (6, -3), (11, -6), (3, -1), (0, 1)]

/-- Half of the rotation time and half of the winding number. -/
def toll : Fin 9 → ℕ × ℤ :=
  ![(2, 1), (7, 4), (8, 5), (3, 2), (2, 1), (3, 2), (6, 4), (8, 5), (3, 2)]

/-- Destination index of each interval, numbered from zero. -/
def rank : Fin 9 → Fin 9 := ![4, 7, 1, 0, 8, 3, 2, 6, 5]

/-- Position of a lattice point. -/
def point (z : Site) : ℝ := z.1 * turn + z.2

/-- Translation on one piece. -/
def step (i : Fin 9) : ℝ := 2 * ((toll i).1 * turn - (toll i).2)

/-- Computable enclosure in thousandths. -/
private def lo (z : Site) : ℤ :=
  1000 * z.2 + if 0 ≤ z.1 then 618 * z.1 else 619 * z.1

private def hi (z : Site) : ℤ :=
  1000 * z.2 + if 0 ≤ z.1 then 619 * z.1 else 618 * z.1

private theorem bound (z : Site) : (lo z : ℝ) ≤ 1000 * point z ∧ 1000 * point z ≤ hi z := by
  unfold point hi lo
  by_cases h : 0 ≤ z.1
  · have h' : (0 : ℝ) ≤ z.1 := by exact_mod_cast h
    rw [if_pos h, if_pos h]
    push_cast
    constructor
    · nlinarith [squeeze.1]
    · nlinarith [squeeze.2]
  · have h' : (z.1 : ℝ) < 0 := by exact_mod_cast lt_of_not_ge h
    rw [if_neg h, if_neg h]
    push_cast
    constructor
    · nlinarith [squeeze.2]
    · nlinarith [squeeze.1]

private theorem separate {a b : Site} (h : hi a < lo b) : point a < point b := by
  have h' : (hi a : ℝ) < lo b := by exact_mod_cast h
  linarith [(bound a).2, (bound b).1]

private def slide (i : Fin 9) (a : Site) : Site :=
  (a.1 + 2 * (toll i).1, a.2 - 2 * (toll i).2)

private theorem slide_point (i : Fin 9) (a : Site) :
    point (slide i a) = point a + step i := by
  unfold point slide step
  push_cast
  ring

private def drift (a : Site) (t : ℕ) : Site := (a.1 + t, a.2)

private theorem drift_point (a : Site) (t : ℕ) : point (drift a t) = point a + t * turn := by
  unfold point drift
  push_cast
  ring

/-- A half-open strip does not cross an integer. -/
private def whole (a b : Site) : Prop := hi b ≤ 1000 * (lo a / 1000 + 1)

private theorem sweep {a b : Site} (h : whole a b) {x : ℝ}
    (left : point a ≤ x) (right : x < point b) :
    x - ↑(lo a / 1000 : ℤ) ∈ Ico (0 : ℝ) 1 := by
  have low : (↑(lo a / 1000 : ℤ) : ℝ) * 1000 ≤ lo a := by
    exact_mod_cast Int.ediv_mul_le (lo a) (by decide : (1000 : ℤ) ≠ 0)
  have high : (hi b : ℝ) ≤ 1000 * (↑(lo a / 1000 : ℤ) + (1 : ℝ)) := by
    unfold whole at h
    exact_mod_cast h
  exact ⟨by linarith [(bound a).1], by linarith [(bound b).2]⟩

/-- Half-open piece with index i for a given list of cuts. -/
def cell (d : Fin 10 → Site) (i : Fin 9) : Set ℝ :=
  Ico (point (d i.castSucc)) (point (d i.succ))

theorem ordered : StrictMono (point ∘ gate) ∧ StrictMono (point ∘ dock) := by
  have a : ∀ i : Fin 9, hi (gate i.castSucc) < lo (gate i.succ) := by decide
  have b : ∀ i : Fin 9, hi (dock i.castSucc) < lo (dock i.succ) := by decide
  exact ⟨Fin.strictMono_iff_lt_succ.mpr (fun i ↦ separate (a i)),
    Fin.strictMono_iff_lt_succ.mpr (fun i ↦ separate (b i))⟩

theorem placement (i : Fin 9) :
    point (gate i.castSucc) + step i = point (dock (rank i).castSucc) ∧
    point (gate i.succ) + step i = point (dock (rank i).succ) := by
  have tab : ∀ j : Fin 9, slide j (gate j.castSucc) = dock (rank j).castSucc ∧
      slide j (gate j.succ) = dock (rank j).succ := by decide
  rw [← slide_point, ← slide_point, (tab i).1, (tab i).2]
  exact ⟨rfl, rfl⟩

theorem permutation : Function.Bijective rank := by
  have pairs : ∀ i j, rank i = rank j → i = j := by decide
  have covers : ∀ j, ∃ i, rank i = j := by decide
  exact ⟨fun {i j} ↦ pairs i j, covers⟩

theorem jumps (i : Fin 8) : step i.castSucc ≠ step i.succ := by
  let move (j : Fin 9) := slide j (0, 0)
  have tab : ∀ j : Fin 8, hi (move j.castSucc) < lo (move j.succ) ∨
      hi (move j.succ) < lo (move j.castSucc) := by
    unfold move
    decide
  have ne : point (move i.castSucc) ≠ point (move i.succ) :=
    (tab i).elim (fun h ↦ (separate h).ne) (fun h ↦ (separate h).ne')
  unfold move at ne
  rw [slide_point, slide_point] at ne
  exact fun h ↦ ne (congrArg _ h)

private theorem time_pos (i : Fin 9) : 0 < (toll i).1 := by
  have tab : ∀ j : Fin 9, 0 < (toll j).1 := by decide
  exact tab i

private theorem strip {i : Fin 9} {x y : ℝ} (left : x ∈ cell gate i)
    (right : y ∈ cell gate i) : Match x y (toll i).1 := by
  have tab : ∀ j : Fin 9, ∀ t : Fin (2 * (toll j).1),
      whole (drift (gate j.castSucc) t) (drift (gate j.succ) t) := by
    unfold whole
    decide +kernel
  intro t ht
  have safe := tab i ⟨t, ht⟩
  refine ⟨lo (drift (gate i.castSucc) t) / 1000, ?_, ?_⟩
  · exact sweep safe (by rw [drift_point]; exact add_le_add_left left.1 _)
      (by rw [drift_point]; exact add_lt_add_left left.2 _)
  · exact sweep safe (by rw [drift_point]; exact add_le_add_left right.1 _)
      (by rw [drift_point]; exact add_lt_add_left right.2 _)

private theorem unique {d : Fin 10 → Site} (mono : StrictMono (point ∘ d))
    {i j : Fin 9} {x : ℝ} (a : x ∈ cell d i) (b : x ∈ cell d j) : i = j := by
  have less : i.castSucc < j.succ := mono.lt_iff_lt.mp (a.1.trans_lt b.2)
  have more : j.castSucc < i.succ := mono.lt_iff_lt.mp (b.1.trans_lt a.2)
  change i.val < j.val + 1 at less
  change j.val < i.val + 1 at more
  exact Fin.ext (by omega)

private theorem cover {d : Fin 10 → Site} (beg : d 0 = (0, 0)) (last : d 9 = (0, 1))
    {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : ∃ i, x ∈ cell d i := by
  have aux (j : Fin 10) (lt : x < point (d j)) : ∃ i, x ∈ cell d i := by
    induction j using Fin.induction with
    | zero =>
      have h : x < 0 := by simpa [beg, point] using lt
      exact False.elim (hx.1.not_gt h)
    | succ i ih =>
      exact (lt_or_ge x (point (d i.castSucc))).elim ih (fun le ↦ ⟨i, le, lt⟩)
  exact aux 9 (by simpa [last, point] using hx.2)

private theorem inside {d : Fin 10 → Site} (beg : d 0 = (0, 0)) (last : d 9 = (0, 1))
    (mono : StrictMono (point ∘ d)) {i : Fin 9} {x : ℝ} (hx : x ∈ cell d i) :
    x ∈ Ico (0 : ℝ) 1 := by
  have l : point (d 0) ≤ x := (mono.monotone (Fin.zero_le _)).trans hx.1
  have r : x < point (d 9) :=
    hx.2.trans_le (mono.monotone (Fin.le_last i.succ))
  simpa [beg, last, point] using And.intro l r

/-- Natural coding, one symbol for each domain interval. -/
def mark (x : ℝ) : Fin 9 :=
  if h : x ∈ Ico (0 : ℝ) 1 then (cover (d := gate) rfl rfl h).choose else 0

theorem at_mark {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : x ∈ cell gate (mark x) := by
  rw [mark, dif_pos hx]
  exact (cover (d := gate) rfl rfl hx).choose_spec

theorem on_cell {i : Fin 9} {x : ℝ} (h : x ∈ cell gate i) : mark x = i :=
  unique ordered.1 (at_mark (inside rfl rfl ordered.1 h)) h

/-- Exchange by translation; only the restriction to [0,1) is used. -/
def cut (x : ℝ) : ℝ := x + step (mark x)

private theorem shifted {x : ℝ} {i : Fin 9} :
    x + step i ∈ cell dock (rank i) ↔ x ∈ cell gate i := by
  unfold cell
  rw [← (placement i).1, ← (placement i).2]
  simp only [mem_Ico, add_le_add_iff_right, add_lt_add_iff_right]

private theorem image {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    cut x ∈ cell dock (rank (mark x)) := shifted.mpr (at_mark hx)

theorem exchange : BijOn cut (Ico (0 : ℝ) 1) (Ico (0 : ℝ) 1) := by
  refine ⟨fun _ hx ↦ inside rfl rfl ordered.2 (image hx), ?_, ?_⟩
  · intro x hx y hy eq
    have same := permutation.1 (unique ordered.2 (image hx) (eq.symm ▸ image hy))
    unfold cut at eq
    rw [same] at eq
    exact add_right_cancel eq
  · intro y hy
    obtain ⟨j, cellY⟩ := cover (d := dock) rfl rfl hy
    obtain ⟨i, rfl⟩ := permutation.2 j
    have domain : y - step i ∈ cell gate i :=
      shifted.mp (by rw [sub_add_cancel]; exact cellY)
    refine ⟨_, inside rfl rfl ordered.1 domain, ?_⟩
    rw [cut, on_cell domain, sub_add_cancel]

/-- No positive iterate connects two interior cuts. With bijectivity this
says their backward orbits are infinite and pairwise disjoint. -/
theorem keane (i j : Fin 8) (n : ℕ) :
    cut^[n + 1] (point (gate i.succ.castSucc)) ≠ point (gate j.succ.castSucc) := by
  have forward (r : ℕ) : ∃ a : ℕ, ∃ b : ℤ,
      cut^[r + 1] (point (gate i.succ.castSucc)) = a * turn + b := by
    induction r with
    | zero =>
      have left : point (gate i.succ.castSucc) ∈ cell gate i.succ :=
        ⟨le_rfl, ordered.1 Fin.castSucc_lt_succ⟩
      let s := dock (rank i.succ).castSucc
      have nonneg : ∀ l : Fin 9, 0 ≤ (dock l.castSucc).1 := by decide
      refine ⟨s.1.toNat, s.2, ?_⟩
      rw [Function.iterate_one, cut, on_cell left, (placement i.succ).1]
      change point s = _
      have hs : 0 ≤ s.1 := nonneg _
      rw [point, ← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg hs]
    | succ r ih =>
      obtain ⟨a, b, h⟩ := ih
      let w := mark (a * turn + b)
      refine ⟨a + 2 * (toll w).1, b - 2 * (toll w).2, ?_⟩
      rw [Function.iterate_succ_apply' cut (r + 1), h, cut]
      change (a : ℝ) * turn + b + step w = _
      unfold step
      push_cast
      ring
  obtain ⟨a, b, h⟩ := forward n
  let s := gate j.succ.castSucc
  have neg : s.1 < 0 := by
    have check : ∀ l : Fin 8, (gate l.succ.castSucc).1 < 0 := by decide
    exact check j
  intro eq
  refine irrational (m := (↑a - s.1 : ℤ).toNat) (by omega) (s.2 - b) ?_
  rw [h] at eq
  change (a : ℝ) * turn + b = (s.1 : ℝ) * turn + s.2 at eq
  rw [Int.cast_sub, ← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (by omega)]
  push_cast
  linear_combination eq

private theorem append {x y : ℝ} {m n : ℕ} (k : ℤ) (first : Match x y m)
    (later : Match (x + 2 * (m * turn - k)) (y + 2 * (m * turn - k)) n) :
    Match x y (m + n) := by
  intro i hi
  by_cases front : i < 2 * m
  · exact first i front
  · have sub : 2 * m ≤ i := Nat.le_of_not_lt front
    obtain ⟨j, a, b⟩ := later (i - 2 * m) (by omega)
    have glue (z : ℝ) :
        z + i * turn - ↑(2 * k + j) =
          z + 2 * (m * turn - k) + ↑(i - 2 * m) * turn - j := by
      rw [Nat.cast_sub sub]
      push_cast
      ring
    exact ⟨2 * k + j, by rw [glue]; exact a, by rw [glue]; exact b⟩

private theorem expand {x y : ℝ} {p : ℕ}
    (hx : x ∈ Ico (0 : ℝ) 1) (hy : y ∈ Ico (0 : ℝ) 1)
    (copy : ∀ i : ℕ, i < p → mark (cut^[i] x) = mark (cut^[i] y)) :
    ∃ m : ℕ, ∃ k : ℤ, p ≤ m ∧ Match x y m ∧ cut^[p] x = x + 2 * (m * turn - k) := by
  induction p generalizing x y with
  | zero =>
    exact ⟨0, 0, le_rfl, fun i hi ↦ False.elim (by omega), by simp⟩
  | succ p ih =>
    have first : mark x = mark y := copy 0 (Nat.succ_pos p)
    have rest (i : ℕ) (hi : i < p) :
        mark (cut^[i] (cut x)) = mark (cut^[i] (cut y)) := by
      simpa only [Function.iterate_succ_apply] using copy (i+1) (by omega)
    obtain ⟨m, k, size, path, endAt⟩ := ih (exchange.1 hx) (exchange.1 hy) rest
    let j := mark x
    refine ⟨(toll j).1 + m, (toll j).2 + k, ?_, ?_, ?_⟩
    · have pos := time_pos j
      omega
    · have left := at_mark hx
      have right := at_mark hy
      rw [← first] at right
      unfold cut at path
      rw [← first] at path
      exact append (toll j).2 (strip left right) path
    · rw [Function.iterate_succ_apply, endAt]
      change x + step j + _ = _
      unfold step
      push_cast
      ring

/-- No block of positive length ever repeats immediately in the
natural coding, including orbits starting exactly at a cut. -/
theorem square_free {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) {p : ℕ} (hp : 0 < p) :
    ¬ ∀ i : ℕ, i < p → mark (cut^[i] x) = mark (cut^[p + i] x) := by
  intro square
  have copy (i : ℕ) (hi : i < p) :
      mark (cut^[i] x) = mark (cut^[i] (cut^[p] x)) := by
    rw [← Function.iterate_add_apply, Nat.add_comm]
    exact square i hi
  obtain ⟨m, k, size, path, stepEq⟩ := expand hx (exchange.1.iterate p hx) copy
  exact clash (hp.trans_le size) k path (by linarith)

end

end MatrixMortality.NineExchange
