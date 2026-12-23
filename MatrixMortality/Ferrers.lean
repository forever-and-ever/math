import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Affine words as weighted Young diagrams

In time order double or, in the general case, multiply by a;
the other choice is to subtract r and divide by b. For positive
coprime a,b an integral endpoint enforces every intermediate division.
The row for a division counts the multiplications still to come.
-/

namespace MatrixMortality.Ferrers

/-- Row lengths in decreasing order, including zero rows. -/
def Fits : ℕ → List ℕ → Prop
  | _, [] => True
  | i, h :: hs => h ≤ i ∧ Fits h hs

/-- The physical word is written in time order. True multiplies. -/
def run (a b r : ℕ) : List Bool → ℚ → ℚ
  | [], x => x
  | true :: w, x => run a b r w (a * x)
  | false :: w, x => run a b r w ((x - r) / b)

/-- Read the lengths of the rows from top to bottom. -/
def rows : List Bool → List ℕ
  | [] => []
  | true :: w => rows w
  | false :: w => w.count true :: rows w

theorem rectangle (w : List Bool) :
    Fits (w.count true) (rows w) ∧ (rows w).length = w.count false := by
  induction w with
  | nil => simp [Fits, rows]
  | cons t w ih =>
    cases t with
    | false => simp [rows, Fits, ih.1, ih.2]
    | true =>
      have lift : Fits (w.count true + 1) (rows w) := by
        have old := ih.1
        cases h : rows w with
        | nil => exact trivial
        | cons d ds =>
          rw [h, Fits] at old
          exact ⟨old.1.trans (Nat.le_succ _), old.2⟩
      simpa [rows] using And.intro lift ih.2

private theorem skip (k : ℕ) (w : List Bool) :
    rows (List.replicate k true ++ w) = rows w := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.cons_append, rows, ih]

theorem outline {i : ℕ} {ds : List ℕ} (hd : Fits i ds) :
    ∃ w : List Bool, w.count true = i ∧ rows w = ds := by
  induction ds generalizing i with
  | nil =>
    exact ⟨List.replicate i true, by simp, by simpa [rows] using skip i []⟩
  | cons d ds ih =>
    obtain ⟨w, hw, shape⟩ := ih hd.2
    refine ⟨List.replicate (i - d) true ++ false :: w, ?_, ?_⟩
    · simpa [hw] using Nat.sub_add_cancel hd.1
    · rw [skip, rows, hw, shape]

/-- The sum of the weights just beyond the right edge of each row. -/
def edge (a b : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => a ^ d + b * edge a b ds

variable {a b r i j x y : ℕ}

theorem balance (hb : 0 < b) (a r : ℕ) (w : List Bool) (x : ℚ) :
    (a : ℚ) ^ w.count true * x =
      (b : ℚ) ^ w.count false * run a b r w x + r * (edge a b (rows w) : ℚ) := by
  induction w generalizing x with
  | nil => simp [run, rows, edge]
  | cons t w ih =>
    cases t with
    | true =>
      simp only [List.count_cons_self, List.count_cons_of_ne (by decide : true ≠ false),
        run, rows, pow_succ, mul_assoc]
      exact ih (a * x)
    | false =>
      have nz : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
      simp only [List.count_cons_self, List.count_cons_of_ne (by decide : false ≠ true),
        run, rows, edge, Nat.cast_add, Nat.cast_pow, Nat.cast_mul, pow_succ]
      rw [show (b : ℚ) ^ w.count false * b * run a b r w ((x - r) / b) =
        b * ((b : ℚ) ^ w.count false * run a b r w ((x - r) / b)) by ring,
        eq_sub_of_add_eq (ih ((x - r) / b)).symm]
      field_simp
      ring

theorem exact_hit (hb : 0 < b) (w : List Bool) :
    run a b r w x = y ↔
      a ^ w.count true * x = b ^ w.count false * y + r * edge a b (rows w) := by
  have nz : (b : ℚ) ^ w.count false ≠ 0 := pow_ne_zero _ (by exact_mod_cast hb.ne')
  have law := balance hb a r w x
  constructor
  · intro hit
    rw [hit] at law
    exact_mod_cast law
  · intro charges
    have rhs : (a : ℚ) ^ w.count true * x =
        (b : ℚ) ^ w.count false * y + r * (edge a b (rows w) : ℚ) := by
      exact_mod_cast charges
    exact mul_left_cancel₀ nz (add_right_cancel (law.symm.trans rhs))

/-- In reverse: divide by a only at multiples of a; multiply by b
and add r at every vertex. Indices count the two types of moves. -/
inductive Walk (a b r y : ℕ) : ℕ → ℕ → ℕ → Prop
  | stop : Walk a b r y 0 0 y
  | divide {i j x : ℕ} : Walk a b r y i j (a * x) → Walk a b r y (i + 1) j x
  | grow {i j x : ℕ} : Walk a b r y i j x → Walk a b r y i (j + 1) (b * x + r)

private theorem sound (ha : 0 < a) (cop : a.Coprime b) (w : List Bool)
    (eq : a ^ w.count true * x = b ^ w.count false * y + r * edge a b (rows w)) :
    Walk a b r y (w.count true) (w.count false) x := by
  induction w generalizing x with
  | nil =>
    have id : x = y := by simpa [rows, edge] using eq
    rw [id]
    exact .stop
  | cons t w ih =>
    cases t with
    | true =>
      simp only [List.count_cons_self, List.count_cons_of_ne (by decide : true ≠ false),
        rows, pow_succ, mul_assoc] at eq ⊢
      exact .divide (ih eq)
    | false =>
      simp only [List.count_cons_self, List.count_cons_of_ne (by decide : false ≠ true),
        rows, edge, pow_succ] at eq ⊢
      let p := a ^ w.count true
      let q := b ^ w.count false * y + r * edge a b (rows w)
      have split : p * x = p * r + b * q := by
        dsimp [p, q]
        rw [eq]
        ring
      have div : p ∣ b * q := (Nat.dvd_add_iff_right (dvd_mul_right p r)).mpr
        ⟨x, split.symm⟩
      obtain ⟨z, hz⟩ := (cop.pow_left (w.count true)).dvd_of_dvd_mul_left div
      have step : x = b * z + r := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos ha) (by
        change p * x = p * (b * z + r)
        rw [split, hz]
        ring)
      rw [step]
      exact .grow (ih hz.symm)

theorem physical (ha : 0 < a) (hb : 0 < b) (cop : a.Coprime b) :
    Walk a b r y i j x ↔ ∃ w : List Bool,
      w.count true = i ∧ w.count false = j ∧ run a b r w x = y := by
  constructor
  · intro walk
    induction walk with
    | stop => exact ⟨[], rfl, rfl, rfl⟩
    | divide _ ih =>
      obtain ⟨w, h, g, e⟩ := ih
      exact ⟨true :: w, by simp [h], by simp [g], by simpa [run] using e⟩
    | @grow i j z _ ih =>
      obtain ⟨w, h, g, e⟩ := ih
      have nz : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
      exact ⟨false :: w, by simp [h], by simp [g], by simp [run, nz, e]⟩
  · rintro ⟨w, rfl, rfl, hit⟩
    exact sound ha cop w ((exact_hit hb w).mp hit)

/-- A row of d cells has weights 1,a,…,a^(d−1). -/
def bar (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => 1 + a * bar a d

/-- Cell (p,q), counting from zero, has weight a^p b^q. -/
def mass (a b : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => bar a d + b * mass a b ds

theorem rim (ha : 0 < a) (d : ℕ) : (a - 1) * bar a d + 1 = a ^ d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  induction d with
  | zero => simp [bar]
  | succ d ih =>
    rw [bar, pow_succ, ← ih, Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring

theorem sum_edge (ha : 0 < a) (hb : 0 < b) (ds : List ℕ) :
    (b - 1) * edge a b ds + 1 = b ^ ds.length + (a - 1) * (b - 1) * mass a b ds := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  induction ds with
  | nil => simp [mass, edge]
  | cons d ds ih =>
    rw [edge, mass, List.length_cons, pow_succ, ← rim ha d]
    rw [Nat.succ_sub_one, Nat.succ_eq_add_one] at ih ⊢
    calc
      _ = (a - 1) * k * bar a d +
          (k + 1) * (k * edge a (k + 1) ds + 1) := by ring
      _ = _ := by rw [ih]; ring

theorem incidence (ha : 0 < a) (hb : 0 < b) (cop : a.Coprime b) :
    Walk a b r y i j x ↔ ∃ ds, Fits i ds ∧ ds.length = j ∧
      a ^ i * x = b ^ j * y + r * edge a b ds := by
  rw [physical ha hb cop]
  constructor
  · rintro ⟨w, rfl, rfl, hit⟩
    exact ⟨rows w, (rectangle w).1, (rectangle w).2, (exact_hit hb w).mp hit⟩
  · rintro ⟨ds, fit, rfl, eq⟩
    obtain ⟨w, rfl, form⟩ := outline fit
    have size := (rectangle w).2
    rw [form] at size
    exact ⟨w, rfl, size.symm, (exact_hit hb w).mpr (by rw [form, ← size, eq])⟩

/-- In the loosened Collatz graph, starting at y, a division by two
requires an even vertex. Tripling and adding one has no parity guard. -/
theorem loosened :
    Walk 2 3 1 y i j x ↔ ∃ ds, Fits i ds ∧ ds.length = j ∧
      2 ^ (i+1) * x + 1 = 3 ^ j * (2 * y + 1) + 2 * mass 2 3 ds := by
  rw [incidence (by decide) (by decide) (by decide)]
  refine exists_congr fun ds ↦ and_congr_right fun _ ↦ and_congr_right fun size ↦ ?_
  have edge_sum := sum_edge (by decide : 0 < 2) (by decide : 0 < 3) ds
  rw [size] at edge_sum
  rw [one_mul, pow_succ, mul_assoc, mul_left_comm, mul_add, mul_one,
    mul_left_comm (3 ^ j) 2 y]
  omega

end MatrixMortality.Ferrers
