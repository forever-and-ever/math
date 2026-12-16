import MatrixMortality.ReciprocalClock

/-!
# The nine coefficients seen by a digit

The two delays act on a single stream, without resetting at row ends.
The colour of a site is its absolute address modulo eleven.
-/

namespace MatrixMortality.Reciprocal

/-- Offsets are listed by increasing vertical lag and then horizontal lag. -/
def square (x : Fin 9 → ℤ) : ℤ :=
  x 0 - 2*x 1 + x 2 + 2*x 3 - 4*x 4 + 2*x 5 + x 6 - 2*x 7 + x 8

/-- Distance back to one slot of the window. -/
def offset (a n : ℕ) (j : Fin 9) := (j.val/3)*n + (j.val%3)*a

/-- Zero means a missing neighbour. -/
def code (c : ℕ) : ℤ := if c = 0 then 0 else 64^c

/-- Nine tile labels with zero for a missing position. -/
abbrev Window := Fin 9 → ℕ

/-- Each present tile has the colour prescribed by its offset. -/
def Window.coloured (t : ℕ) (x : Window) : Prop :=
  ∀ j, x j ≠ 0 → (x j + j.val) % 11 = t % 11

/-- Pack all nine labels into one signed digit. -/
def Window.value (x : Window) := square (fun j => code (x j))

private def indicator (c : ℕ) : Tape := fun i => if c = 0 then 0 else if c = i then 1 else 0

private def dots (x : Window) : Tape := fun i => square (fun j => indicator (x j) i)

private theorem lit (l c : ℕ) : Trace 64 l (code c) (indicator c) := by
  by_cases z : c = 0
  · rw [code, if_pos z]
    have eq : indicator c = (0 : ℤ) • head := funext fun i => by simp [indicator, z]
    rw [eq]
    simpa using (Trace.head 64 l).scale 0
  · have eq : indicator c = delay c head := by
      funext i
      simp only [indicator, if_neg z, delay, head]
      split_ifs <;> omega
    rw [code, if_neg z, eq]
    simpa using (Trace.head 64 l).delay c

private theorem lit_square (l : ℕ) (x : Window) : Trace 64 l (Window.value x) (dots x) := by
  have two (j : Fin 9) := (lit l (x j)).scale 2
  have first := ((lit l (x 0)).sub (two 1)).add (lit l (x 2))
  have middle := ((first.add (two 3)).sub ((lit l (x 4)).scale 4)).add (two 5)
  exact ((middle.add (lit l (x 6))).sub (two 7)).add (lit l (x 8))

private theorem dots_bound (x : Window) (i : ℕ) : |dots x i| ≤ 16 := by
  have unit (j : Fin 9) : 0 ≤ indicator (x j) i ∧ indicator (x j) i ≤ 1 := by
    simp only [indicator]
    split_ifs <;> omega
  obtain ⟨_, _⟩ := unit 0
  have a := unit 1
  have b := unit 2
  have c := unit 3
  have d := unit 4
  have e := unit 5
  have f := unit 6
  have g := unit 7
  have h := unit 8
  rw [dots, square, abs_le]
  omega

private theorem read_dot {x y : Window} (same : Window.value x = Window.value y)
    (i : ℕ) : dots x i = dots y i := by
  have h := (lit_square (i+1) x).sub (lit_square (i+1) y)
  have small (j : ℕ) (_ : j < i+1) : |(dots x - dots y) j| < 64 := by
    have a := abs_le.mp (dots_bound x j)
    have b := abs_le.mp (dots_bound y j)
    rw [Pi.sub_apply, abs_lt]
    omega
  exact sub_eq_zero.mp (h.clear (by decide) (by rw [same, sub_self]; exact dvd_zero _)
    small i (by omega))

private theorem alone {x : Window} {t i : ℕ} (ok : Window.coloured t x)
    (j : Fin 9) (match₀ : (i+j.val)%11 = t%11) :
    dots x i = square (fun k => if k = j then indicator (x j) i else 0) := by
  have eq : (fun k => indicator (x k) i) =
      (fun k => if k = j then indicator (x j) i else 0) := by
    funext k
    by_cases same : k = j
    · simp [same]
    rw [if_neg same, indicator]
    split
    next _ => rfl
    next nonzero =>
      have hue := ok k nonzero
      rw [if_neg (show x k ≠ i by omega)]
  rw [dots, eq]

private theorem recover {x y : Window} {t : ℕ}
    (a : Window.coloured t x) (b : Window.coloured t y)
    (same : Window.value x = Window.value y) (j : Fin 9) (nz : x j ≠ 0) : y j = x j := by
  have eq := read_dot same (x j)
  rw [alone a j (a j nz), alone b j (a j nz)] at eq
  by_contra bad
  have lit₁ : indicator (x j) (x j) = 1 := by simp [indicator, nz]
  have dark : indicator (y j) (x j) = 0 := by simp [indicator, bad]
  rw [lit₁, dark] at eq
  have live : ∀ r : Fin 9, square (fun k => if k = r then 1 else 0) ≠
      square (fun k => if k = r then 0 else 0) := by decide
  exact live j eq

theorem Window.unique {x y : Window} {t : ℕ}
    (a : Window.coloured t x) (b : Window.coloured t y)
    (same : Window.value x = Window.value y) : x = y := by
  funext j
  by_cases nz : x j ≠ 0
  · exact (recover a b same j nz).symm
  by_cases ne : y j ≠ 0
  · exact recover b a same.symm j ne
  omega

namespace Mask

variable (s : Mask) {w : Tape}

theorem local_test (join : s.u = s.n + s.a) (w : Tape) (i : ℕ) :
    s.act (s.act w) i = square (fun j => delay (offset s.a s.n j) w i) := by
  have factor (g : Tape) : s.act g = g - delay s.a g + delay s.n g -
      delay s.a (delay s.n g) := by
    rw [act, join, Nat.add_comm s.n s.a, delay_add]
  have distribute (r : ℕ) : delay r (s.act w) = s.act (delay r w) := (s.commute r w).symm
  rw [factor (s.act w), distribute, distribute, ← s.commute s.a (delay s.n w)]
  simp only [factor, Pi.add_apply, Pi.sub_apply, square, ← delay_add]
  have zero : delay 0 w = w := funext fun i => by simp [delay]
  norm_num [offset, zero]
  ring_nf

/-- Every nonzero tile carries its address modulo eleven. -/
def Painted (tiles : ℕ → ℕ) := ∀ i, tiles i ≠ 0 → tiles i % 11 = i % 11

/-- Read the actual neighbourhood with zero extension before the stream. -/
def view (tiles : ℕ → ℕ) (t : ℕ) : Window := fun j =>
  if offset s.a s.n j ≤ t then tiles (t-offset s.a s.n j) else 0

theorem colour (a : s.a%11 = 1) (n : s.n%11 = 3) {tiles : ℕ → ℕ} (ok : Painted tiles)
    (t : ℕ) : Window.coloured t (s.view tiles t) := by
  intro j nz
  have phase : offset s.a s.n j % 11 = j.val := by
    rw [offset, Nat.add_mod, Nat.mul_mod _ s.n, Nat.mul_mod _ s.a, a, n]
    omega
  simp only [view] at nz ⊢
  split
  next le =>
    have hue := ok (t-offset s.a s.n j) (by simpa [le] using nz)
    omega
  next lt => simp [lt] at nz

/-- Encode every tile of a stream. -/
def paint (tiles : ℕ → ℕ) : Tape := fun i => code (tiles i)

theorem stamp (join : s.u = s.n + s.a) (tiles : ℕ → ℕ) (t : ℕ) :
    s.act (s.act (paint tiles)) t = Window.value (s.view tiles t) := by
  rw [s.local_test join, Window.value]
  congr 1
  funext j
  simp only [view, delay, paint]
  split
  next _ => rfl
  next _ => simp [code]

end Mask

end MatrixMortality.Reciprocal
