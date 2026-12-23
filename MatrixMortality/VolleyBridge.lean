import MatrixMortality.VolleyRow

/-!
# The fixed-row bridge

A sequence of actual positive words with a growing negative upper
entry and split determinant suffices. The entire stationary
conclusion concerns the original alphabet.
-/

namespace MatrixMortality.Volley.Row

open Cusp PowerSlice Transit PrimitiveResidue
open scoped Matrix

variable {ι : Type*} {X : ι → Letter} {g : Gear} {r s h : ℕ} {src : Column}
variable (f : Row g X) {x y e p w z A : ℤ}

private theorem recoil (shot : g.Shot r x s y e)
    (high : (f.m*((f.c : ℤ)*w)).natAbs ≤ h) (low : f.m*A ≤ -(g.K : ℤ)^h)
    (eq : (f.c : ℤ)*z = A*s - e*(g.u.val*r)*(g.K : ℤ)^h) : z ≤ w := by
  have kp : 0 < (g.K : ℤ) := by have := g.grows; omega
  have sp := shot.there.pos
  have room : (1 : ℤ) ≤ s + e*(g.cost*r) := by
    have pos := mul_nonneg g.nonneg (Int.natCast_nonneg r)
    rcases sq_eq_one_iff.mp (show e^2 = 1 by rw [sq, shot.sign]) with plus | neg
    · rw [plus, one_mul]; omega
    · rw [neg, neg_one_mul]
      have := shot.room
      omega
  have debt : f.m*((f.c : ℤ)*z) ≤ -(g.K : ℤ)^h := by
    have enough := mul_le_mul_of_nonneg_left room (pow_pos kp h).le
    have price := mul_le_mul_of_nonneg_right low (Int.natCast_nonneg s)
    rw [eq]
    rw [f.cost] at enough
    linear_combination price + enough
  have large : (h : ℤ) < (g.K : ℤ)^h := by exact_mod_cast Nat.lt_pow_self g.grows
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_left (by omega :
    f.m*((f.c : ℤ)*z) ≤ f.m*((f.c : ℤ)*w)) f.mpos) f.cpos

private theorem arrival (shot : g.Shot r x s y e) (spend : (f.b : ℤ) ∣ A)
    (eq : (f.c : ℤ)*z = A*s - e*(g.u.val*r)*(g.K : ℤ)^h) :
    f.Slot s z := by
  have back : (g.δ : ℤ)*r ≡ e*s [ZMOD (f.b : ℤ)] := (shot.tag.of_dvd f.bdiv).symm
  have turn : e*(g.u.val*r) ≡ f.D*s [ZMOD (f.b : ℤ)] := by
    have rel : g.u.val*r ≡ f.D*(e*s) [ZMOD (f.b : ℤ)] := by
      rw [← mul_assoc f.D e]
      refine (f.output.symm.mul_right (r : ℤ)).trans ?_
      rw [mul_assoc, mul_assoc]
      exact back.mul_left _
    refine (rel.mul_left e).trans ?_
    rw [mul_left_comm e f.D, ← mul_assoc e, shot.sign, one_mul]
  have zero := Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left spend (s : ℤ))
  unfold Slot
  rw [eq]
  simpa using zero.sub (turn.mul (f.kup.pow h))

/-- Each shot supplies a whole class. The only expense is obtaining
the correct representative at its input. -/
theorem supply (shot : g.Shot r x s y e)
    (pay : ∀ h : ℕ, ∀ u : ℤ,
      g.v.val*(f.H : ℤ)^h*(e*s) = (f.c : ℤ)*u+f.D*r →
      f.Slot r u → f.Mark r u x → Path X src ![u, (f.b : ℤ)*r]) :
    f.Stock src s y := by
  intro w target desired
  obtain ⟨h, high, step, aim⟩ := shot.power ((f.m*((f.c : ℤ)*w)).natAbs+1)
  have hp : 0 < h := by omega
  obtain ⟨u, row, slot, mark⟩ := f.load shot hp step
  obtain ⟨z, A, word, spend, low, eq⟩ := f.shoot hp shot.sign row
  have small := f.recoil (w := w) shot (by omega) low eq
  have endSlot := f.arrival shot spend eq
  have endMark : f.Mark s z y := by
    unfold Mark
    rw [eq]
    refine Int.ModEq.trans ?_ aim.symm
    exact Int.modEq_iff_add_fac.mpr ⟨-A, by ring⟩
  have same := f.complete shot.there endSlot target endMark desired
  exact ((pay h u row slot mark).trans word).trans (f.translate shot.there small same)

theorem fires (src : Column) : g.Fires (f.Stock src) :=
  fun stock shot => f.supply shot (fun _ u _ => stock u)

private theorem launch (shot : g.Shot r x s y 1) (slot : f.Slot r p) (mark : f.Mark r p x)
    (room : (f.c : ℤ)*p+f.D*r ≤ s) : f.Stock ![p, (f.b : ℤ)*r] s y := by
  refine f.supply shot ?_
  intro h u row atB atR
  have large : (s : ℤ) ≤ g.v.val*(f.H : ℤ)^h*(1*s) := by
    rw [one_mul]
    exact le_mul_of_one_le_left (by omega) (mul_pos g.v.positive (pow_pos f.hpos _))
  have enough := le_of_mul_le_mul_left (by omega : (f.c : ℤ)*p ≤ f.c*u) f.cpos
  exact f.translate shot.here enough (f.complete shot.here slot atB mark atR)

private theorem code (here : g.Live r) (prim : IsCoprime p (r : ℤ)) :
    ∃ x : ℤ, f.Mark r p x ∧ IsCoprime x (r : ℤ) := by
  have cr := (here.unit.of_isCoprime_of_dvd_right f.cdiv).symm
  obtain ⟨x, xr, eq⟩ := g.v.quotient (Weight.one g.L) here.unit (cr.mul_left prim)
  exact ⟨x, by simpa [Mark, Weight.one, Weight.val] using eq.symm, xr⟩

/-- The clean endpoints may be arbitrary primitive columns in the
prescribed slots. The positive words spelling the matrices supply
all the intermediate crossings. -/
theorem bridge (sieve : SquareSieve) (here : g.Live r) (there : g.Live s)
    (start : f.Slot r p) (finish : f.Slot s w)
    (pr : IsCoprime p (r : ℤ)) (ws : IsCoprime w (s : ℤ))
    (tag : (s : ℤ) ≡ r [ZMOD (g.L : ℤ)] ∨ (s : ℤ) ≡ -(r : ℤ) [ZMOD (g.L : ℤ)]) :
    Path X ![p, (f.b : ℤ)*r] ![w, (f.b : ℤ)*s] := by
  obtain ⟨x, mark, xr⟩ := f.code here pr
  obtain ⟨y, desired, ys⟩ := f.code there ws
  have fire : g.Fires (f.Stock ![p, (f.b : ℤ)*r]) := f.fires _
  have stock := fire.connect sieve here there xr ys tag ((f.c : ℤ)*p+f.D*r).toNat
    (fun high shot => f.launch shot start mark (by omega))
  exact stock w finish desired

end MatrixMortality.Volley.Row
