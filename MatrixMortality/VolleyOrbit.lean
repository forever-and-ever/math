import MatrixMortality.VolleyEntry

/-!
# Exact incoming orbits from one two-step return
-/

namespace MatrixMortality.Volley.Pell

open Cusp PowerSlice PrimitiveResidue ResidueOrbit ModularGroup Transit
open scoped Matrix

variable {ι : Type*} {X : ι → Letter} {f : Pell} {p z w e : ℤ} {r s : ℕ}

private theorem steps (pos : Spells X (T : Letter)) (letter : Spells X (shifted f.a f.b))
    (here : f.Inlet p r) (i : ℕ) :
    ∃ (u : ℕ) (x : ℤ), Path X ![p,r] ![x,u] ∧ f.Ready x u ∧
      (u : ℤ) ≡ (f.a : ℤ)^(i+1)*r [ZMOD (f.b : ℤ)] := by
  induction i with
  | zero => simpa using enter pos letter here
  | succ i ih =>
    obtain ⟨u, x, left, middle, ur⟩ := ih
    obtain ⟨v, y, right, done, vu⟩ := enter pos letter middle.toInlet
    refine ⟨v, y, left.trans right, done, ?_⟩
    rw [pow_succ' _ (i+1), mul_assoc]
    exact vu.trans (ur.mul_left _)

private theorem join (sieve : SquareSieve) (pos : Spells X (T : Letter))
    (letter : Spells X (shifted f.a f.b)) (here : f.Ready p r) (there : f.Ready w s)
    (tag : (s : ℤ) ≡ r [ZMOD 4*(f.b : ℤ)] ∨ (s : ℤ) ≡ -(r : ℤ) [ZMOD 4*(f.b : ℤ)]) :
    Path X ![p,r] ![w,s] := by
  obtain ⟨g, row, gl, rb⟩ := f.armed pos letter
  have first : g.Live r := ⟨here.pos, by simpa [gl] using here.clean⟩
  have last : g.Live s := ⟨there.pos, by simpa [gl] using there.clean⟩
  have slot (p : ℤ) (r : ℕ) : row.Slot r p := by
    unfold Row.Slot
    exact Int.modEq_iff_dvd.mpr (by simp [rb])
  have word := row.bridge sieve first last (slot p r) (slot w s) here.primitive
    there.primitive (by simpa [gl] using tag)
  simpa only [rb, Nat.cast_one, one_mul] using word

/-- The ambient alphabet can be arbitrary for the sufficient direction. -/
theorem reach (sieve : SquareSieve) (pos : Spells X (T : Letter))
    (letter : Spells X (shifted f.a f.b)) (here : f.Inlet p r) (there : f.Inlet w s)
    (dir : e*e = 1) (i : ℕ) (tag : e*s ≡ (f.a : ℤ)^i*r [ZMOD (f.b : ℤ)]) :
    Path X ![p,r] ![w,s] := by
  obtain ⟨v, y, tail, last, sv⟩ := leave pos letter there
  have late : 3 ≤ i+f.b.totient*3 :=
    (Nat.le_mul_of_pos_left _ (Nat.totient_pos.mpr f.live)).trans (Nat.le_add_left ..)
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' late
  obtain ⟨u, x, left, next, ur⟩ := steps pos letter here j
  have atTime : (f.a : ℤ)^(j+3)*r ≡ (f.a : ℤ)^i*r [ZMOD (f.b : ℤ)] := by
    rw [← hj, pow_add]
    have neutral := period f.apart (h := f.b.totient*3) (dvd_mul_right ..)
    simpa using ((neutral.mul_left ((f.a : ℤ)^i)).mul_right (r : ℤ))
  have compat : e*v ≡ (f.a : ℤ)*u [ZMOD (f.b : ℤ)] := by
    refine cancelMod f.apart ?_
    rw [mul_left_comm (f.a : ℤ) e]
    refine (((sv.mul_left e).trans tag).trans atTime.symm).trans ?_
    rw [pow_succ' _ (j+2), pow_succ' _ (j+1), mul_assoc, mul_assoc]
    exact (ur.symm.mul_left _).mul_left _
  have unit : IsCoprime e (4*(f.b : ℤ)) := ⟨e, 0, by simpa using dir⟩
  obtain ⟨i, z, adjust, middle, iv⟩ := tune pos letter next (unit.mul_left last.clean) compat
  refine (left.trans adjust).trans (Cusp.Path.trans (join sieve pos letter middle last ?_) tail)
  rcases sq_eq_one_iff.mp (show e^2 = 1 by rw [sq, dir]) with rfl | rfl
  · exact Or.inl (by simpa using iv.symm)
  · exact Or.inr (by simpa using iv.neg.symm)

/-- The two actual generators, with no auxiliary letters. -/
def letters (f : Pell) : Bool → Letter
  | false => (T : Letter)
  | true => shifted f.a f.b

private theorem residue (here : f.Inlet p r) (word : List Bool) :
    ∃ x y : ℤ, wordProduct f.letters word *ᵥ ![p,(r : ℤ)] = ![x,y] ∧
      IsCoprime x y ∧ IsCoprime y (f.b : ℤ) ∧ ∃ i : ℕ, y ≡ (f.a : ℤ)^i*r [ZMOD (f.b : ℤ)] := by
  induction word with
  | nil => exact ⟨p, r, by simp, here.primitive, here.free, 0, by simp⟩
  | cons head tail ih =>
    obtain ⟨x, y, eq, xy, yb, i, tag⟩ := ih
    rw [wordProduct_cons, ← Matrix.mulVec_mulVec, eq]
    cases head with
    | false =>
      refine ⟨x+y, y, ?_, by simpa using xy.add_mul_left_left 1, yb, i, tag⟩
      funext j
      fin_cases j <;> simp [letters, coe_T, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    | true =>
      have step : (f.a : ℤ)*y ≡ (f.b : ℤ)*x+f.a*y [ZMOD (f.b : ℤ)] :=
        Int.modEq_iff_add_fac.mpr ⟨x, add_comm _ _⟩
      have unit := coprimeOfMod step (f.apart.mul_left yb)
      have prim := (yb.symm.mul_left xy).add_mul_right_left (f.a : ℤ)
      refine ⟨-((f.b : ℤ)*y), (f.b : ℤ)*x+f.a*y, ?_, (unit.symm.mul_left prim.symm).neg_left,
        unit, i+1, ?_⟩
      · funext j
        fin_cases j <;> simp [letters, shifted, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          neg_mul]
      · rw [pow_succ', mul_assoc]
        exact step.symm.trans (tag.mul_left _)

/-- All incoming orbits are classified by the denominator alone, modulo sign and powers of a. -/
theorem incoming_iff (sieve : SquareSieve) (here : f.Inlet p r) (there : f.Inlet w s) :
    Carries f.letters ![p,(r : ℤ)] ![w,(s : ℤ)] ↔
      ∃ e : ℤ, e*e = 1 ∧ ∃ i : ℕ, e*s ≡ (f.a : ℤ)^i*r [ZMOD (f.b : ℤ)] := by
  constructor
  · rintro ⟨word, k, _, hit⟩
    obtain ⟨x, y, raw, prim, _, i, tag⟩ := residue here word
    rw [raw] at hit
    have left : x = k*w := congrFun hit 0
    have right : y = k*s := congrFun hit 1
    have unit := prim.isUnit_of_dvd' (show k ∣ x from ⟨w, left⟩) ⟨s, right⟩
    refine ⟨k, ?_, i, right ▸ tag⟩
    rcases Int.isUnit_iff.mp unit with rfl | rfl <;> norm_num
  · rintro ⟨e, dir, i, tag⟩
    have pos : Spells f.letters (T : Letter) := by
      simpa [letters] using Spells.word f.letters [false]
    have letter : Spells f.letters (shifted f.a f.b) := by
      simpa [letters] using Spells.word f.letters [true]
    exact (reach sieve pos letter here there dir i tag).carries
      ((primitive_iff _).mpr there.primitive)

/-- An infinite family of rational shifts admitted by the two-step test. -/
def series (t : ℕ) (pos : 0 < t) : Pell where
  a := t^2+1
  b := t*(t^2+2)
  t := t
  pos := by omega
  grows := lt_of_lt_of_le (by omega : 1 < t^2+2) (Nat.le_mul_of_pos_left _ pos)
  loop := by ring

end MatrixMortality.Volley.Pell
