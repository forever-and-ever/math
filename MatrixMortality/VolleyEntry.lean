import MatrixMortality.VolleyPell

/-!
# Prime parameters at both ends of a shifted continued fraction

A single forward reciprocal makes the parameter odd. Subsequent
ones can lift the tag to any compatible class modulo 4b.
-/

namespace MatrixMortality.Volley.Pell

open PrimitiveResidue PowerSlice Cusp ModularGroup
open scoped Matrix

variable {ι : Type*} {X : ι → Letter} {f : Pell} {p q w x : ℤ} {r s : ℕ}

private theorem advance (pos : Spells X (T : Letter)) (rp : 0 < r)
    (le : p ≤ w) (same : p ≡ w [ZMOD (r : ℤ)]) : Path X ![p,r] ![w,r] := by
  obtain ⟨i, eq⟩ := Int.modEq_iff_add_fac.mp same
  have paid : 0 ≤ i := by
    by_contra neg
    have := mul_neg_of_pos_of_neg (Int.natCast_pos.mpr rp) (show i < 0 by omega)
    omega
  have top : upper i.toNat *ᵥ ![p, (r : ℤ)] = ![w, (r : ℤ)] := by
    funext k
    fin_cases k <;> simp [upper, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Int.toNat_of_nonneg paid, eq, mul_comm]
  rw [← top]
  exact (additive pos i.toNat).act _

private theorem edge (letter : Spells X (shifted f.a f.b))
    (row : (s : ℤ) = (f.b : ℤ)*p + f.a*r) :
    Path X ![p,r] ![-((f.b : ℤ)*r),s] := by
  have top : shifted f.a f.b *ᵥ ![p, (r : ℤ)] = ![-((f.b : ℤ)*r), (s : ℤ)] := by
    funext k
    fin_cases k <;> simp [shifted, Matrix.mulVec, dotProduct, Fin.sum_univ_two, neg_mul, row]
  rw [← top]
  exact letter.act _

private theorem solve {B A : ℤ} (tag : (s : ℤ) ≡ A*r [ZMOD B]) :
    ∃ p : ℤ, (s : ℤ) = B*p+A*r := by
  obtain ⟨p, eq⟩ := Int.modEq_iff_add_fac.mp tag.symm
  exact ⟨p, by rw [eq, add_comm]⟩

/-- The data of an ordinary incoming point. -/
structure Inlet (f : Pell) (p : ℤ) (r : ℕ) : Prop where
  pos : 0 < r
  free : IsCoprime (r : ℤ) (f.b : ℤ)
  primitive : IsCoprime p (r : ℤ)

/-- Clean parameter for the weighted bridge. -/
structure Ready (f : Pell) (p : ℤ) (r : ℕ) : Prop extends f.Inlet p r where
  clean : IsCoprime (r : ℤ) (4*(f.b : ℤ))

private theorem takePrime (pos : Spells X (T : Letter)) (letter : Spells X (shifted f.a f.b))
    (here : f.Inlet p r) (large : 4*f.b+((f.b : ℤ)*p+f.a*r).toNat < s) (prime : s.Prime)
    (tag : (s : ℤ) ≡ (f.a : ℤ)*r [ZMOD (f.b : ℤ)])
    (aim : (s : ℤ) ≡ (f.b : ℤ)*p [ZMOD (r : ℤ)]) :
    Path X ![p,r] ![-((f.b : ℤ)*r),s] ∧ f.Ready (-((f.b : ℤ)*r)) s := by
  obtain ⟨z, row⟩ := solve tag
  have br := here.free.symm
  have same : z ≡ p [ZMOD (r : ℤ)] := cancelMod br (by simpa [row] using aim)
  have small : p ≤ z := by
    have scaled : (f.b : ℤ)*p ≤ f.b*z := by omega
    exact le_of_mul_le_mul_left scaled (Int.natCast_pos.mpr f.live)
  have first := advance pos here.pos small same.symm
  have rb := coprimeOfMod tag.symm (f.apart.mul_left here.free)
  have rs := (coprimeOfMod aim.symm (br.mul_left here.primitive)).symm
  have clean := (primeAvoids (x := 4*f.b) prime (by have := f.live; omega) (by omega)).symm
  exact ⟨first.trans (edge letter row), ⟨⟨prime.pos, rb, (rb.symm.mul_left rs).neg_left⟩, clean⟩⟩

theorem enter (pos : Spells X (T : Letter)) (letter : Spells X (shifted f.a f.b))
    (here : f.Inlet p r) :
    ∃ (s : ℕ) (w : ℤ), Path X ![p,r] ![w,s] ∧ f.Ready w s ∧
      (s : ℤ) ≡ (f.a : ℤ)*r [ZMOD (f.b : ℤ)] := by
  obtain ⟨s, large, prime, tag, aim⟩ := splitPrime f.live here.pos here.free.symm
    (f.apart.mul_left here.free) (here.free.symm.mul_left here.primitive)
    (4*f.b+((f.b : ℤ)*p+f.a*r).toNat)
  obtain ⟨word, ready⟩ := takePrime pos letter here large prime tag aim
  exact ⟨s, _, word, ready, tag⟩

theorem tune (pos : Spells X (T : Letter)) (letter : Spells X (shifted f.a f.b))
    (here : f.Ready p r) (unit : IsCoprime x (4*(f.b : ℤ)))
    (tag : x ≡ (f.a : ℤ)*r [ZMOD (f.b : ℤ)]) :
    ∃ (s : ℕ) (w : ℤ), Path X ![p,r] ![w,s] ∧ f.Ready w s ∧
      (s : ℤ) ≡ x [ZMOD 4*(f.b : ℤ)] := by
  have live := Nat.mul_pos (by decide : 0 < 4) f.live
  have cop : IsCoprime ((4*f.b : ℕ) : ℤ) (r : ℤ) := by simpa using here.clean.symm
  have good : IsCoprime x ((4*f.b : ℕ) : ℤ) := by simpa using unit
  obtain ⟨s, large, prime, next, aim⟩ := splitPrime live here.pos cop good
    (here.free.symm.mul_left here.primitive) (4*f.b+((f.b : ℤ)*p+f.a*r).toNat)
  have hit : (s : ℤ) ≡ x [ZMOD 4*(f.b : ℤ)] := by simpa using next
  obtain ⟨word, ready⟩ := takePrime pos letter here.toInlet large prime
    ((hit.of_mul_left _).trans tag) aim
  exact ⟨s, _, word, ready, hit⟩

private theorem divide {a b : ℤ} (ab : IsCoprime a b) (xb : IsCoprime x b) :
    ∃ y : ℤ, IsCoprime y b ∧ a*y ≡ x [ZMOD b] := by
  obtain ⟨i, j, eq⟩ := ab
  have aim : a*(i*x) ≡ x [ZMOD b] := by
    refine Int.modEq_iff_add_fac.mpr ⟨j*x, ?_⟩
    linear_combination -x * eq
  exact ⟨_, (coprimeOfMod aim.symm xb).of_mul_left_right, aim⟩

theorem leave (pos : Spells X (T : Letter)) (letter : Spells X (shifted f.a f.b))
    (last : f.Inlet w s) :
    ∃ (r : ℕ) (p : ℤ), Path X ![p,r] ![w,s] ∧ f.Ready p r ∧
      (f.a : ℤ)*r ≡ s [ZMOD (f.b : ℤ)] := by
  obtain ⟨u, ub, us⟩ := divide f.apart last.free
  obtain ⟨v, vs, vw⟩ := divide last.free.symm.neg_left last.primitive
  obtain ⟨r, large, prime, left, right⟩ :=
    splitPrime f.live last.pos last.free.symm ub vs (4*f.b+s+w.natAbs)
  have tag := (left.mul_left (f.a : ℤ)).trans us
  obtain ⟨p, row⟩ := solve tag.symm
  have low : -((f.b : ℤ)*r) ≤ w := by
    have le := Nat.le_mul_of_pos_left r f.live
    rw [← Nat.cast_mul]
    omega
  have same : -((f.b : ℤ)*r) ≡ w [ZMOD (s : ℤ)] := by
    simpa using (right.mul_left (-(f.b : ℤ))).trans vw
  have tail := (edge letter row).trans (advance pos last.pos low same)
  have sr := primeAvoids (x := s) prime (by have := last.pos; omega) (by omega)
  have pin : (s : ℤ) ≡ (f.b : ℤ)*p [ZMOD (r : ℤ)] := by simp [row]
  have pr := (coprimeOfMod pin sr).of_mul_left_right
  have clean := (primeAvoids (x := 4*f.b) prime (by have := f.live; omega) (by omega)).symm
  exact ⟨r, p, tail, ⟨⟨prime.pos, coprimeOfMod left.symm ub, pr⟩, clean⟩, tag⟩

end MatrixMortality.Volley.Pell
