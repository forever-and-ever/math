import MatrixMortality.CuspBridge

/-!
# Stationary endpoints for the reciprocal

The original parameters need not be odd. Choose clean parameters
at either end and join them by the signed bridge.
-/

namespace MatrixMortality.Cusp

open PowerSlice
open Transit (Lane)

variable {a b r s : ℕ} {l : Lane} {P Q p w e : ℤ}

/-- A stationary column (p,br) in the region a,b of determinant ab.
The slot already ensures primitivity at b. -/
structure Station (a b : ℕ) (p : ℤ) (r : ℕ) : Prop where
  pos : 0 < r
  free : IsCoprime (r : ℤ) ((a : ℤ)*b)
  slot : (a : ℤ)*p ≡ -(r : ℤ) [ZMOD (b : ℤ)]
  primitive : IsCoprime p (r : ℤ)

theorem Station.live (here : Station l.a l.b p r) : Live l r :=
  ⟨here.pos, by rw [l.prod]; exact here.free⟩

theorem Station.unit (here : Station a b p r) : IsCoprime ((a : ℤ)*p) (r : ℤ) :=
  here.free.of_mul_right_left.symm.mul_left here.primitive

private theorem cleanPrime {k : ℕ} (here : Live l r) (unit : IsCoprime p (r : ℤ)) :
    ∃ i : ℕ, k < i ∧ Clean l i ∧ (i : ℤ) ≡ r [ZMOD (l.n : ℤ)] ∧
      (i : ℤ) ≡ p [ZMOD (r : ℤ)] ∧ IsCoprime (r : ℤ) (i : ℤ) := by
  obtain ⟨i, high, prime, tag, aim⟩ := splitPrime (lt_trans Nat.one_pos l.slope)
    here.pos here.unit.symm here.unit unit (wheel l + k)
  have clean := (primeAvoids prime (Int.natCast_ne_zero.mpr (wheelPos l).ne') (by omega)).symm
  exact ⟨i, by omega, ⟨prime.pos, clean⟩, tag, aim, (coprimeOfMod aim.symm unit).symm⟩

private theorem passage (sieve : SquareSieve) (here : Station l.a l.b p r)
    (there : Station l.a l.b w s) (sign : e*e = 1) (tag : (e*s : ℤ) ≡ r [ZMOD (l.n : ℤ)]) :
    Hit l.n p ((l.b : ℤ)*r) w ((l.b : ℤ)*s) := by
  obtain ⟨i, high, left, ir, aim, ri⟩ :=
    cleanPrime (k := ((l.a : ℤ)*p).toNat) here.live here.unit
  obtain ⟨j, -, right, js, land, sj⟩ :=
    cleanPrime (k := 0) there.live there.unit.neg_left
  have first := launch here.live left.live here.slot (by omega) ir aim
  have adjust := ((js.mul_left e).trans tag).trans ir.symm
  obtain ⟨u, middle, uj, -, next, iu⟩ := first.route left ri.neg_left sign right.unit adjust
  have close := next.bridge sieve middle right uj iu sj
  have last := close.step right.live there.live js.symm (Int.ModEq.refl _)
  exact last w there.slot (by simpa using land.neg.symm)

theorem Station.mirror (here : Station a b p r) :
    ∃ z : ℤ, Station b a z r ∧ (b : ℤ)*z = -(a : ℤ)*p-r := by
  obtain ⟨z, hz⟩ := Int.modEq_iff_add_fac.mp here.slot
  have eq : (b : ℤ)*z = -(a : ℤ)*p-r := by linear_combination -hz
  have slot : (b : ℤ)*z ≡ -(r : ℤ) [ZMOD (a : ℤ)] :=
    Int.modEq_iff_add_fac.mpr ⟨p, by rw [eq]; ring⟩
  have mark : (b : ℤ)*z ≡ -((a : ℤ)*p) [ZMOD (r : ℤ)] :=
    Int.modEq_iff_add_fac.mpr ⟨1, by rw [eq]; ring⟩
  have primitive := (coprimeOfMod mark.symm here.unit.neg_left).of_mul_left_right
  exact ⟨z, ⟨here.pos, by rw [mul_comm]; exact here.free, slot, primitive⟩, eq⟩

/-- All columns in a signed residue class communicate. No size,
parity or coprimality assumption between r and s is required. -/
theorem stationary (sieve : SquareSieve) (growth : 1 < a*b) (apart : IsCoprime (a : ℤ) (b : ℤ))
    (here : Station a b p r) (there : Station a b w s)
    (tag : (s : ℤ) ≡ r [ZMOD (a : ℤ)*b] ∨ (s : ℤ) ≡ -(r : ℤ) [ZMOD (a : ℤ)*b]) :
    Hit ((a : ℤ)*b) p ((b : ℤ)*r) w ((b : ℤ)*s) := by
  have ap := Nat.pos_of_mul_pos_right (lt_trans Nat.one_pos growth)
  have bp := Nat.pos_of_mul_pos_left (lt_trans Nat.one_pos growth)
  obtain ⟨e, sign, matchTag⟩ : ∃ e : ℤ, e*e = 1 ∧ e*s ≡ r [ZMOD (a : ℤ)*b] := by
    rcases tag with pos | neg
    · exact ⟨1, by decide, by simpa using pos⟩
    · exact ⟨-1, by decide, by simpa using neg.neg⟩
  by_cases grows : 1 < a
  · let line : Lane := ⟨a, b, grows, bp, apart⟩
    have prod : (line.n : ℤ) = (a : ℤ)*b := line.prod
    rw [← prod]
    exact passage (l := line) sieve here there sign (by rw [prod]; exact matchTag)
  · have one : a = 1 := by omega
    have large : 1 < b := by simpa [one] using growth
    let line : Lane := ⟨b, a, large, ap, apart.symm⟩
    have prod : (line.n : ℤ) = (a : ℤ)*b := line.prod.trans (mul_comm ..)
    obtain ⟨i, start, ip⟩ := here.mirror
    obtain ⟨j, finish, jw⟩ := there.mirror
    have back : e*r ≡ s [ZMOD (line.n : ℤ)] := by
      rw [prod]
      simpa only [← mul_assoc, sign, one_mul] using matchTag.symm.mul_left e
    have word := (passage (l := line) sieve finish start sign back).reflect (npos line).ne'
    have scale (t z : ℤ) (u : ℕ) (eq : (b : ℤ)*z = -(a : ℤ)*t-u) :
        -(line.n : ℤ)*z-(a : ℤ)*u = (a : ℤ)^2*t := by
      rw [prod]
      linear_combination -(a : ℤ)*eq
    have den (u : ℕ) : (line.n : ℤ)*((a : ℤ)*u) = (a : ℤ)^2*((b : ℤ)*u) := by
      rw [prod]
      ring
    have nz := pow_ne_zero 2 (Int.natCast_ne_zero.mpr ap.ne')
    refine Hit.rescale (i := (a : ℤ)^2) (j := (a : ℤ)^2) ?_ nz nz
    rw [← prod, ← scale _ _ _ ip, ← scale _ _ _ jw, ← den r, ← den s]
    exact word

end MatrixMortality.Cusp
